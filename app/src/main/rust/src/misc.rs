//! What the front end and the mid-end still need of `misc.c` and
//! `malloc.c`, under the C's names: memory that either side may free,
//! the three special answers of `interpret_move`, the freeing of
//! configuration and key lists, and the making of highlight colours.
//!
//! The rest of `misc.c` either has a Rust version where it is used
//! (`util`, `game`, `RandomState::shuffle`) or served only the C puzzles.

// This module is still in C's shape: nearly every function is an `unsafe
// fn` over raw pointers, whose whole body would sit in one `unsafe`
// block and say no more for it.
#![allow(unsafe_op_in_unsafe_fn)]

use crate::ffi::{self, config_item, frontend, key_label};
use crate::random::Sha1;
use crate::sys;
use alloc::string::ToString;
use core::ffi::{c_char, c_int, c_void, CStr};

/// `interpret_move` returns one of these, by address, to say that only
/// the `game_ui` changed, that nothing did, or that the key was not for
/// the puzzle at all. One byte each, so that each has its own address.
pub static mut MOVE_UI_UPDATE: [c_char; 1] = [0];
pub static mut MOVE_NO_EFFECT: [c_char; 1] = [0];
pub static mut MOVE_UNUSED: [c_char; 1] = [0];

/// Stops with a message, as the C does when memory runs out.
unsafe fn out_of_memory(message: &'static CStr) -> ! {
    #[cfg(not(test))]
    sys::report_fatal(message);
    #[cfg(test)]
    let _ = message;
    sys::abort()
}

/// # Safety
/// As `malloc`.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn smalloc(size: usize) -> *mut c_void {
    if size > isize::MAX as usize {
        out_of_memory(c"allocation too large");
    }
    let p = sys::malloc(size);
    if p.is_null() {
        out_of_memory(c"out of memory");
    }
    p
}

/// # Safety
/// `p` must be null or have come from `smalloc`, `srealloc` or `malloc`.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn sfree(p: *mut c_void) {
    if !p.is_null() {
        sys::free(p);
    }
}

/// # Safety
/// As `realloc`, with a null `p` allowed.
pub unsafe fn srealloc(p: *mut c_void, size: usize) -> *mut c_void {
    if size > isize::MAX as usize {
        out_of_memory(c"allocation too large");
    }
    let q = if p.is_null() { sys::malloc(size) } else { sys::realloc(p, size) };
    if q.is_null() {
        out_of_memory(c"out of memory");
    }
    q
}

/// # Safety
/// `s` must be a C string.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn dupstr(s: *const c_char) -> *mut c_char {
    sys::c_string(CStr::from_ptr(s).to_bytes())
}

/// Frees a list of configuration items and the strings in it.
///
/// # Safety
/// `cfg` must be null or a list ending in `C_END` that was allocated as
/// the puzzles allocate them.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn free_cfg(cfg: *mut config_item) {
    if cfg.is_null() {
        return;
    }
    let mut i = cfg;
    while (*i).type_ != ffi::C_END {
        if (*i).type_ == ffi::C_STRING {
            sfree((*i).u.string.sval as *mut c_void);
        }
        i = i.add(1);
    }
    sfree(cfg as *mut c_void);
}

/// Frees a list of keys and their labels.
///
/// # Safety
/// `keys` must be null or `nkeys` keys from `midend_request_keys`.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn free_keys(keys: *mut key_label, nkeys: c_int) {
    for i in 0..nkeys.max(0) as usize {
        sfree((*keys.add(i)).label as *mut c_void);
    }
    sfree(keys as *mut c_void);
}

/// Scrambles or unscrambles the first `bits` bits at `bmp`, so that a
/// description (the mines of Mines, a saved solution) does not give
/// itself away at a glance.
///
/// The bytes are cut in half, the first half the shorter. A mask made
/// from the second half is laid over the first, and then one made from
/// the first, as it now is, over the second; to undo it the two steps
/// go the other way round. A mask is the SHA-1 hashes of the seed
/// followed by "0", "1", "2" and so on, end to end.
pub fn obfuscate(bmp: &mut [u8], bits: usize, decode: bool) {
    let bytes = bits.div_ceil(8);
    let firsthalf = bytes / 2;
    // (seed, target) as ranges of the bytes, in the order to do them.
    let over_first = (firsthalf..bytes, 0..firsthalf);
    let over_second = (0..firsthalf, firsthalf..bytes);
    let steps = if decode { [over_second, over_first] } else { [over_first, over_second] };
    for (seed, target) in steps {
        let mut base = Sha1::new();
        base.update(&bmp[seed]);
        let mut digest = [0u8; 20];
        let mut digestpos = 20;
        let mut counter = 0u32;
        for j in target {
            if digestpos >= 20 {
                let mut last = base.clone();
                last.update(counter.to_string().as_bytes());
                counter += 1;
                digest = last.finish();
                digestpos = 0;
            }
            bmp[j] ^= digest[digestpos];
            digestpos += 1;
        }
        // The spare bits of the last byte stay zero.
        if !bits.is_multiple_of(8) {
            bmp[bits / 8] &= (0xFF00u32 >> (bits % 8)) as u8;
        }
    }
}

/// # Safety
/// `bmp` must point to enough bytes to hold `bits` bits.
pub unsafe fn obfuscate_bitmap(bmp: *mut u8, bits: c_int, decode: bool) {
    let bits = bits.max(0) as usize;
    if bits == 0 {
        return;
    }
    obfuscate(core::slice::from_raw_parts_mut(bmp, bits.div_ceil(8)), bits, decode)
}

/// A yes or no from the environment: the default if the variable is not
/// set, yes if it starts with y, Y, t or T, and no otherwise. (An empty
/// value is yes as well, as in the C, whose `strchr` finds the end of
/// its own string.)
///
/// # Safety
/// `name` must be a C string.
pub unsafe fn getenv_bool(name: *const c_char, dflt: c_int) -> c_int {
    let env = sys::getenv(name);
    if env.is_null() {
        return dflt;
    }
    matches!(*env as u8, b'y' | b'Y' | b't' | b'T' | 0) as c_int
}

fn colour_distance(a: [f32; 3], b: [f32; 3]) -> f32 {
    let sum = (a[0] - b[0]) * (a[0] - b[0]) + (a[1] - b[1]) * (a[1] - b[1]) + (a[2] - b[2]) * (a[2] - b[2]);
    unsafe { sys::sqrt(sum as f64) as f32 }
}

fn colour_mix(src1: [f32; 3], src2: [f32; 3], p: f32) -> [f32; 3] {
    [0, 1, 2].map(|i| src1[i] * (1.0 - p) + src2[i] * p)
}

/// Makes a highlight and a lowlight for the colour at `background`: the
/// points a fixed distance from it towards white and towards black. If
/// it is too close to either for that, the colour itself is moved away
/// first. An index of -1 means that one is not wanted.
///
/// # Safety
/// `ret` must hold three numbers for each index given.
pub unsafe fn game_mkhighlight_specific(
    _fe: *mut frontend,
    ret: *mut f32,
    background: c_int,
    highlight: c_int,
    lowlight: c_int,
) {
    const BLACK: [f32; 3] = [0.0; 3];
    const WHITE: [f32; 3] = [1.0; 3];
    let get = |i: c_int| -> [f32; 3] { [0, 1, 2].map(|j| *ret.add(i as usize * 3 + j)) };
    let set = |i: c_int, c: [f32; 3]| {
        for j in 0..3 {
            *ret.add(i as usize * 3 + j) = c[j];
        }
    };
    // The arithmetic is in the widths the C used: k is a float, and
    // k / sqrt(3) is worked out in doubles before it becomes one.
    let root3 = sys::sqrt(3.0);
    let k = (root3 / 6.0) as f32;
    let k_root3 = (k as f64 / root3) as f32;
    let mut db = 0.0f32;

    if lowlight >= 0 {
        db = colour_distance(get(background), BLACK);
        if db < k {
            set(lowlight, BLACK);
            if db == 0.0 {
                set(background, colour_mix(BLACK, WHITE, k_root3));
            } else {
                set(background, colour_mix(BLACK, get(background), k / db));
            }
        } else {
            set(lowlight, colour_mix(get(background), BLACK, k / db));
        }
    }
    if highlight >= 0 {
        let dw = colour_distance(get(background), WHITE);
        if dw < k {
            set(highlight, WHITE);
            if dw == 0.0 {
                set(background, colour_mix(WHITE, BLACK, k_root3));
            } else {
                set(background, colour_mix(WHITE, get(background), k / dw));
            }
            // The background has moved, so the lowlight must follow.
            if lowlight >= 0 {
                set(lowlight, colour_mix(get(background), BLACK, k / db));
            }
        } else {
            set(highlight, colour_mix(get(background), WHITE, k / dw));
        }
    }
}

/// As [`game_mkhighlight_specific`], for the front end's own background
/// colour, which is put at `background` first.
///
/// # Safety
/// `ret` must hold three numbers for each index given.
pub unsafe fn game_mkhighlight(
    fe: *mut frontend,
    ret: *mut f32,
    background: c_int,
    highlight: c_int,
    lowlight: c_int,
) {
    ffi::frontend_default_colour(fe, ret.add(background as usize * 3));
    game_mkhighlight_specific(fe, ret, background, highlight, lowlight);
}

/// The label of a key that needs no name from the puzzle: a letter or a
/// digit is its own, and the cursor keys and backspace have theirs.
pub fn button_label(button: c_int) -> &'static [u8] {
    const ALNUM: &[u8; 62] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
    if let Some(i) = ALNUM.iter().position(|&c| c as c_int == button) {
        return &ALNUM[i..i + 1];
    }
    match button {
        ffi::CURSOR_UP => b"Up",
        ffi::CURSOR_DOWN => b"Down",
        ffi::CURSOR_LEFT => b"Left",
        ffi::CURSOR_RIGHT => b"Right",
        ffi::CURSOR_SELECT => b"Select",
        8 => b"Clear",
        _ => panic!("unknown generic key"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::RandomState;

    extern "C" {
        fn cref_obfuscate_bitmap(bmp: *mut u8, bits: c_int, decode: bool);
        fn cref_game_mkhighlight_specific(
            fe: *mut frontend,
            ret: *mut f32,
            background: c_int,
            highlight: c_int,
            lowlight: c_int,
        );
        fn cref_button2label(button: c_int) -> *mut c_char;
    }

    #[test]
    fn obfuscation_matches_c_and_undoes_itself() {
        let mut rs = RandomState::new(b"obfuscate");
        for bits in 1..400usize {
            let bytes = bits.div_ceil(8);
            let mut plain: Vec<u8> = (0..bytes).map(|_| rs.upto(256) as u8).collect();
            if bits % 8 != 0 {
                plain[bytes - 1] &= (0xFF00u32 >> (bits % 8)) as u8;
            }
            for decode in [false, true] {
                let (mut a, mut b) = (plain.clone(), plain.clone());
                unsafe { cref_obfuscate_bitmap(a.as_mut_ptr(), bits as c_int, decode) };
                obfuscate(&mut b, bits, decode);
                assert_eq!(a, b, "{bits} bits, decode {decode}");
                obfuscate(&mut b, bits, !decode);
                assert_eq!(b, plain, "{bits} bits, decode {decode}");
            }
        }
    }

    #[test]
    fn highlights_match_c() {
        let mut rs = RandomState::new(b"highlights");
        for round in 0..4000 {
            let mut a = [0f32; 9];
            for (i, x) in a.iter_mut().enumerate() {
                // Near black, near white and anywhere, a third each.
                let v = rs.upto(1001) as f32 / 1000.0;
                *x = match (round + i / 3) % 3 {
                    0 => v / 8.0,
                    1 => 1.0 - v / 8.0,
                    _ => v,
                };
            }
            if round % 50 == 0 {
                a[..3].copy_from_slice(&[(round % 100 / 50) as f32; 3]);
            }
            let (hi, lo) = ([1, -1, 1, 2][round % 4], [2, 2, -1, 1][round % 4]);
            let mut b = a;
            unsafe {
                cref_game_mkhighlight_specific(core::ptr::null_mut(), a.as_mut_ptr(), 0, hi, lo);
                game_mkhighlight_specific(core::ptr::null_mut(), b.as_mut_ptr(), 0, hi, lo);
            }
            assert_eq!(a.map(f32::to_bits), b.map(f32::to_bits), "round {round}");
        }
    }

    #[test]
    fn key_labels_match_c() {
        let keys = (b'0'..=b'9').chain(b'A'..=b'Z').chain(b'a'..=b'z').map(c_int::from);
        for button in keys.chain(ffi::CURSOR_UP..=ffi::CURSOR_SELECT).chain([8]) {
            let c = unsafe { cref_button2label(button) };
            assert_eq!(unsafe { CStr::from_ptr(c) }.to_bytes(), button_label(button), "{button}");
            unsafe { sys::free(c as *mut c_void) };
        }
    }
}
