//! Small helpers that reproduce C library behaviour the puzzles rely on.

/// C's `atoi`: optional white space, optional sign, then digits. Anything
/// else ends the number; no digits at all gives 0.
pub fn atoi(s: &[u8]) -> i32 {
    let mut i = 0;
    while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
        i += 1;
    }
    let mut negative = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        negative = s[i] == b'-';
        i += 1;
    }
    // Accumulate as a negative number so that i32::MIN parses; on overflow
    // C leaves the result undefined, and we wrap.
    let mut n: i32 = 0;
    while i < s.len() && s[i].is_ascii_digit() {
        n = n.wrapping_mul(10).wrapping_sub((s[i] - b'0') as i32);
        i += 1;
    }
    if negative {
        n
    } else {
        n.wrapping_neg()
    }
}

/// The number of leading ASCII digits in `s`.
pub fn digits(s: &[u8]) -> usize {
    s.iter().take_while(|c| c.is_ascii_digit()).count()
}

/// Parses `%d` as `sscanf` would: optional white space and sign, then at
/// least one digit. Returns the value and the rest of the input.
pub fn scan_int(s: &[u8]) -> Option<(i32, &[u8])> {
    let mut i = 0;
    while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
        i += 1;
    }
    let start = i;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        i += 1;
    }
    let n = digits(&s[i..]);
    if n == 0 {
        return None;
    }
    Some((atoi(&s[start..i + n]), &s[i + n..]))
}

/// Formats a number as `printf("%g")` does, by asking the C library.
pub fn format_g(value: f64) -> alloc::string::String {
    let mut buf = [0u8; 64];
    let len = unsafe {
        crate::sys::snprintf(buf.as_mut_ptr() as *mut core::ffi::c_char, buf.len(), c"%g".as_ptr(), value)
    };
    let len = (len.max(0) as usize).min(buf.len() - 1);
    alloc::string::String::from_utf8_lossy(&buf[..len]).into_owned()
}

/// C's `strtod` (and so `atof`): the number at the start of `s`, or 0.
pub fn strtod(s: &[u8]) -> f64 {
    let mut text = alloc::vec::Vec::with_capacity(s.len() + 1);
    text.extend(s.iter().take_while(|&&c| c != 0));
    text.push(0);
    unsafe { crate::sys::strtod(text.as_ptr() as *const core::ffi::c_char, core::ptr::null_mut()) }
}

/// Whether `perm`, a permutation of `0..perm.len()`, is odd.
///
/// A permutation with `c` cycles (counting fixed points) on `n` elements
/// is a product of `n - c` transpositions, which takes linear time to
/// count. The C counted inversions instead, which gives the same answer
/// but takes quadratic time, far too slow for very large boards.
pub fn permutation_is_odd(perm: &[i32]) -> bool {
    let n = perm.len();
    let mut seen = alloc::vec![false; n];
    let mut cycles = 0;
    for start in 0..n {
        if seen[start] {
            continue;
        }
        cycles += 1;
        let mut i = start;
        while !seen[i] {
            seen[i] = true;
            i = perm[i] as usize;
        }
    }
    (n - cycles) % 2 == 1
}

/// Scrambles (or unscrambles) a bitmap so that a game description does
/// not give the solution away at a glance (see `misc::obfuscate`).
pub fn obfuscate_bitmap(bmp: &mut [u8], decode: bool) {
    crate::misc::obfuscate(bmp, bmp.len() * 8, decode)
}

/// Bytes as lower-case hex, two digits each.
pub fn bin2hex(bytes: &[u8]) -> alloc::string::String {
    let mut ret = alloc::string::String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        ret.push(b"0123456789abcdef"[(b >> 4) as usize] as char);
        ret.push(b"0123456789abcdef"[(b & 15) as usize] as char);
    }
    ret
}

/// Reads `outlen` bytes from hex. As in the C, anything that is not a hex
/// digit counts as zero; running out of input is a caller's error.
pub fn hex2bin(hex: &[u8], outlen: usize) -> alloc::vec::Vec<u8> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        b'A'..=b'F' => c - b'A' + 10,
        _ => 0,
    };
    (0..outlen).map(|i| (digit(hex[i * 2]) << 4) | digit(hex[i * 2 + 1])).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_are_formatted_and_parsed_as_in_c() {
        for (value, text) in [
            (0.0, "0"),
            (1.0, "1"),
            (0.5, "0.5"),
            (0.25, "0.25"),
            (0.1f32 as f64, "0.1"),
            (0.123456789, "0.123457"),
            (1e-5, "1e-05"),
            (1234567.0, "1.23457e+06"),
            (-2.5, "-2.5"),
        ] {
            assert_eq!(format_g(value), text);
        }
        assert_eq!(strtod(b"0.5"), 0.5);
        assert_eq!(strtod(b"1"), 1.0);
        assert_eq!(strtod(b".25m7"), 0.25);
        assert_eq!(strtod(b"1e-3x"), 0.001);
        assert_eq!(strtod(b"  -2.5"), -2.5);
        assert_eq!(strtod(b"x"), 0.0);
        assert_eq!(strtod(b""), 0.0);
    }

    #[test]
    fn hex_matches_c_and_round_trips() {
        use core::ffi::{c_char, c_int};
        extern "C" {
            #[link_name = "cref_bin2hex"]
            fn bin2hex(input: *const u8, inlen: c_int) -> *mut c_char;
            #[link_name = "cref_hex2bin"]
            fn hex2bin(input: *const c_char, outlen: c_int) -> *mut u8;
        }
        let bytes: alloc::vec::Vec<u8> = (0..=255u8).rev().collect();
        let hex = super::bin2hex(&bytes);
        let c_hex = unsafe {
            let p = bin2hex(bytes.as_ptr(), bytes.len() as c_int);
            let s = core::ffi::CStr::from_ptr(p).to_str().unwrap().to_owned();
            crate::sys::free(p as *mut _);
            s
        };
        assert_eq!(hex, c_hex);
        assert_eq!(super::hex2bin(hex.as_bytes(), bytes.len()), bytes);

        // Upper case and junk.
        let odd = c"AbCdEfzz!9";
        let c_bin = unsafe {
            let p = hex2bin(odd.as_ptr(), 5);
            let v = core::slice::from_raw_parts(p, 5).to_vec();
            crate::sys::free(p as *mut _);
            v
        };
        assert_eq!(super::hex2bin(odd.to_bytes(), 5), c_bin);
        assert_eq!(c_bin, [0xab, 0xcd, 0xef, 0x00, 0x09]);
    }

    #[test]
    fn obfuscation_is_undone_by_decoding() {
        for len in [1usize, 2, 3, 12, 41] {
            let plain: alloc::vec::Vec<u8> = (0..len as u8).map(|i| i.wrapping_mul(37)).collect();
            let mut bmp = plain.clone();
            obfuscate_bitmap(&mut bmp, false);
            if len > 1 {
                assert_ne!(bmp, plain);
            }
            obfuscate_bitmap(&mut bmp, true);
            assert_eq!(bmp, plain);
        }
    }

    #[test]
    fn atoi_matches_c() {
        assert_eq!(atoi(b"42"), 42);
        assert_eq!(atoi(b"  -17x"), -17);
        assert_eq!(atoi(b"+8,9"), 8);
        assert_eq!(atoi(b""), 0);
        assert_eq!(atoi(b"x12"), 0);
        assert_eq!(atoi(b"-2147483648"), i32::MIN);
        assert_eq!(atoi(b"2147483647"), i32::MAX);
    }

    /// Counts inversions, as the C does.
    fn odd_by_inversions(perm: &[i32]) -> bool {
        let mut odd = false;
        for i in 0..perm.len() {
            for j in i + 1..perm.len() {
                odd ^= perm[i] > perm[j];
            }
        }
        odd
    }

    #[test]
    fn parity_by_cycles_agrees_with_counting_inversions() {
        let mut rs = crate::random::RandomState::new(b"parity");
        for n in 0..40usize {
            for _ in 0..20 {
                let mut perm: Vec<i32> = (0..n as i32).collect();
                for i in (1..n).rev() {
                    perm.swap(i, rs.upto(i as u64 + 1) as usize);
                }
                assert_eq!(permutation_is_odd(&perm), odd_by_inversions(&perm), "{perm:?}");
            }
        }
    }

    #[test]
    fn scan_int_needs_a_digit() {
        assert_eq!(scan_int(b"12,3"), Some((12, &b",3"[..])));
        assert_eq!(scan_int(b" -4"), Some((-4, &b""[..])));
        assert_eq!(scan_int(b"-"), None);
        assert_eq!(scan_int(b",1"), None);
    }
}

/// Whether every board is to be made the way the original C makes it,
/// whatever its size: the app's "Original generators" setting, which it
/// passes down as the environment variable `PUZZLES_ORIGINAL_GENERATORS`.
///
/// A few puzzles have a quicker method of their own for sizes where the
/// original takes minutes or never finishes. Their boards are then not
/// the ones other versions of the collection make from the same seed,
/// so the original method is kept and can be asked for.
pub fn original_generators() -> bool {
    #[cfg(test)]
    if let Some(forced) = FORCED.with(|f| f.get()) {
        return forced;
    }
    unsafe { crate::ffi::getenv_bool(c"PUZZLES_ORIGINAL_GENERATORS".as_ptr(), 0) != 0 }
}

#[cfg(test)]
std::thread_local! {
    static FORCED: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) };
}

/// Runs `f` with the "Original generators" setting on or off for the
/// calling thread, whatever the environment says.
#[cfg(test)]
pub fn with_original_generators<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let before = FORCED.with(|c| c.replace(Some(on)));
    let out = f();
    FORCED.with(|c| c.set(before));
    out
}
