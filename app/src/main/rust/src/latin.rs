//! Latin squares: grids in which every row and column has each digit
//! once.
//!
//! Ported from `latin.c` in Simon Tatham's Portable Puzzle Collection.
//! Only the generator so far; the solver that Towers, Unequal and Keen
//! share comes with the first of those.

use crate::matching::matching;
use crate::random::RandomState;
use alloc::vec;
use alloc::vec::Vec;

/// A random Latin square of the given order, digits 1 to `o`, row by row.
///
/// The rows are filled in a random order. Each is a random matching of
/// columns with the digits those columns have not had yet; that there
/// always is one is Hall's theorem.
pub fn latin_generate(o: usize, rs: &mut RandomState) -> Vec<u8> {
    let mut sq = vec![0u8; o * o];

    let mut row: Vec<u8> = (0..o as u8).collect();
    rs.shuffle(&mut row);

    let mut adj: Vec<Vec<i32>> = vec![Vec::with_capacity(o); o];
    let mut free = vec![true; o];

    for i in 0..o {
        // For each column, the digits not yet in it, in order.
        for (j, list) in adj.iter_mut().enumerate() {
            free.fill(true);
            for &done in &row[..i] {
                free[sq[done as usize * o + j] as usize - 1] = false;
            }
            list.clear();
            list.extend((0..o as i32).filter(|&k| free[k as usize]));
        }

        let m = matching(o, o, &mut adj, Some(rs));
        assert!(m.count() == o);

        for j in 0..o {
            sq[row[i] as usize * o + j] = m.ltor[j] as u8 + 1;
        }
    }

    sq
}

/// A random `w` by `h` grid in which no digit comes twice in a row or
/// column: the corner of a Latin square of the larger of the two.
pub fn latin_generate_rect(w: usize, h: usize, rs: &mut RandomState) -> Vec<u8> {
    let o = w.max(h);
    let latin = latin_generate(o, rs);

    let mut rect = vec![0u8; w * h];
    for y in 0..h {
        rect[y * w..(y + 1) * w].copy_from_slice(&latin[y * o..y * o + w]);
    }
    rect
}

/// Whether a square of the given order has `order` different values,
/// each of them `order` times. (This is all the C's `latin_check` looks
/// at, with the answer the other way up; it does not look at where they
/// are.)
pub fn latin_counts_ok(sq: &[u8], order: usize) -> bool {
    let mut counts = [0usize; 256];
    for &d in &sq[..order * order] {
        counts[d as usize] += 1;
    }
    counts.iter().filter(|&&c| c != 0).count() == order && counts.iter().all(|&c| c == 0 || c == order)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(state: *mut RandomState);
        fn cref_random_upto(state: *mut RandomState, limit: core::ffi::c_ulong) -> core::ffi::c_ulong;
        fn latin_generate(o: c_int, rs: *mut RandomState) -> *mut u8;
        fn latin_generate_rect(w: c_int, h: c_int, rs: *mut RandomState) -> *mut u8;
        fn latin_check(sq: *mut u8, order: c_int) -> bool;
        fn free(p: *mut c_void);
    }

    /// The C's grid and the next random number after it.
    fn c_rect(w: usize, h: usize, square: bool, seed: &[u8]) -> (Vec<u8>, u64) {
        unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let p = if square {
                latin_generate(w as c_int, rs)
            } else {
                latin_generate_rect(w as c_int, h as c_int, rs)
            };
            let out = core::slice::from_raw_parts(p, w * h).to_vec();
            free(p as *mut c_void);
            let next = cref_random_upto(rs, 1 << 20) as u64;
            cref_random_free(rs);
            (out, next)
        }
    }

    #[test]
    fn squares_match_c() {
        for o in [1, 2, 3, 4, 5, 6, 9, 12, 20, 31] {
            for seed in 0..6 {
                let seed = format!("latin{o}s{seed}");
                let mut rs = RandomState::new(seed.as_bytes());
                let ours = super::latin_generate(o, &mut rs);
                assert_eq!((ours, rs.upto(1 << 20)), c_rect(o, o, true, seed.as_bytes()), "{seed}");
            }
        }
    }

    #[test]
    fn rectangles_match_c() {
        for (w, h) in [(2, 5), (5, 2), (6, 6), (9, 4), (4, 9), (1, 7), (12, 10)] {
            for seed in 0..5 {
                let seed = format!("rect{w}x{h}s{seed}");
                let mut rs = RandomState::new(seed.as_bytes());
                let ours = super::latin_generate_rect(w, h, &mut rs);
                assert_eq!((ours, rs.upto(1 << 20)), c_rect(w, h, false, seed.as_bytes()), "{seed}");
            }
        }
    }

    #[test]
    fn squares_are_latin() {
        for o in [1, 2, 5, 8, 13] {
            for seed in 0..5 {
                let mut rs = RandomState::new(format!("check{o}s{seed}").as_bytes());
                let sq = super::latin_generate(o, &mut rs);
                for line in 0..o {
                    let mut row: Vec<u8> = (0..o).map(|x| sq[line * o + x]).collect();
                    let mut col: Vec<u8> = (0..o).map(|y| sq[y * o + line]).collect();
                    row.sort_unstable();
                    col.sort_unstable();
                    let all: Vec<u8> = (1..=o as u8).collect();
                    assert_eq!(row, all);
                    assert_eq!(col, all);
                }
                assert!(latin_counts_ok(&sq, o));
            }
        }
    }

    #[test]
    fn rectangles_repeat_nothing_in_a_line() {
        for (w, h) in [(3, 7), (7, 3), (10, 6)] {
            let mut rs = RandomState::new(format!("rect{w}{h}").as_bytes());
            let rect = super::latin_generate_rect(w, h, &mut rs);
            assert_eq!(rect.len(), w * h);
            for y in 0..h {
                let mut row = rect[y * w..(y + 1) * w].to_vec();
                row.sort_unstable();
                row.dedup();
                assert_eq!(row.len(), w);
            }
            for x in 0..w {
                let mut col: Vec<u8> = (0..h).map(|y| rect[y * w + x]).collect();
                col.sort_unstable();
                col.dedup();
                assert_eq!(col.len(), h);
            }
            assert!(rect.iter().all(|&d| d >= 1 && d as usize <= w.max(h)));
        }
    }

    #[test]
    fn counting_agrees_with_c() {
        let mut rs = RandomState::new(b"counts");
        for _ in 0..200 {
            let o = 1 + rs.upto(5) as usize;
            let mut sq = super::latin_generate(o, &mut rs);
            // Spoil some of them.
            for _ in 0..rs.upto(3) {
                let at = rs.upto((o * o) as _) as usize;
                sq[at] = 1 + rs.upto(o as u64 + 1) as u8;
            }
            let theirs = unsafe { latin_check(sq.as_mut_ptr(), o as c_int) };
            assert_eq!(latin_counts_ok(&sq, o), !theirs, "{sq:?}");
        }
    }
}
