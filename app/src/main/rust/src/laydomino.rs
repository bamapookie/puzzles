//! Random domino tilings of a rectangle: a port of `laydomino.c`.

use crate::random::RandomState;
use alloc::vec;
use alloc::vec::Vec;

/// Tiles a `w` by `h` rectangle with dominoes at random. Returns, for
/// each square, the index of the other square of its domino. If the area
/// is odd, one square is left over and is its own partner.
pub fn domino_layout(w: i32, h: i32, rs: &mut RandomState) -> Vec<i32> {
    let wh = (w * h) as usize;
    let mut grid: Vec<i32> = (0..wh as i32).collect();
    let mut grid2 = vec![0i32; wh];

    // Every place a domino could go: vertical ones, then horizontal.
    let mut list: Vec<i32> = Vec::with_capacity(2 * wh);
    for j in 0..h - 1 {
        for i in 0..w {
            list.push(2 * (j * w + i));
        }
    }
    for j in 0..h {
        for i in 0..w - 1 {
            list.push(2 * (j * w + i) + 1);
        }
    }

    // Take them in random order, placing each domino that still fits.
    rs.shuffle(&mut list);
    for &place in &list {
        let horiz = place % 2 != 0;
        let xy = place / 2;
        let xy2 = xy + if horiz { 1 } else { w };
        if grid[xy as usize] == xy && grid[xy2 as usize] == xy2 {
            grid[xy as usize] = xy2;
            grid[xy2 as usize] = xy;
        }
    }

    // That leaves single squares scattered about. Pair them off: from one
    // of them, search breadth first along alternating paths (a step to a
    // neighbour, then to that neighbour's partner) for another, and shift
    // every domino on the path along by one square.
    list.clear();
    list.resize(2 * wh, 0);
    loop {
        let mut singletons = 0;
        let mut start = 0;
        for j in 0..wh {
            if grid[j] == j as i32 {
                singletons += 1;
                start = j as i32; // start the search here
            }
        }
        if singletons == wh % 2 {
            break; // none left, or the one an odd area must have
        }

        grid2.fill(-1);
        grid2[start as usize] = 0; // starting square has distance zero
        let mut done = 0;
        let mut todo = 1;
        list[0] = start;

        let mut found = -1;
        while done < todo {
            let i = list[done];
            done += 1;
            let (x, y) = (i % w, i / w);
            let mut d = [0i32; 4];
            let mut nd = 0;
            if x > 0 {
                d[nd] = i - 1;
                nd += 1;
            }
            if x + 1 < w {
                d[nd] = i + 1;
                nd += 1;
            }
            if y > 0 {
                d[nd] = i - w;
                nd += 1;
            }
            if y + 1 < h {
                d[nd] = i + w;
                nd += 1;
            }
            rs.shuffle(&mut d[..nd]);

            for &k in &d[..nd] {
                if grid[k as usize] == k {
                    grid2[k as usize] = i;
                    found = k; // a target singleton!
                    break;
                }
                let m = grid[k as usize];
                if grid2[m as usize] < 0 || grid2[m as usize] > grid2[i as usize] + 1 {
                    grid2[m as usize] = grid2[i as usize] + 1;
                    grid2[k as usize] = i;
                    assert!(todo < wh);
                    list[todo] = m;
                    todo += 1;
                }
            }
            if found >= 0 {
                break;
            }
        }
        assert!(found >= 0);

        // Walk back along the path, re-pairing as we go.
        let mut i = found;
        loop {
            let j = grid2[i as usize];
            assert!(j >= 0 && (j as usize) < wh);
            let k = grid[j as usize];
            grid[i as usize] = j;
            grid[j as usize] = i;
            if j == k {
                break; // we've reached the other singleton
            }
            i = k;
        }
    }

    grid
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(state: *mut RandomState);
        fn domino_layout(w: c_int, h: c_int, rs: *mut RandomState) -> *mut c_int;
        fn free(p: *mut c_void);
    }

    fn c_layout(w: i32, h: i32, seed: &[u8]) -> Vec<i32> {
        unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let grid = domino_layout(w, h, rs);
            let out = core::slice::from_raw_parts(grid, (w * h) as usize).to_vec();
            free(grid as *mut c_void);
            cref_random_free(rs);
            out
        }
    }

    #[test]
    fn matches_c() {
        for (w, h) in
            [(1, 1), (1, 2), (2, 1), (2, 2), (3, 3), (5, 4), (8, 7), (1, 9), (9, 1), (11, 10), (30, 31)]
        {
            for seed in 0..8 {
                let seed = alloc::format!("lay{w}x{h}s{seed}");
                let mut rs = RandomState::new(seed.as_bytes());
                assert_eq!(super::domino_layout(w, h, &mut rs), c_layout(w, h, seed.as_bytes()), "{seed}");
            }
        }
    }

    #[test]
    fn every_square_is_paired_with_a_neighbour() {
        for (w, h) in [(2, 2), (4, 3), (5, 5), (7, 6), (20, 19), (1, 7)] {
            for seed in 0..10 {
                let mut rs = RandomState::new(alloc::format!("pair{seed}").as_bytes());
                let grid = super::domino_layout(w, h, &mut rs);
                let mut alone = 0;
                for (i, &partner) in grid.iter().enumerate() {
                    let i = i as i32;
                    assert_eq!(grid[partner as usize], i, "pairing is mutual");
                    if partner == i {
                        alone += 1;
                        continue;
                    }
                    let (dx, dy) = ((partner % w - i % w).abs(), (partner / w - i / w).abs());
                    assert_eq!(dx + dy, 1, "{i} and {partner} are not neighbours");
                }
                assert_eq!(alone, (w * h) % 2);
            }
        }
    }

    #[test]
    fn layouts_vary_with_the_seed() {
        let mut a = RandomState::new(b"one");
        let mut b = RandomState::new(b"two");
        assert_ne!(super::domino_layout(8, 7, &mut a), super::domino_layout(8, 7, &mut b));
    }
}
