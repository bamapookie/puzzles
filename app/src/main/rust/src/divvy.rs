//! Dividing a rectangle at random into connected pieces of equal size.
//!
//! Ported from `divvy.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::random::RandomState;
use alloc::vec;
use alloc::vec::Vec;

/// Whether square (x, y) can be added to piece `val`, or taken away from
/// it, without making the piece anything but a single connected shape
/// with no hole in it. The test is the same both ways: going round the
/// eight neighbours, the piece must begin and end exactly once, and must
/// be next to the square along an edge.
fn addremcommon(w: i32, h: i32, x: i32, y: i32, own: &[i32], val: i32) -> bool {
    let mut neighbours = [0i32; 8];

    for (dir, neighbour) in neighbours.iter_mut().enumerate() {
        let dx = if dir & 3 == 2 {
            0
        } else if dir > 2 && dir < 6 {
            1
        } else {
            -1
        };
        let dy = if dir & 3 == 0 {
            0
        } else if dir < 4 {
            -1
        } else {
            1
        };
        let (sx, sy) = (x + dx, y + dy);

        *neighbour = if sx < 0 || sx >= w || sy < 0 || sy >= h { -1 } else { own[(sy * w + sx) as usize] };
    }

    // No edge in common with the piece at all?
    if neighbours[0] != val && neighbours[2] != val && neighbours[4] != val && neighbours[6] != val {
        return false;
    }

    let mut count = 0;
    for dir in 0..8 {
        let next = (dir + 1) & 7;
        if (neighbours[dir] == val) != (neighbours[next] == val) {
            count += 1;
        }
    }

    count == 2
}

/// Works out, for one square, whether it can be taken from its piece
/// (`removable`) and which piece it could be added to from each of its
/// four sides (`addable`, -1 for none).
fn survey(
    w: i32,
    h: i32,
    yx: usize,
    own: &[i32],
    sizes: &[i32],
    removable: &mut [bool],
    addable: &mut [i32],
) {
    let (x, y) = (yx as i32 % w, yx as i32 / w);
    let curr = own[yx];

    removable[yx] = if curr < 0 {
        false // nothing to take it from
    } else if sizes[curr as usize] == 1 {
        true // the search knows what to do with these
    } else {
        addremcommon(w, h, x, y, own, curr)
    };

    for dir in 0..4 {
        let dx = match dir {
            0 => -1,
            1 => 1,
            _ => 0,
        };
        let dy = match dir {
            2 => -1,
            3 => 1,
            _ => 0,
        };
        let (sx, sy) = (x + dx, y + dy);

        addable[yx * 4 + dir] = -1;

        if sx < 0 || sx >= w || sy < 0 || sy >= h {
            continue; // no square there
        }
        let other = own[(sy * w + sx) as usize];
        if other < 0 {
            continue; // and no piece on that one
        }
        if other == own[yx] {
            continue; // we are in that piece already
        }
        if !addremcommon(w, h, x, y, own, other) {
            continue; // it would spoil the piece's shape
        }
        addable[yx * 4 + dir] = other;
    }
}

/// One try at dividing a `w` by `h` rectangle into pieces of `k` squares.
/// It can get stuck, though rarely, and then returns `None`.
///
/// Every piece starts as one square. Then, over and over, a piece that is
/// not yet full is chosen and grown by a square: a free one beside it if
/// there is one, and otherwise by taking a square from a neighbouring
/// piece, which makes up for it the same way in its turn. A breadth-first
/// search finds the shortest such chain that ends at a free square.
pub fn divvy_rectangle_attempt(w: i32, h: i32, k: i32, rs: &mut RandomState) -> Option<Dsf> {
    let wh = (w * h) as usize;
    let n = wh / k as usize;
    assert!(wh == k as usize * n);

    // The squares in a random order, which is the order they are tried in
    // from now on.
    let mut order: Vec<i32> = (0..wh as i32).collect();
    rs.shuffle(&mut order);

    // Which piece owns each square; -1 for none yet. The first `n` squares
    // start the pieces.
    let mut own = vec![-1i32; wh];
    let mut sizes = vec![1i32; n];
    for i in 0..n {
        own[order[i] as usize] = i as i32;
    }

    // Where each square comes in that order, the squares of each piece,
    // and how far along the order the first free square is. These are
    // not in the C, which looks through every square where this looks
    // only at those beside the piece in hand; what is found is the same.
    let mut pos = vec![0usize; wh];
    for (i, &sq) in order.iter().enumerate() {
        pos[sq as usize] = i;
    }
    let mut members: Vec<Vec<usize>> = (0..n).map(|i| vec![order[i] as usize]).collect();
    let mut first_free = n;
    let mut beside: Vec<usize> = Vec::new();

    let mut tmp = vec![0i32; wh.max(2 * n)];
    let mut queue = vec![0i32; n];
    let mut addable = vec![0i32; wh * 4];
    let mut removable = vec![false; wh];

    // The squares whose ownership the last step changed, or `None` before
    // the first step.
    let mut changed: Option<Vec<usize>> = None;

    loop {
        // Work out which squares can be taken from their pieces, and
        // which pieces each square could be added to from each side.
        // Both depend only on who owns the square and the eight around
        // it (and on whether its piece is a single square, which changes
        // only for a piece that has just gained the square next to it),
        // so after the first time only the surroundings of the squares
        // that changed hands need doing again. The C does the whole grid
        // every time, to the same result.
        match &changed {
            None => {
                for yx in 0..wh {
                    survey(w, h, yx, &own, &sizes, &mut removable, &mut addable);
                }
            }
            Some(list) => {
                for &sq in list {
                    let (x, y) = (sq as i32 % w, sq as i32 / w);
                    for sy in (y - 1).max(0)..=(y + 1).min(h - 1) {
                        for sx in (x - 1).max(0)..=(x + 1).min(w - 1) {
                            survey(w, h, (sy * w + sx) as usize, &own, &sizes, &mut removable, &mut addable);
                        }
                    }
                }
            }
        }
        let changed = changed.insert(Vec::new());
        changed.clear();

        // Choose a piece that is not yet full.
        let mut j = 0;
        for i in 0..n {
            if sizes[i] < k {
                tmp[j] = i as i32;
                j += 1;
            }
        }
        if j == 0 {
            break; // all are: done
        }
        let mut j = tmp[rs.upto(j as _) as usize] as usize;

        // Search outwards from it. For each piece reached, `tmp` records
        // the piece it was reached from and the square it would give up
        // to that one; -1 for a piece not reached, -2 for the start.
        for i in 0..n {
            tmp[2 * i] = -1;
            tmp[2 * i + 1] = -1;
        }
        let (mut qhead, mut qtail) = (0, 0);
        queue[qtail] = j as i32;
        qtail += 1;
        tmp[2 * j] = -2;
        tmp[2 * j + 1] = -2;

        let mut grown = false;
        while qhead < qtail {
            j = queue[qhead] as usize;

            // While looking at what this piece could take, the square it
            // is to give up counts as gone from it.
            let tmpsq = tmp[2 * j + 1];
            if tmpsq >= 0 {
                assert!(own[tmpsq as usize] == j as i32);
                own[tmpsq as usize] = -3;
            }

            // The squares beside this piece, in the order they are to be
            // tried in. Only these can be added to it.
            beside.clear();
            for &m in &members[j] {
                let (x, y) = (m as i32 % w, m as i32 / w);
                if x > 0 {
                    beside.push(pos[m - 1]);
                }
                if x + 1 < w {
                    beside.push(pos[m + 1]);
                }
                if y > 0 {
                    beside.push(pos[m - w as usize]);
                }
                if y + 1 < h {
                    beside.push(pos[m + w as usize]);
                }
            }
            beside.sort_unstable();
            beside.dedup();

            // Is there a free square it can take? Then the search is over.
            let mut found = None;
            if sizes[j] == 1 && tmpsq >= 0 {
                // A piece of one square that is giving that square up is
                // left with nothing, and so can go anywhere.
                while first_free < wh && own[order[first_free] as usize] != -1 {
                    first_free += 1;
                }
                if first_free < wh {
                    found = Some(order[first_free] as usize);
                }
            } else {
                for &p in &beside {
                    let sq = order[p];
                    let s = sq as usize;
                    if own[s] != -1 {
                        continue; // not free
                    }

                    // The test for adding was made before the search
                    // began, so make it again.
                    if (0..4).any(|dir| addable[s * 4 + dir] == j as i32)
                        && addremcommon(w, h, sq % w, sq / w, &own, j as i32)
                    {
                        found = Some(s);
                        break;
                    }
                }
            }

            if let Some(mut i) = found {
                if tmpsq >= 0 {
                    own[tmpsq as usize] = j as i32;
                }

                // Pass squares back along the chain to the start.
                loop {
                    if own[i] >= 0 {
                        let old = &mut members[own[i] as usize];
                        let at = old.iter().position(|&m| m == i).unwrap();
                        old.swap_remove(at);
                    }
                    members[j].push(i);
                    own[i] = j as i32;
                    changed.push(i);
                    if tmp[2 * j] == -2 {
                        break;
                    }
                    i = tmp[2 * j + 1] as usize;
                    j = tmp[2 * j] as usize;
                }

                // The piece we began with is a square bigger.
                sizes[j] += 1;
                grown = true;
                break;
            }

            // If not, look for squares it could take from pieces the
            // search has not reached yet.
            for &p in &beside {
                let sq = order[p];
                let s = sq as usize;
                let nj = own[s];
                if nj < 0 || tmp[2 * nj as usize] != -1 {
                    continue; // free, or reached already
                }
                if !removable[s] {
                    continue; // its piece cannot spare it
                }
                if (0..4).any(|dir| addable[s * 4 + dir] == j as i32)
                    && addremcommon(w, h, sq % w, sq / w, &own, j as i32)
                {
                    assert!(qtail < n);
                    queue[qtail] = nj;
                    qtail += 1;
                    tmp[2 * nj as usize] = j as i32;
                    tmp[2 * nj as usize + 1] = sq;
                }
            }

            // Put back the square that was counted as gone.
            if tmpsq >= 0 {
                own[tmpsq as usize] = j as i32;
            }

            qhead += 1;
        }

        if !grown {
            // Nothing could be done for this piece. It hardly ever
            // happens, so give up and let the caller start again.
            return None;
        }
    }

    // Describe the pieces as sets of connected squares.
    for i in 0..wh {
        assert!(own[i] >= 0 && (own[i] as usize) < n);
        tmp[own[i] as usize] = i as i32;
    }
    let mut ret = Dsf::new(wh);
    for i in 0..wh {
        ret.merge(i, tmp[own[i] as usize] as usize);
    }

    // And make sure that each really is connected.
    #[cfg(debug_assertions)]
    {
        let wu = w as usize;
        let mut check = Dsf::new(wh);
        for y in 0..h as usize {
            for x in 0..wu {
                if x + 1 < wu && own[y * wu + x] == own[y * wu + x + 1] {
                    check.merge(y * wu + x, y * wu + x + 1);
                }
                if y + 1 < h as usize && own[y * wu + x] == own[(y + 1) * wu + x] {
                    check.merge(y * wu + x, (y + 1) * wu + x);
                }
            }
        }
        for i in 0..wh {
            let j = ret.canonify(i);
            assert!(check.equivalent(j, i));
        }
    }

    Some(ret)
}

/// Divides a `w` by `h` rectangle into connected pieces of `k` squares,
/// which `k` must divide the area for.
pub fn divvy_rectangle(w: i32, h: i32, k: i32, rs: &mut RandomState) -> Dsf {
    loop {
        if let Some(ret) = divvy_rectangle_attempt(w, h, k, rs) {
            return ret;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dsf::tests::CDsf;
    use core::ffi::{c_char, c_int};

    extern "C" {
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(state: *mut RandomState);
        fn cref_random_upto(state: *mut RandomState, limit: core::ffi::c_ulong) -> core::ffi::c_ulong;
        fn divvy_rectangle(w: c_int, h: c_int, k: c_int, rs: *mut RandomState) -> *mut CDsf;
        fn dsf_canonify(dsf: *mut CDsf, n: c_int) -> c_int;
        fn dsf_free(dsf: *mut CDsf);
    }

    /// The C's division, as the canonical square of each square's piece,
    /// and the next random number after it.
    fn c_division(w: i32, h: i32, k: i32, seed: &[u8]) -> (Vec<usize>, u64) {
        unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let dsf = divvy_rectangle(w, h, k, rs);
            let out = (0..w * h).map(|i| dsf_canonify(dsf, i) as usize).collect();
            dsf_free(dsf);
            let next = cref_random_upto(rs, 1 << 20) as u64;
            cref_random_free(rs);
            (out, next)
        }
    }

    fn rust_division(w: i32, h: i32, k: i32, seed: &[u8]) -> (Vec<usize>, u64) {
        let mut rs = RandomState::new(seed);
        let mut dsf = super::divvy_rectangle(w, h, k, &mut rs);
        let out = (0..(w * h) as usize).map(|i| dsf.canonify(i)).collect();
        (out, rs.upto(1 << 20))
    }

    const SHAPES: [(i32, i32, i32); 20] = [
        (16, 10, 4),
        (13, 9, 3),
        (10, 10, 2),
        (25, 20, 10),
        (5, 5, 5),
        (8, 6, 6),
        (10, 8, 8),
        (15, 12, 10),
        (1, 6, 2),
        (6, 1, 3),
        (4, 4, 1),
        (4, 4, 16),
        (4, 4, 2),
        (6, 6, 4),
        (9, 9, 9),
        (7, 3, 3),
        (3, 7, 7),
        (12, 12, 12),
        (20, 15, 6),
        (6, 4, 12),
    ];

    #[test]
    fn matches_c() {
        for (w, h, k) in SHAPES {
            for seed in 0..12 {
                let seed = format!("divvy{seed}");
                assert_eq!(
                    rust_division(w, h, k, seed.as_bytes()),
                    c_division(w, h, k, seed.as_bytes()),
                    "{w}x{h} in {k}s, {seed}"
                );
            }
        }
    }

    #[test]
    fn pieces_are_connected_and_of_the_right_size() {
        for (w, h, k) in SHAPES {
            for seed in 0..6 {
                let mut rs = RandomState::new(format!("pieces{seed}").as_bytes());
                let mut dsf = super::divvy_rectangle(w, h, k, &mut rs);
                let wh = (w * h) as usize;

                for i in 0..wh {
                    assert_eq!(dsf.size(i), k as usize, "{w}x{h} in {k}s");
                }

                // Flood each piece from its canonical square through
                // squares of the same piece.
                let mut seen = vec![false; wh];
                for start in 0..wh {
                    if dsf.canonify(start) != start {
                        continue;
                    }
                    let mut stack = vec![start];
                    seen[start] = true;
                    let mut count = 0;
                    while let Some(sq) = stack.pop() {
                        count += 1;
                        let (x, y) = (sq as i32 % w, sq as i32 / w);
                        for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] {
                            let (nx, ny) = (x + dx, y + dy);
                            if nx < 0 || nx >= w || ny < 0 || ny >= h {
                                continue;
                            }
                            let nsq = (ny * w + nx) as usize;
                            if !seen[nsq] && dsf.equivalent(sq, nsq) {
                                seen[nsq] = true;
                                stack.push(nsq);
                            }
                        }
                    }
                    assert_eq!(count, k, "{w}x{h} in {k}s: a piece in more than one part");
                }
                assert!(seen.iter().all(|&s| s));
            }
        }
    }

    #[test]
    fn adding_and_removing_keeps_pieces_simple() {
        // A 3x3 grid with piece 0 in an L down the left and along the
        // bottom.
        let own = [0, -1, -1, 0, -1, -1, 0, 0, 0];
        // The middle square touches the L along two edges that are joined
        // round the corner: fine.
        assert!(addremcommon(3, 3, 1, 1, &own, 0));
        // The top right corner does not touch it by an edge.
        assert!(!addremcommon(3, 3, 2, 0, &own, 0));
        // The top middle touches by one edge.
        assert!(addremcommon(3, 3, 1, 0, &own, 0));

        // A U shape: the square in its mouth would close a ring.
        let own = [0, -1, 0, 0, -1, 0, 0, 0, 0];
        assert!(!addremcommon(3, 3, 1, 0, &own, 0));
        assert!(addremcommon(3, 3, 1, 1, &own, 0));
        // Taking the bottom middle away would cut it in two; taking an
        // end would not.
        assert!(!addremcommon(3, 3, 1, 2, &own, 0));
        assert!(addremcommon(3, 3, 0, 0, &own, 0));
    }
}
