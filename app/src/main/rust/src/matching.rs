//! Maximum matchings in bipartite graphs, by the Hopcroft-Karp algorithm.
//!
//! Ported from `matching.c` in Simon Tatham's Portable Puzzle Collection.

use crate::random::RandomState;
use alloc::vec;
use alloc::vec::Vec;

/// A matching, and what the search that found it was left knowing.
pub struct Matching {
    /// For each vertex on the left, the one on the right it is matched
    /// with, or -1.
    pub ltor: Vec<i32>,
    /// The same from the right.
    pub rtol: Vec<i32>,
    llayer: Vec<i32>,
    rlayer: Vec<i32>,
}

impl Matching {
    /// How many pairs are matched.
    pub fn count(&self) -> usize {
        self.ltor.iter().filter(|&&r| r != -1).count()
    }

    /// A proof that no matching is bigger: a label, false or true, for
    /// each vertex, left then right, such that every vertex left
    /// unmatched is a false left or a true right, every edge from a
    /// false left to a true right is in the matching, and no edge from a
    /// true left to a false right is. A bigger matching would need a
    /// path from an unmatched left to an unmatched right going across by
    /// edges not in this one and back by edges in it, and no such path
    /// can ever get from false to true.
    pub fn witness(&self) -> Vec<bool> {
        self.llayer.iter().chain(&self.rlayer).map(|&layer| layer == -1).collect()
    }
}

/// Finds a matching of as many pairs as possible between `nl` vertices on
/// the left and `nr` on the right, where `adj` lists for each left vertex
/// the right vertices it could go with.
///
/// With a source of random numbers, the matching is chosen at random from
/// among the largest (though not evenly), and the lists in `adj` come
/// back in a different order.
pub fn matching(nl: usize, nr: usize, adj: &mut [Vec<i32>], mut rs: Option<&mut RandomState>) -> Matching {
    let nmin = nl.min(nr);
    let mut ltor = vec![-1i32; nl];
    let mut rtol = vec![-1i32; nr];
    let mut llayer = vec![0i32; nl];
    let mut rlayer = vec![0i32; nr];
    let mut lqueue = vec![0usize; nl];
    let mut rqueue = vec![0usize; nr];
    let mut augpath = vec![0usize; 2 * nmin + 2];
    let mut dfsstate = vec![0usize; nmin + 2];
    let mut lorder = vec![0i32; nl];

    'outer: loop {
        // Layer the graph, breadth first from the unmatched vertices on
        // the left: across by edges not in the matching, and back by
        // edges in it, until some layer on the right has an unmatched
        // vertex.
        llayer.fill(-1);
        rlayer.fill(-1);

        let mut lqs = 0;
        for l in 0..nl {
            if ltor[l] == -1 {
                llayer[l] = 0;
                lqueue[lqs] = l;
                lqs += 1;
            }
        }

        let mut layer = 0;
        loop {
            let mut found_free_r_vertex = false;

            let mut rqs = 0;
            for &l in &lqueue[..lqs] {
                debug_assert!(llayer[l] == layer);

                for &r in &adj[l] {
                    if r != ltor[l] && rlayer[r as usize] == -1 {
                        rlayer[r as usize] = layer + 1;
                        rqueue[rqs] = r as usize;
                        rqs += 1;
                        if rtol[r as usize] == -1 {
                            found_free_r_vertex = true;
                        }
                    }
                }
            }
            layer += 1;

            if found_free_r_vertex {
                break;
            }

            if rqs == 0 {
                break 'outer; // nothing more can be reached: done
            }

            lqs = 0;
            for &r in &rqueue[..rqs] {
                debug_assert!(rlayer[r] == layer);

                let l = rtol[r];
                if l != -1 && llayer[l as usize] == -1 {
                    llayer[l as usize] = layer + 1;
                    lqueue[lqs] = l as usize;
                    lqs += 1;
                }
            }
            layer += 1;

            if lqs == 0 {
                break 'outer;
            }
        }

        // In the last layer only the unmatched vertices are wanted.
        let target_layer = layer;
        for r in 0..nr {
            if rlayer[r] == target_layer && rtol[r] != -1 {
                rlayer[r] = -1;
            }
        }

        // Search depth first for paths that go up one layer at a time
        // from the left to an unmatched vertex in the last, taking each
        // vertex out of the layers as it is passed, so that no two paths
        // share one. Each path found makes the matching one bigger.
        for (l, slot) in lorder.iter_mut().enumerate() {
            *slot = l as i32;
        }
        if let Some(rs) = rs.as_deref_mut() {
            rs.shuffle(&mut lorder);
        }

        dfsstate[0] = 0;
        let mut i = 0usize;
        loop {
            let l;

            if i == 0 {
                // Choose where to start a path.
                if dfsstate[i] == nl {
                    break;
                }
                l = lorder[dfsstate[i]] as usize;
                dfsstate[i] += 1;

                if llayer[l] != 2 * i as i32 {
                    continue; // not at the start, or used already
                }
            } else {
                // Choose the next edge from the vertex the path has
                // reached.
                let from = augpath[2 * i - 2];
                let j = dfsstate[i];
                dfsstate[i] += 1;
                if j == adj[from].len() {
                    i -= 1; // none left: go back
                    continue;
                }

                if let Some(rs) = rs.as_deref_mut() {
                    if adj[from].len() - j > 1 {
                        let which = j + rs.upto((adj[from].len() - j) as _) as usize;
                        adj[from].swap(which, j);
                    }
                }
                let r = adj[from][j] as usize;

                if rlayer[r] != 2 * i as i32 - 1 {
                    continue; // not in the next layer, or used already
                }

                augpath[2 * i - 1] = r;
                rlayer[r] = -1;

                if 2 * i as i32 - 1 == target_layer {
                    // A whole path. Swap its edges in and out of the
                    // matching and start on another.
                    for j in (0..2 * i).step_by(2) {
                        ltor[augpath[j]] = augpath[j + 1] as i32;
                        rtol[augpath[j + 1]] = augpath[j] as i32;
                    }
                    i = 0;
                    continue;
                }

                // Back to the left by the edge in the matching.
                l = rtol[r] as usize;
                if llayer[l] != 2 * i as i32 {
                    continue;
                }
            }

            augpath[2 * i] = l;
            llayer[l] = -1;
            i += 1;
            dfsstate[i] = 0;
        }
    }

    Matching { ltor, rtol, llayer, rlayer }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(state: *mut RandomState);
        fn cref_random_upto(state: *mut RandomState, limit: core::ffi::c_ulong) -> core::ffi::c_ulong;
        fn matching_scratch_size(nl: c_int, nr: c_int) -> usize;
        fn matching_with_scratch(
            scratch: *mut c_void,
            nl: c_int,
            nr: c_int,
            adjlists: *mut *mut c_int,
            adjsizes: *mut c_int,
            rs: *mut RandomState,
            outl: *mut c_int,
            outr: *mut c_int,
        ) -> c_int;
        fn matching_witness(scratch: *mut c_void, nl: c_int, nr: c_int, witness: *mut c_int);
    }

    /// Everything the C gives for a graph: the count, the matching both
    /// ways, the witness, the lists as it leaves them and the next
    /// random number.
    type Outcome = (usize, Vec<i32>, Vec<i32>, Vec<bool>, Vec<Vec<i32>>, u64);

    fn c_outcome(nl: usize, nr: usize, adj: &[Vec<i32>], seed: Option<&[u8]>) -> Outcome {
        unsafe {
            let mut adj: Vec<Vec<i32>> = adj.to_vec();
            let mut lists: Vec<*mut c_int> = adj.iter_mut().map(|l| l.as_mut_ptr()).collect();
            let mut sizes: Vec<c_int> = adj.iter().map(|l| l.len() as c_int).collect();
            let mut scratch = vec![0u64; matching_scratch_size(nl as c_int, nr as c_int) / 8 + 1];
            let rs = match seed {
                Some(seed) => cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int),
                None => core::ptr::null_mut(),
            };
            let mut outl = vec![0; nl];
            let mut outr = vec![0; nr];
            let count = matching_with_scratch(
                scratch.as_mut_ptr() as *mut c_void,
                nl as c_int,
                nr as c_int,
                lists.as_mut_ptr(),
                sizes.as_mut_ptr(),
                rs,
                outl.as_mut_ptr(),
                outr.as_mut_ptr(),
            );
            let mut witness = vec![0; nl + nr];
            matching_witness(
                scratch.as_mut_ptr() as *mut c_void,
                nl as c_int,
                nr as c_int,
                witness.as_mut_ptr(),
            );
            let next = if rs.is_null() {
                0
            } else {
                let next = cref_random_upto(rs, 1 << 20) as u64;
                cref_random_free(rs);
                next
            };
            (count as usize, outl, outr, witness.iter().map(|&w| w != 0).collect(), adj, next)
        }
    }

    fn rust_outcome(nl: usize, nr: usize, adj: &[Vec<i32>], seed: Option<&[u8]>) -> Outcome {
        let mut adj = adj.to_vec();
        let mut rs = seed.map(RandomState::new);
        let m = matching(nl, nr, &mut adj, rs.as_mut());
        let next = rs.map_or(0, |mut rs| rs.upto(1 << 20));
        (m.count(), m.ltor.clone(), m.rtol.clone(), m.witness(), adj, next)
    }

    /// A random graph: each edge is there with the given chance in 16.
    fn graph(nl: usize, nr: usize, density: u32, seed: &str) -> Vec<Vec<i32>> {
        let mut rs = RandomState::new(seed.as_bytes());
        (0..nl).map(|_| (0..nr as i32).filter(|_| rs.upto(16) < density as _).collect()).collect()
    }

    #[test]
    fn matches_c() {
        for (nl, nr) in [(1, 1), (5, 5), (8, 3), (3, 8), (12, 12), (20, 25), (40, 40), (0, 4), (4, 0)] {
            for density in [1, 3, 8, 16] {
                for seed in 0..6 {
                    let name = format!("graph{nl}x{nr}d{density}s{seed}");
                    let adj = graph(nl, nr, density, &name);
                    assert_eq!(
                        rust_outcome(nl, nr, &adj, None),
                        c_outcome(nl, nr, &adj, None),
                        "{name} in order"
                    );
                    assert_eq!(
                        rust_outcome(nl, nr, &adj, Some(name.as_bytes())),
                        c_outcome(nl, nr, &adj, Some(name.as_bytes())),
                        "{name} at random"
                    );
                }
            }
        }
    }

    #[test]
    fn matchings_are_matchings_and_as_big_as_can_be() {
        for (nl, nr) in [(6, 6), (9, 5), (5, 9), (14, 14)] {
            for density in [2, 4, 8] {
                for seed in 0..8 {
                    let name = format!("check{nl}x{nr}d{density}s{seed}");
                    let orig = graph(nl, nr, density, &name);
                    let mut adj = orig.clone();
                    let mut rs = RandomState::new(name.as_bytes());
                    let m = matching(nl, nr, &mut adj, Some(&mut rs));

                    // The lists are the same lists, reordered.
                    for (a, b) in adj.iter().zip(&orig) {
                        let mut a = a.clone();
                        a.sort_unstable();
                        assert_eq!(&a, b);
                    }

                    // Every pair is an edge, and the two directions agree.
                    for l in 0..nl {
                        let r = m.ltor[l];
                        if r != -1 {
                            assert!(orig[l].contains(&r), "{name}");
                            assert_eq!(m.rtol[r as usize], l as i32);
                        }
                    }
                    for r in 0..nr {
                        if m.rtol[r] != -1 {
                            assert_eq!(m.ltor[m.rtol[r] as usize], r as i32);
                        }
                    }

                    // The witness is what it is said to be.
                    let w = m.witness();
                    let (wl, wr) = w.split_at(nl);
                    for l in 0..nl {
                        if m.ltor[l] == -1 {
                            assert!(!wl[l], "{name}");
                        }
                        for &r in &orig[l] {
                            let used = m.ltor[l] == r;
                            if !wl[l] && wr[r as usize] {
                                assert!(used, "{name}");
                            }
                            if wl[l] && !wr[r as usize] {
                                assert!(!used, "{name}");
                            }
                        }
                    }
                    for r in 0..nr {
                        if m.rtol[r] == -1 {
                            assert!(wr[r], "{name}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_full_graph_is_matched_in_full() {
        let mut adj: Vec<Vec<i32>> = (0..7).map(|_| (0..7).collect()).collect();
        let m = matching(7, 7, &mut adj, None);
        assert_eq!(m.count(), 7);
        let mut seen = m.ltor.clone();
        seen.sort_unstable();
        assert_eq!(seen, (0..7).collect::<Vec<i32>>());

        // And with nothing to match with, nothing is.
        let mut adj: Vec<Vec<i32>> = vec![Vec::new(); 3];
        let m = matching(3, 3, &mut adj, None);
        assert_eq!(m.count(), 0);
        assert_eq!(m.ltor, [-1, -1, -1]);
    }
}
