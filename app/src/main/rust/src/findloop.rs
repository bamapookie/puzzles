//! Finding the loops and bridges of a graph: a port of `findloop.c`.
//!
//! An edge is a bridge if removing it would disconnect its two ends, and
//! is part of a loop otherwise. One depth-first search (Tarjan's
//! bridge-finding algorithm, without recursion) classifies every edge,
//! and also counts the vertices on each side of each bridge.

use alloc::vec;
use alloc::vec::Vec;

#[derive(Clone, Copy, Default)]
struct Vertex {
    depth: i32,
    shallowest_reachable: i32,
    subtree_size: i32,
    parent: i32,
    component_root: i32,
    prev: i32,
    next: i32,
}

/// The working state of a search, and its results afterwards.
pub struct FindLoop {
    pv: Vec<Vertex>,
    neighbours: Vec<i32>,
}

impl FindLoop {
    /// State for graphs of up to `nvertices` vertices.
    pub fn new(nvertices: usize) -> FindLoop {
        FindLoop { pv: vec![Vertex::default(); nvertices], neighbours: Vec::new() }
    }

    /// Whether the edge between `u` and `v` is part of a loop.
    pub fn is_loop_edge(&self, u: usize, v: usize) -> bool {
        let pv = &self.pv;
        if pv[u].parent == v as i32 && pv[u].shallowest_reachable >= pv[u].depth {
            return false;
        }
        if pv[v].parent == u as i32 && pv[v].shallowest_reachable >= pv[v].depth {
            return false;
        }
        true
    }

    fn is_bridge_oneway(&self, u: usize, v: usize) -> Option<(i32, i32)> {
        let pv = &self.pv;
        if pv[u].parent != v as i32 {
            return None;
        }
        if pv[u].shallowest_reachable < pv[u].depth {
            return None;
        }
        let r = pv[u].component_root as usize;
        Some((pv[u].subtree_size, pv[r].subtree_size - pv[u].subtree_size))
    }

    /// If the edge between `u` and `v` is a bridge, the numbers of
    /// vertices that would be left connected to `u` and to `v` without
    /// it.
    pub fn is_bridge(&self, u: usize, v: usize) -> Option<(i32, i32)> {
        self.is_bridge_oneway(u, v)
            .or_else(|| self.is_bridge_oneway(v, u).map(|(v_side, u_side)| (u_side, v_side)))
    }

    /// Searches the graph on vertices `0..nvertices` whose edges are given
    /// by `neighbours`, which is called with a vertex and a list to add
    /// that vertex's neighbours to. Returns whether there is any loop.
    ///
    /// The order of each list decides the shape of the search tree, though
    /// not which edges are bridges.
    pub fn run(&mut self, nvertices: usize, mut neighbours: impl FnMut(usize, &mut Vec<i32>)) -> bool {
        let pv = &mut self.pv[..nvertices];
        let mut any_loop = false;

        for (u, vertex) in pv.iter_mut().enumerate() {
            *vertex = Vertex {
                depth: -1,
                shallowest_reachable: nvertices as i32,
                subtree_size: 1,
                parent: -1,
                component_root: u as i32,
                prev: u as i32 - 1,
                next: if u == nvertices - 1 { -1 } else { u as i32 + 1 },
            };
        }

        // The vertices still to visit form a linked list, to which each
        // vertex's unvisited neighbours are added just before it: so they
        // are visited next, and then the vertex itself a second time, on
        // the way back up.
        let mut v: i32 = if nvertices == 0 { -1 } else { 0 };
        while v != -1 {
            let u = v as usize;
            if pv[u].depth < 0 {
                // Our first visit to the node (on the way down the search).
                if pv[u].parent < 0 {
                    pv[u].depth = 0;
                    pv[u].component_root = u as i32;
                } else {
                    let parent = pv[u].parent as usize;
                    pv[u].depth = pv[parent].depth + 1;
                    pv[u].component_root = pv[parent].component_root;
                }

                // Schedule visits to the neighbours, and then back here.
                self.neighbours.clear();
                neighbours(u, &mut self.neighbours);
                for &w in &self.neighbours {
                    if w == pv[u].parent {
                        continue;
                    }
                    let wu = w as usize;
                    if pv[wu].depth < 0 {
                        pv[wu].parent = u as i32;
                        // Remove the neighbour from the linked list.
                        let (prev, next) = (pv[wu].prev, pv[wu].next);
                        if prev >= 0 {
                            pv[prev as usize].next = next;
                        }
                        if next >= 0 {
                            pv[next as usize].prev = prev;
                        }
                        // Add it to the start of the list.
                        let before = pv[v as usize].prev;
                        pv[wu].prev = before;
                        pv[wu].next = v;
                        if before >= 0 {
                            pv[before as usize].next = w;
                        }
                        pv[v as usize].prev = w;
                        // Mark this as the next node to visit.
                        v = w;
                    } else {
                        // A back edge.
                        pv[u].shallowest_reachable = pv[u].shallowest_reachable.min(pv[wu].depth);
                        any_loop = true;
                    }
                }
            } else {
                // Wrapping up: pass the totals to the parent.
                if pv[u].parent >= 0 {
                    let parent = pv[u].parent as usize;
                    pv[parent].subtree_size += pv[u].subtree_size;
                    pv[parent].shallowest_reachable =
                        pv[parent].shallowest_reachable.min(pv[u].shallowest_reachable);
                }
                v = pv[u].next;
            }
        }

        any_loop
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::RandomState;
    use core::ffi::{c_int, c_void};

    // The original, for comparison.
    #[repr(C)]
    struct CState {
        _private: [u8; 0],
    }
    type CNeighbour = unsafe extern "C" fn(c_int, *mut c_void) -> c_int;
    extern "C" {
        fn findloop_new_state(nvertices: c_int) -> *mut CState;
        fn findloop_free_state(state: *mut CState);
        fn findloop_run(
            state: *mut CState,
            nvertices: c_int,
            neighbour: CNeighbour,
            ctx: *mut c_void,
        ) -> bool;
        fn findloop_is_loop_edge(state: *mut CState, u: c_int, v: c_int) -> bool;
        fn findloop_is_bridge(
            state: *mut CState,
            u: c_int,
            v: c_int,
            u_vertices: *mut c_int,
            v_vertices: *mut c_int,
        ) -> bool;
    }

    struct Ctx<'a> {
        adjacency: &'a [Vec<i32>],
        vertex: usize,
        pos: usize,
    }

    unsafe extern "C" fn c_neighbour(vertex: c_int, ctx: *mut c_void) -> c_int {
        unsafe {
            let ctx = &mut *(ctx as *mut Ctx);
            if vertex >= 0 {
                ctx.vertex = vertex as usize;
                ctx.pos = 0;
            }
            let list = &ctx.adjacency[ctx.vertex];
            if ctx.pos >= list.len() {
                return -1;
            }
            ctx.pos += 1;
            list[ctx.pos - 1]
        }
    }

    fn random_graph(rs: &mut RandomState, n: usize, edges: usize) -> Vec<Vec<i32>> {
        let mut adjacency = vec![Vec::new(); n];
        for _ in 0..edges {
            let (a, b) = (rs.upto(n as u64) as usize, rs.upto(n as u64) as usize);
            if a != b && !adjacency[a].contains(&(b as i32)) {
                adjacency[a].push(b as i32);
                adjacency[b].push(a as i32);
            }
        }
        adjacency
    }

    #[test]
    fn matches_c_on_random_graphs() {
        let mut rs = RandomState::new(b"findloop");
        for round in 0..200 {
            let n = 1 + rs.upto(if round < 80 { 8 } else { 60 }) as usize;
            // From forests to dense graphs.
            let edges = rs.upto(1 + n as u64 * [1, 1, 2, 3][round % 4]) as usize;
            let adjacency = random_graph(&mut rs, n, edges);

            let mut fl = FindLoop::new(n);
            let any = fl.run(n, |u, out| out.extend_from_slice(&adjacency[u]));
            unsafe {
                let c = findloop_new_state(n as c_int);
                let mut ctx = Ctx { adjacency: &adjacency, vertex: 0, pos: 0 };
                let c_any = findloop_run(c, n as c_int, c_neighbour, &mut ctx as *mut Ctx as *mut c_void);
                assert_eq!(any, c_any, "{adjacency:?}");
                for u in 0..n {
                    for &v in &adjacency[u] {
                        let v = v as usize;
                        assert_eq!(
                            fl.is_loop_edge(u, v),
                            findloop_is_loop_edge(c, u as c_int, v as c_int),
                            "{u}-{v} in {adjacency:?}"
                        );
                        let (mut us, mut vs) = (-1, -1);
                        let bridge = findloop_is_bridge(c, u as c_int, v as c_int, &mut us, &mut vs);
                        assert_eq!(
                            fl.is_bridge(u, v),
                            bridge.then_some((us, vs)),
                            "{u}-{v} in {adjacency:?}"
                        );
                    }
                }
                findloop_free_state(c);
            }
        }
    }

    #[test]
    fn bridges_and_loops_are_told_apart() {
        // A triangle 0-1-2 with a tail 2-3-4, and a separate edge 5-6.
        let adjacency: Vec<Vec<i32>> =
            vec![vec![1, 2], vec![0, 2], vec![0, 1, 3], vec![2, 4], vec![3], vec![6], vec![5], vec![]];
        let mut fl = FindLoop::new(8);
        assert!(fl.run(8, |u, out| out.extend_from_slice(&adjacency[u])));
        for (u, v) in [(0, 1), (1, 2), (0, 2)] {
            assert!(fl.is_loop_edge(u, v) && fl.is_loop_edge(v, u));
            assert_eq!(fl.is_bridge(u, v), None);
        }
        assert!(!fl.is_loop_edge(2, 3) && !fl.is_loop_edge(4, 3));
        // The sizes are of the two sides, in the order asked.
        assert_eq!(fl.is_bridge(2, 3), Some((3, 2)));
        assert_eq!(fl.is_bridge(3, 2), Some((2, 3)));
        assert_eq!(fl.is_bridge(3, 4), Some((4, 1)));
        assert_eq!(fl.is_bridge(5, 6), Some((1, 1)));

        // A tree has no loops; the state can be used again.
        let tree: Vec<Vec<i32>> = vec![vec![1, 2], vec![0], vec![0, 3], vec![2]];
        assert!(!fl.run(4, |u, out| out.extend_from_slice(&tree[u])));
        assert_eq!(fl.is_bridge(0, 2), Some((2, 2)));
        assert!(!fl.run(0, |_, _| unreachable!()));
    }
}
