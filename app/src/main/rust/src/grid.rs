//! The grids of `grid.c`: planar graphs of faces, edges and dots, in the
//! shapes Loopy offers.
//!
//! A grid is built in two steps, as in the C: a shape lists its faces as
//! rings of dots, found by their coordinates, and `make_consistent`
//! works out the edges and every list that hangs off a face or a dot.
//! The order of everything (dots as first met, edges as first met going
//! round the faces, the lists round a dot starting from the last face
//! that names it) is the C's, because the puzzles number things by it.
//!
//! The Penrose, hat and spectre tilings themselves are still the C's
//! (`penrose.c`, `penrose-legacy.c`, `hat.c`, `spectre.c`); this module
//! asks them for tiles and builds the grid from what they hand over.

use crate::dsf::Dsf;
use crate::random::RandomState;
use crate::sys;
use crate::util;
use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::Cell;
use core::ffi::{c_char, c_int, c_uint, c_void, CStr};

/// The shapes, numbered as `grid_type` in `grid.h`.
pub const GRID_SQUARE: i32 = 0;
pub const GRID_HONEYCOMB: i32 = 1;
pub const GRID_TRIANGULAR: i32 = 2;
pub const GRID_SNUBSQUARE: i32 = 3;
pub const GRID_CAIRO: i32 = 4;
pub const GRID_GREATHEXAGONAL: i32 = 5;
pub const GRID_KAGOME: i32 = 6;
pub const GRID_OCTAGONAL: i32 = 7;
pub const GRID_KITE: i32 = 8;
pub const GRID_FLORET: i32 = 9;
pub const GRID_DODECAGONAL: i32 = 10;
pub const GRID_GREATDODECAGONAL: i32 = 11;
pub const GRID_GREATGREATDODECAGONAL: i32 = 12;
pub const GRID_COMPASSDODECAGONAL: i32 = 13;
pub const GRID_PENROSE_P2: i32 = 14;
pub const GRID_PENROSE_P3: i32 = 15;
pub const GRID_HATS: i32 = 16;
pub const GRID_SPECTRES: i32 = 17;

/// An edge: the dots it joins and the faces either side of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge {
    pub dot1: u32,
    pub dot2: u32,
    /// `None` for the outside of the grid.
    pub face1: Option<u32>,
    pub face2: Option<u32>,
}

impl Edge {
    /// The face on the other side from `face`.
    pub fn other_face(&self, face: u32) -> Option<u32> {
        if self.face1 == Some(face) {
            self.face2
        } else {
            self.face1
        }
    }
}

/// A grid, immutable once made.
pub struct Grid {
    pub edges: Vec<Edge>,
    face_start: Vec<u32>,
    face_edges: Vec<u32>,
    face_dots: Vec<u32>,
    dot_start: Vec<u32>,
    dot_edges: Vec<u32>,
    /// `OUTSIDE` for the outside.
    dot_faces: Vec<u32>,
    dot_xy: Vec<(i32, i32)>,
    /// The incentre of each face, once somebody has asked for it.
    incentres: Vec<Cell<Option<(i32, i32)>>>,
    pub lowest_x: i32,
    pub lowest_y: i32,
    pub highest_x: i32,
    pub highest_y: i32,
    /// About the length of a side of one tile, in grid coordinates.
    pub tilesize: i32,
}

/// The outside, in `Grid::dot_faces`.
pub const OUTSIDE: u32 = u32::MAX;

/// A grid being made: its dots, and its faces as rings of dots.
struct Builder {
    tilesize: i32,
    dots: Vec<(i32, i32)>,
    /// The dots by where they are.
    points: BTreeMap<(i32, i32), u32>,
    /// Where each face starts in `face_dots`.
    face_start: Vec<u32>,
    face_dots: Vec<u32>,
}

impl Builder {
    fn new() -> Builder {
        Builder {
            tilesize: 0,
            dots: Vec::new(),
            points: BTreeMap::new(),
            face_start: Vec::new(),
            face_dots: Vec::new(),
        }
    }

    /// Starts a face with `order` corners, to be filled in by `set_dot`.
    fn add_face(&mut self, order: usize) {
        self.face_start.push(self.face_dots.len() as u32);
        self.face_dots.resize(self.face_dots.len() + order, u32::MAX);
    }

    /// A new dot, without asking whether one is there already.
    fn add_dot(&mut self, x: i32, y: i32) -> u32 {
        self.dots.push((x, y));
        self.dots.len() as u32 - 1
    }

    /// The dot at a point, made if it is not there yet.
    fn get_dot(&mut self, x: i32, y: i32) -> u32 {
        if let Some(&d) = self.points.get(&(x, y)) {
            return d;
        }
        let d = self.add_dot(x, y);
        self.points.insert((x, y), d);
        d
    }

    /// Makes the dot at a point a corner of the face added last.
    fn corner(&mut self, position: usize, x: i32, y: i32) {
        let d = self.get_dot(x, y);
        self.set_dot(d, position);
    }

    /// Makes a dot a corner of the face added last.
    fn set_dot(&mut self, d: u32, position: usize) {
        let start = *self.face_start.last().unwrap() as usize;
        self.face_dots[start + position] = d;
    }

    fn num_faces(&self) -> usize {
        self.face_start.len()
    }

    fn face(&self, f: usize) -> &[u32] {
        let end = self.face_start.get(f + 1).map_or(self.face_dots.len(), |&e| e as usize);
        &self.face_dots[self.face_start[f] as usize..end]
    }

    /// Cuts a patch of a tiling down to its largest solid part: the
    /// tilings hand over a ragged region, with tiles hanging on by a
    /// corner or cut off altogether.
    ///
    /// A dot is landlocked when every edge at it has a face on both
    /// sides. The landlocked dots are grouped by the edges between
    /// them, and the faces kept are those touching the largest group
    /// (of groups the same size, the one whose `Dsf` root comes first).
    /// If no dot is landlocked, nothing is kept, or with `rescue` what
    /// `largest_joined_faces` says.
    ///
    /// The C keeps a table of every pair of dots for this, which is
    /// 400 megabytes at ten thousand dots; here each dot lists the dots
    /// it has an edge to.
    fn trim_vigorously(&mut self, rescue: bool) {
        let nd = self.dots.len();
        let nf = self.num_faces();
        if nd == 0 {
            // (No tiles at all, where the C stops on an assertion.)
            return;
        }
        // For each dot, the dots that follow it and the dots that come
        // before it going round some face.
        let mut next: Vec<Vec<u32>> = vec![Vec::new(); nd];
        let mut prev: Vec<Vec<u32>> = vec![Vec::new(); nd];
        for f in 0..nf {
            let dots = self.face(f);
            let mut dot0 = dots[dots.len() - 1];
            for &dot1 in dots {
                next[dot0 as usize].push(dot1);
                prev[dot1 as usize].push(dot0);
                dot0 = dot1;
            }
        }
        for list in next.iter_mut().chain(prev.iter_mut()) {
            list.sort_unstable();
            list.dedup();
        }

        let landlocked: Vec<bool> = (0..nd).map(|i| next[i] == prev[i]).collect();
        let mut dsf = Dsf::new(nd);
        for i in 0..nd {
            if !landlocked[i] {
                continue;
            }
            for &j in &next[i] {
                let j = j as usize;
                if j < i && landlocked[j] {
                    dsf.merge(i, j);
                }
            }
        }

        let mut size = 0;
        let mut best = usize::MAX;
        for i in 0..nd {
            if landlocked[i] && dsf.canonify(i) == i {
                let newsize = dsf.size(i);
                if newsize > size {
                    best = i;
                    size = newsize;
                }
            }
        }

        let keep_face: Vec<bool> = if best != usize::MAX {
            (0..nf).map(|f| self.face(f).iter().any(|&d| dsf.canonify(d as usize) == best)).collect()
        } else if rescue {
            self.largest_joined_faces()
        } else {
            vec![false; nf]
        };

        let mut keep_dot = vec![false; nd];
        let mut face_start = Vec::new();
        let mut face_dots = Vec::new();
        for f in 0..nf {
            let dots = self.face(f);
            if keep_face[f] {
                face_start.push(face_dots.len() as u32);
                face_dots.extend_from_slice(dots);
                for &d in dots {
                    keep_dot[d as usize] = true;
                }
            }
        }

        let mut renumber = vec![u32::MAX; nd];
        let mut dots = Vec::new();
        for i in 0..nd {
            if keep_dot[i] {
                renumber[i] = dots.len() as u32;
                dots.push(self.dots[i]);
            }
        }
        for d in face_dots.iter_mut() {
            *d = renumber[*d as usize];
        }
        self.dots = dots;
        self.face_start = face_start;
        self.face_dots = face_dots;
        self.points.clear();
    }

    /// The faces to keep of a patch too small to have a landlocked dot
    /// in it: the largest set joined edge to edge (of sets the same
    /// size, the one with the earliest face). The C keeps none: it
    /// says so of an old Penrose description, which is left alone, and
    /// of the others makes a grid of nothing.
    fn largest_joined_faces(&self) -> Vec<bool> {
        let nf = self.num_faces();
        if nf == 0 {
            return Vec::new();
        }
        let mut dsf = Dsf::new(nf);
        let mut seen: BTreeMap<(u32, u32), usize> = BTreeMap::new();
        for f in 0..nf {
            let dots = self.face(f);
            for j in 0..dots.len() {
                let (a, b) = (dots[j], dots[(j + 1) % dots.len()]);
                if let Some(&other) = seen.get(&(a.min(b), a.max(b))) {
                    dsf.merge(f, other);
                } else {
                    seen.insert((a.min(b), a.max(b)), f);
                }
            }
        }
        let mut best = 0;
        for f in 1..nf {
            if dsf.size(f) > dsf.size(best) {
                best = f;
            }
        }
        (0..nf).map(|f| dsf.equivalent(f, best)).collect()
    }

    /// Works out the edges, and the lists of edges round each face and
    /// of edges and faces round each dot, from the faces' dots.
    fn finish(mut self) -> Grid {
        let nf = self.num_faces();
        let nd = self.dots.len();
        self.face_start.push(self.face_dots.len() as u32);
        let face_start = self.face_start;
        let face_dots = self.face_dots;
        let range = |f: usize| face_start[f] as usize..face_start[f + 1] as usize;

        // The edges, in the order the faces come to them. An edge is
        // waiting until its second face turns up.
        let mut edges: Vec<Edge> = Vec::new();
        let mut waiting: BTreeMap<(u32, u32), u32> = BTreeMap::new();
        for f in 0..nf {
            let dots = &face_dots[range(f)];
            for j in 0..dots.len() {
                let dot1 = dots[j];
                let dot2 = dots[(j + 1) % dots.len()];
                let key = (dot1.min(dot2), dot1.max(dot2));
                if let Some(found) = waiting.remove(&key) {
                    edges[found as usize].face2 = Some(f as u32);
                } else {
                    waiting.insert(key, edges.len() as u32);
                    edges.push(Edge { dot1, dot2, face1: Some(f as u32), face2: None });
                }
            }
        }
        drop(waiting);

        // The edges of each face: edge k joins dot k and dot k + 1.
        let mut face_edges = vec![u32::MAX; face_dots.len()];
        for (i, e) in edges.iter().enumerate() {
            for f in [e.face1, e.face2].into_iter().flatten() {
                let r = range(f as usize);
                let dots = &face_dots[r.clone()];
                let order = dots.len();
                let k = dots.iter().position(|&d| d == e.dot1).expect("edge's dot is on its face");
                let k2 = (k + 1) % order;
                if dots[k2] == e.dot2 {
                    assert!(face_edges[r.start + k] == u32::MAX);
                    face_edges[r.start + k] = i as u32;
                    continue;
                }
                let k2 = (k + order - 1) % order;
                if dots[k2] == e.dot2 {
                    assert!(face_edges[r.start + k2] == u32::MAX);
                    face_edges[r.start + k2] = i as u32;
                    continue;
                }
                panic!("Grid broken: bad edge-face relationship");
            }
        }

        // How many edges meet at each dot.
        let mut dot_start = vec![0u32; nd + 1];
        for e in &edges {
            dot_start[e.dot1 as usize + 1] += 1;
            dot_start[e.dot2 as usize + 1] += 1;
        }
        for d in 0..nd {
            assert!(dot_start[d + 1] >= 2);
            dot_start[d + 1] += dot_start[d];
        }
        let total = dot_start[nd] as usize;
        let mut dot_edges = vec![u32::MAX; total];
        let mut dot_faces = vec![OUTSIDE; total];

        // Each dot starts from one face it is on: the last, as it
        // happens.
        for f in 0..nf {
            for &d in &face_dots[range(f)] {
                dot_faces[dot_start[d as usize] as usize] = f as u32;
            }
        }

        for d in 0..nd {
            let base = dot_start[d] as usize;
            let order = (dot_start[d + 1] - dot_start[d]) as usize;
            let other = |e: u32, f: u32| edges[e as usize].other_face(f).unwrap_or(OUTSIDE);
            let place = |f: u32| {
                let r = range(f as usize);
                (
                    r.start,
                    r.len(),
                    face_dots[r].iter().position(|&x| x as usize == d).expect("dot is on its face"),
                )
            };

            // Clockwise round the dot, until back at the start or at
            // the outside.
            let mut current_face1 = 0;
            loop {
                let f = dot_faces[base + current_face1];
                assert!(f != OUTSIDE);
                let (start, len, j) = place(f);
                let e = face_edges[start + (j + len - 1) % len];
                dot_edges[base + current_face1] = e;
                current_face1 += 1;
                if current_face1 == order {
                    break;
                }
                dot_faces[base + current_face1] = other(e, f);
                if dot_faces[base + current_face1] == OUTSIDE {
                    break;
                }
            }
            if current_face1 == order {
                continue;
            }

            // The dot is on the boundary: go the other way round from
            // the start for the rest.
            let mut current_face2 = 0;
            loop {
                let f = dot_faces[base + current_face2];
                assert!(f != OUTSIDE);
                let (start, _, j) = place(f);
                let e = face_edges[start + j];
                current_face2 = if current_face2 == 0 { order - 1 } else { current_face2 - 1 };
                dot_edges[base + current_face2] = e;
                if current_face2 == current_face1 {
                    break;
                }
                dot_faces[base + current_face2] = other(e, f);
                assert!(dot_faces[base + current_face2] != OUTSIDE);
            }
        }

        let (mut lowest_x, mut lowest_y, mut highest_x, mut highest_y) = (0, 0, 0, 0);
        for (i, &(x, y)) in self.dots.iter().enumerate() {
            if i == 0 {
                (lowest_x, highest_x, lowest_y, highest_y) = (x, x, y, y);
            } else {
                lowest_x = lowest_x.min(x);
                highest_x = highest_x.max(x);
                lowest_y = lowest_y.min(y);
                highest_y = highest_y.max(y);
            }
        }

        Grid {
            edges,
            face_start,
            face_edges,
            face_dots,
            dot_start,
            dot_edges,
            dot_faces,
            dot_xy: self.dots,
            incentres: vec![Cell::new(None); nf],
            lowest_x,
            lowest_y,
            highest_x,
            highest_y,
            tilesize: self.tilesize,
        }
    }
}

impl Grid {
    pub fn num_faces(&self) -> usize {
        self.face_start.len() - 1
    }

    pub fn num_edges(&self) -> usize {
        self.edges.len()
    }

    pub fn num_dots(&self) -> usize {
        self.dot_xy.len()
    }

    /// The edges round a face, clockwise: edge `i` joins dot `i` to dot
    /// `i + 1`.
    pub fn face_edges(&self, face: usize) -> &[u32] {
        &self.face_edges[self.face_start[face] as usize..self.face_start[face + 1] as usize]
    }

    /// The corners of a face, clockwise.
    pub fn face_dots(&self, face: usize) -> &[u32] {
        &self.face_dots[self.face_start[face] as usize..self.face_start[face + 1] as usize]
    }

    pub fn face_order(&self, face: usize) -> usize {
        (self.face_start[face + 1] - self.face_start[face]) as usize
    }

    /// The edges that meet at a dot, clockwise.
    pub fn dot_edges(&self, dot: usize) -> &[u32] {
        &self.dot_edges[self.dot_start[dot] as usize..self.dot_start[dot + 1] as usize]
    }

    /// The faces round a dot, clockwise, with `OUTSIDE` for the outside
    /// of the grid: face `i` lies between edges `i` and `i + 1`.
    pub fn dot_faces(&self, dot: usize) -> &[u32] {
        &self.dot_faces[self.dot_start[dot] as usize..self.dot_start[dot + 1] as usize]
    }

    pub fn dot_order(&self, dot: usize) -> usize {
        (self.dot_start[dot + 1] - self.dot_start[dot]) as usize
    }

    /// Where a dot is, in grid coordinates.
    pub fn dot_xy(&self, dot: usize) -> (i32, i32) {
        self.dot_xy[dot]
    }

    /// The edge nearest a point, if the point is near enough to one:
    /// within the circle that has the edge as its diameter.
    pub fn nearest_edge(&self, x: i32, y: i32) -> Option<usize> {
        let sq = |v: i64| v * v;
        let (x, y) = (x as i64, y as i64);
        let mut best: Option<(usize, f64)> = None;
        for (i, e) in self.edges.iter().enumerate() {
            let (x1, y1) = self.dot_xy[e.dot1 as usize];
            let (x2, y2) = self.dot_xy[e.dot2 as usize];
            let (x1, y1, x2, y2) = (x1 as i64, y1 as i64, x2 as i64, y2 as i64);
            // The squared lengths of the edge and of the lines from its
            // ends to the point. The point must be between the ends.
            let e2 = sq(x1 - x2) + sq(y1 - y2);
            let a2 = sq(x1 - x) + sq(y1 - y);
            let b2 = sq(x2 - x) + sq(y2 - y);
            if a2 >= e2 + b2 || b2 >= e2 + a2 {
                continue;
            }
            // Twice the area of the triangle, over its base.
            let det = (x1 * y2 - x2 * y1 + x2 * y - x * y2 + x * y1 - x1 * y).abs();
            let dist = det as f64 / unsafe { sys::sqrt(e2 as f64) };
            if 4.0 * (dist * dist) > e2 as f64 {
                continue;
            }
            if best.is_none_or(|(_, d)| dist < d) {
                best = Some((i, dist));
            }
        }
        best.map(|(i, _)| i)
    }

    /// The centre of the largest circle that fits in a face: where to
    /// write in it.
    pub fn incentre(&self, face: usize) -> (i32, i32) {
        if let Some(c) = self.incentres[face].get() {
            return c;
        }
        let c = self.find_incentre(face);
        self.incentres[face].set(Some(c));
        c
    }

    /// The largest circle in a polygon touches three of its edges and
    /// corners, so every three of them are tried: the circle (or two)
    /// that touches all three is found, and the best kept of those with
    /// their centre inside the polygon, judged by how far the centre is
    /// from the nearest edge or corner of all.
    fn find_incentre(&self, face: usize) -> (i32, i32) {
        let fdots: Vec<(i32, i32)> = self.face_dots(face).iter().map(|&d| self.dot_xy[d as usize]).collect();
        // The ends of each edge as the edge itself has them, which may
        // be either way round.
        let fedges: Vec<((i32, i32), (i32, i32))> = self
            .face_edges(face)
            .iter()
            .map(|&e| {
                let e = &self.edges[e as usize];
                (self.dot_xy[e.dot1 as usize], self.dot_xy[e.dot2 as usize])
            })
            .collect();
        let order = fdots.len();
        let sqrt = |v: f64| unsafe { sys::sqrt(v) };

        let mut bestdist = 0.0f64;
        let (mut xbest, mut ybest) = (0.0f64, 0.0f64);

        // Things 0..order are the edges, order..2*order the corners.
        let mut edge1 = [(0i32, 0i32); 3];
        let mut edge2 = [(0i32, 0i32); 3];
        let mut dots = [(0i32, 0i32); 3];
        let (mut nedges, mut ndots) = (0usize, 0usize);
        macro_rules! take {
            ($i:expr) => {
                if $i < order {
                    edge1[nedges] = fdots[$i];
                    edge2[nedges] = fdots[($i + 1) % order];
                    nedges += 1;
                } else {
                    dots[ndots] = fdots[$i - order];
                    ndots += 1;
                }
            };
        }
        macro_rules! drop_last {
            ($i:expr) => {
                if $i < order {
                    nedges -= 1;
                } else {
                    ndots -= 1;
                }
            };
        }

        let mut i = 0;
        while i + 2 < 2 * order {
            take!(i);
            let mut j = i + 1;
            while j + 1 < 2 * order {
                take!(j);
                for k in j + 1..2 * order {
                    let mut cx = [0.0f64; 2];
                    let mut cy = [0.0f64; 2];
                    let mut cn = 0;
                    take!(k);

                    if nedges == 3 {
                        // Three edges: a point the same distance from
                        // three lines, which is three linear equations
                        // in x, y and the distance.
                        let mut matrix = [0.0f64; 9];
                        let mut vector = [0.0f64; 3];
                        for m in 0..3 {
                            let ((x1, y1), (x2, y2)) = (edge1[m], edge2[m]);
                            let (dx, dy) = (x2 - x1, y2 - y1);
                            matrix[3 * m] = dy as f64;
                            matrix[3 * m + 1] = -dx as f64;
                            matrix[3 * m + 2] = -sqrt(dx as f64 * dx as f64 + dy as f64 * dy as f64);
                            vector[m] = x1 as f64 * dy as f64 - y1 as f64 * dx as f64;
                        }
                        if let Some(v) = solve_3x3_matrix(&matrix, &vector) {
                            cx[cn] = v[0];
                            cy[cn] = v[1];
                            cn += 1;
                        }
                    } else if nedges == 2 {
                        // Two edges and a corner: the centre lies on
                        // the line that bisects the edges, at a point
                        // found from a quadratic.
                        let mut eqs = [[0.0f64; 4]; 2];
                        for m in 0..2 {
                            let ((x1, y1), (x2, y2)) = (edge1[m], edge2[m]);
                            let (dx, dy) = (x2 - x1, y2 - y1);
                            eqs[m][0] = dy as f64;
                            eqs[m][1] = -dx as f64;
                            // (The C does these two in integers.)
                            eqs[m][2] = -sqrt(dx.wrapping_mul(dx).wrapping_add(dy.wrapping_mul(dy)) as f64);
                            eqs[m][3] = x1.wrapping_mul(dy).wrapping_sub(y1.wrapping_mul(dx)) as f64;
                        }
                        let eq = [
                            eqs[0][0] * eqs[1][2] - eqs[1][0] * eqs[0][2],
                            eqs[0][1] * eqs[1][2] - eqs[1][1] * eqs[0][2],
                            eqs[0][3] * eqs[1][2] - eqs[1][3] * eqs[0][2],
                        ];
                        let (xt, yt);
                        if eq[0].abs() < eq[1].abs() {
                            xt = [1.0, 0.0];
                            yt = [-eq[0] / eq[1], eq[2] / eq[1]];
                        } else {
                            yt = [1.0, 0.0];
                            xt = [-eq[1] / eq[0], eq[2] / eq[0]];
                        }
                        let rt = [
                            -(eqs[0][0] * xt[0] + eqs[0][1] * yt[0]) / eqs[0][2],
                            (eqs[0][3] - eqs[0][0] * xt[1] - eqs[0][1] * yt[1]) / eqs[0][2],
                        ];
                        let (px, py) = (dots[0].0 as f64, dots[0].1 as f64);
                        let mut q = [-rt[0] * rt[0], -2.0 * rt[0] * rt[1], -rt[1] * rt[1]];
                        q[0] += xt[0] * xt[0];
                        q[1] += 2.0 * xt[0] * (xt[1] - px);
                        q[2] += (xt[1] - px) * (xt[1] - px);
                        q[0] += yt[0] * yt[0];
                        q[1] += 2.0 * yt[0] * (yt[1] - py);
                        q[2] += (yt[1] - py) * (yt[1] - py);
                        let disc = q[1] * q[1] - 4.0 * q[0] * q[2];
                        if disc >= 0.0 {
                            let disc = sqrt(disc);
                            let t = (-q[1] + disc) / (2.0 * q[0]);
                            cx[cn] = xt[0] * t + xt[1];
                            cy[cn] = yt[0] * t + yt[1];
                            cn += 1;
                            let t = (-q[1] - disc) / (2.0 * q[0]);
                            cx[cn] = xt[0] * t + xt[1];
                            cy[cn] = yt[0] * t + yt[1];
                            cn += 1;
                        }
                    } else if nedges == 1 {
                        // Two corners and an edge: the centre lies on
                        // the line midway between the corners.
                        let (xt, yt, halfsep);
                        {
                            let ((x1, y1), (x2, y2)) = (dots[0], dots[1]);
                            let (dx, dy) = (x2 - x1, y2 - y1);
                            let d = sqrt(dx as f64 * dx as f64 + dy as f64 * dy as f64);
                            xt = [-dy as f64 / d, (x1 + x2) as f64 / 2.0];
                            yt = [dx as f64 / d, (y1 + y2) as f64 / 2.0];
                            halfsep = 0.5 * d;
                        }
                        let rt;
                        {
                            let ((x1, y1), (x2, y2)) = (edge1[0], edge2[0]);
                            let (dx, dy) = (x2 - x1, y2 - y1);
                            let d = sqrt(dx as f64 * dx as f64 + dy as f64 * dy as f64);
                            rt = [
                                (xt[0] * dy as f64 - yt[0] * dx as f64) / d,
                                ((xt[1] - x1 as f64) * dy as f64 - (yt[1] - y1 as f64) * dx as f64) / d,
                            ];
                        }
                        let mut q = [rt[0] * rt[0], 2.0 * rt[0] * rt[1], rt[1] * rt[1]];
                        q[0] -= 1.0;
                        q[2] -= halfsep * halfsep;
                        let disc = q[1] * q[1] - 4.0 * q[0] * q[2];
                        if disc >= 0.0 {
                            let disc = sqrt(disc);
                            let t = (-q[1] + disc) / (2.0 * q[0]);
                            cx[cn] = xt[0] * t + xt[1];
                            cy[cn] = yt[0] * t + yt[1];
                            cn += 1;
                            let t = (-q[1] - disc) / (2.0 * q[0]);
                            cx[cn] = xt[0] * t + xt[1];
                            cy[cn] = yt[0] * t + yt[1];
                            cn += 1;
                        }
                    } else {
                        // Three corners: the centre of the circle
                        // through them.
                        let mut matrix = [0.0f64; 4];
                        let mut vector = [0.0f64; 2];
                        for m in 0..2 {
                            let ((x1, y1), (x2, y2)) = (dots[m], dots[m + 1]);
                            let (dx, dy) = (x2 - x1, y2 - y1);
                            matrix[2 * m] = (2 * dx) as f64;
                            matrix[2 * m + 1] = (2 * dy) as f64;
                            vector[m] = dx as f64 * dx as f64
                                + dy as f64 * dy as f64
                                + 2.0 * x1 as f64 * dx as f64
                                + 2.0 * y1 as f64 * dy as f64;
                        }
                        if let Some(v) = solve_2x2_matrix(&matrix, &vector) {
                            cx[cn] = v[0];
                            cy[cn] = v[1];
                            cn += 1;
                        }
                    }

                    for m in 0..cn {
                        let (x, y) = (cx[m], cy[m]);

                        // Is the point inside the polygon? Count the
                        // edges a line from it crosses.
                        let mut inside = false;
                        for &((xs, ys), (xe, ye)) in &fedges {
                            let (ysf, yef) = (ys as f64, ye as f64);
                            if (y >= ysf && y < yef) || (y >= yef && y < ysf) {
                                let (mut num, mut denom) = (xe - xs, ye - ys);
                                if denom < 0 {
                                    num = -num;
                                    denom = -denom;
                                }
                                if (x - xs as f64) * denom as f64 >= (y - ysf) * num as f64 {
                                    inside = !inside;
                                }
                            }
                        }
                        if !inside {
                            continue;
                        }

                        // How far it is from the nearest corner or
                        // edge, squared.
                        let mut mindist = f64::INFINITY;
                        for &(xp, yp) in &fdots {
                            let (dx, dy) = (x - xp as f64, y - yp as f64);
                            let dist = dx * dx + dy * dy;
                            if mindist > dist {
                                mindist = dist;
                            }
                        }
                        for &((xs, ys), (xe, ye)) in &fedges {
                            let (edx, edy) = (xe - xs, ye - ys);
                            let (pdx, pdy) = (x - xs as f64, y - ys as f64);
                            let pde = pdx * edx as f64 + pdy * edy as f64;
                            let ede = edx as i64 * edx as i64 + edy as i64 * edy as i64;
                            if 0.0 < pde && pde < ede as f64 {
                                let pdre = pdx * edy as f64 - pdy * edx as f64;
                                let sqlen = pdre * pdre / ede as f64;
                                if mindist > sqlen {
                                    mindist = sqlen;
                                }
                            }
                        }

                        if bestdist < mindist {
                            bestdist = mindist;
                            xbest = x;
                            ybest = y;
                        }
                    }

                    drop_last!(k);
                }
                drop_last!(j);
                j += 1;
            }
            drop_last!(i);
            i += 1;
        }

        assert!(bestdist > 0.0);
        ((xbest + 0.5) as i32, (ybest + 0.5) as i32)
    }
}

fn solve_2x2_matrix(mx: &[f64; 4], vin: &[f64; 2]) -> Option<[f64; 2]> {
    let det = mx[0] * mx[3] - mx[1] * mx[2];
    if det == 0.0 {
        return None;
    }
    let inv = [mx[3] / det, -mx[1] / det, -mx[2] / det, mx[0] / det];
    Some([inv[0] * vin[0] + inv[1] * vin[1], inv[2] * vin[0] + inv[3] * vin[1]])
}

fn solve_3x3_matrix(mx: &[f64; 9], vin: &[f64; 3]) -> Option<[f64; 3]> {
    let det = mx[0] * mx[4] * mx[8] + mx[1] * mx[5] * mx[6] + mx[2] * mx[3] * mx[7]
        - mx[0] * mx[5] * mx[7]
        - mx[1] * mx[3] * mx[8]
        - mx[2] * mx[4] * mx[6];
    if det == 0.0 {
        return None;
    }
    let inv = [
        (mx[4] * mx[8] - mx[5] * mx[7]) / det,
        (mx[2] * mx[7] - mx[1] * mx[8]) / det,
        (mx[1] * mx[5] - mx[2] * mx[4]) / det,
        (mx[5] * mx[6] - mx[3] * mx[8]) / det,
        (mx[0] * mx[8] - mx[2] * mx[6]) / det,
        (mx[2] * mx[3] - mx[0] * mx[5]) / det,
        (mx[3] * mx[7] - mx[4] * mx[6]) / det,
        (mx[1] * mx[6] - mx[0] * mx[7]) / det,
        (mx[0] * mx[4] - mx[1] * mx[3]) / det,
    ];
    Some([
        inv[0] * vin[0] + inv[1] * vin[1] + inv[2] * vin[2],
        inv[3] * vin[0] + inv[4] * vin[1] + inv[5] * vin[2],
        inv[6] * vin[0] + inv[7] * vin[1] + inv[8] * vin[2],
    ])
}

// ----------------------------------------------------------------------
// The regular shapes.

const SQUARE_TILESIZE: i32 = 20;

fn validate_params_square(width: i32, height: i32) -> Option<&'static CStr> {
    if width > i32::MAX / SQUARE_TILESIZE ||  /* xextent */
        height > i32::MAX / SQUARE_TILESIZE || /* yextent */
        width + 1 > i32::MAX / (height + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_square(width: i32, height: i32) -> (i32, i32, i32) {
    let a = SQUARE_TILESIZE;

    let tilesize = a;
    let xextent = width * a;
    let yextent = height * a;
    (tilesize, xextent, yextent)
}

fn new_square(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    /* Side length */
    let a = SQUARE_TILESIZE;

    g.tilesize = a;

    /* generate square faces */
    for y in 0..height {
        for x in 0..width {
            /* face position */
            let px = a * x;
            let py = a * y;

            g.add_face(4);
            g.corner(0, px, py);
            g.corner(1, px + a, py);
            g.corner(2, px + a, py + a);
            g.corner(3, px, py + a);
        }
    }

    g.finish()
}

const HONEY_TILESIZE: i32 = 45;
/* Vector for side of hexagon - ratio is close to sqrt(3) */
const HONEY_A: i32 = 15;
const HONEY_B: i32 = 26;

fn validate_params_honeycomb(width: i32, height: i32) -> Option<&'static CStr> {
    let a = HONEY_A;
    let b = HONEY_B;

    if width - 1 > (i32::MAX - 4*a) / (3 * a) ||  /* xextent */
        height - 1 > (i32::MAX - 3*b) / (2 * b) || /* yextent */
        width + 1 > i32::MAX / 2 / (height + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_honeycomb(width: i32, height: i32) -> (i32, i32, i32) {
    let a = HONEY_A;
    let b = HONEY_B;

    let tilesize = HONEY_TILESIZE;
    let xextent = (3 * a * (width - 1)) + 4 * a;
    let yextent = (2 * b * (height - 1)) + 3 * b;
    (tilesize, xextent, yextent)
}

fn new_honeycomb(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = HONEY_A;
    let b = HONEY_B;

    g.tilesize = HONEY_TILESIZE;

    /* generate hexagonal faces */
    for y in 0..height {
        for x in 0..width {
            /* face centre */
            let cx = 3 * a * x;
            let mut cy = 2 * b * y;
            if x % 2 != 0 {
                cy += b;
            }
            g.add_face(6);

            g.corner(0, cx - a, cy - b);
            g.corner(1, cx + a, cy - b);
            g.corner(2, cx + 2 * a, cy);
            g.corner(3, cx + a, cy + b);
            g.corner(4, cx - a, cy + b);
            g.corner(5, cx - 2 * a, cy);
        }
    }

    g.finish()
}

const TRIANGLE_TILESIZE: i32 = 18;
/* Vector for side of triangle - ratio is close to sqrt(3) */
const TRIANGLE_VEC_X: i32 = 15;
const TRIANGLE_VEC_Y: i32 = 26;

fn validate_params_triangular(width: i32, height: i32) -> Option<&'static CStr> {
    let vec_x = TRIANGLE_VEC_X;
    let vec_y = TRIANGLE_VEC_Y;

    if width > i32::MAX / (2 * vec_x) - 1 ||    /* xextent */
        height > i32::MAX / vec_y ||             /* yextent */
        width + 1 > i32::MAX / 4 / (height + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_triangular(width: i32, height: i32) -> (i32, i32, i32) {
    let vec_x = TRIANGLE_VEC_X;
    let vec_y = TRIANGLE_VEC_Y;

    let tilesize = TRIANGLE_TILESIZE;
    let xextent = (width + 1) * 2 * vec_x;
    let yextent = height * vec_y;
    (tilesize, xextent, yextent)
}

/// Triangular grids come in two versions. Without a description it is
/// the older: a parallelogram of triangles cut square by the window,
/// kept so that old saved games still load. The description "0" asks
/// for the newer, with half triangles filling the edges.
fn new_triangular(width: i32, height: i32, desc: Option<&[u8]>) -> Grid {
    let version = desc.map_or(-1, util::atoi);
    let vec_x = TRIANGLE_VEC_X;
    let vec_y = TRIANGLE_VEC_Y;
    let mut g = Builder::new();
    g.tilesize = TRIANGLE_TILESIZE;

    if version == -1 {
        // Dots first, a row at a time; none is shared by coordinates.
        let w = width + 1;
        for y in 0..=height {
            for x in 0..=width {
                g.add_dot(x * 2 * vec_x + if y % 2 != 0 { vec_x } else { 0 }, y * vec_y);
            }
        }
        let dot = |x: i32, y: i32| (y * w + x) as u32;
        for y in 0..height {
            for x in 0..width {
                let (f1, f2) = if y % 2 != 0 {
                    (
                        [dot(x, y), dot(x + 1, y + 1), dot(x, y + 1)],
                        [dot(x, y), dot(x + 1, y), dot(x + 1, y + 1)],
                    )
                } else {
                    (
                        [dot(x, y), dot(x + 1, y), dot(x, y + 1)],
                        [dot(x + 1, y), dot(x + 1, y + 1), dot(x, y + 1)],
                    )
                };
                for f in [f1, f2] {
                    g.add_face(3);
                    for (i, d) in f.into_iter().enumerate() {
                        g.set_dot(d, i);
                    }
                }
            }
        }
    } else {
        for y in 0..height {
            let (mut y0, mut y1) = (y * vec_y, y * vec_y);
            let (n1, n2);
            if y % 2 != 0 {
                y1 += vec_y;
                (n1, n2) = (2, 1);
            } else {
                y0 += vec_y;
                (n1, n2) = (1, 2);
            }

            for x in 0..=width {
                let x0 = 2 * x * vec_x;
                let x1 = x0 + vec_x;
                let x2 = x1 + vec_x;
                // If the grid has an odd number of rows, the corner
                // triangles of the last would be joined to the rest by
                // one corner only.
                if height % 2 == 1 && y == height - 1 && (x == 0 || x == width) {
                    continue;
                }
                g.add_face(3);
                g.corner(0, x0, y0);
                g.corner(n1, x1, y1);
                g.corner(n2, x2, y0);
            }
            for x in 0..width {
                let x0 = (2 * x + 1) * vec_x;
                let x1 = x0 + vec_x;
                let x2 = x1 + vec_x;
                g.add_face(3);
                g.corner(0, x0, y1);
                g.corner(n2, x1, y0);
                g.corner(n1, x2, y1);
            }
        }
    }

    g.finish()
}

const SNUBSQUARE_TILESIZE: i32 = 18;
/* Vector for side of triangle - ratio is close to sqrt(3) */
const SNUBSQUARE_A: i32 = 15;
const SNUBSQUARE_B: i32 = 26;

fn validate_params_snubsquare(width: i32, height: i32) -> Option<&'static CStr> {
    let a = SNUBSQUARE_A;
    let b = SNUBSQUARE_B;

    if width-1 > (i32::MAX - (a + b)) / (a+b) || /* xextent */
        height > (i32::MAX - (a + b)) / (a+b) ||  /* yextent */
        width > i32::MAX / 3 / height ||          /* max_faces */
        width + 1 > i32::MAX / 2 / (height + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_snubsquare(width: i32, height: i32) -> (i32, i32, i32) {
    let a = SNUBSQUARE_A;
    let b = SNUBSQUARE_B;

    let tilesize = SNUBSQUARE_TILESIZE;
    let xextent = (a + b) * (width - 1) + a + b;
    let yextent = (a + b) * (height - 1) + a + b;
    (tilesize, xextent, yextent)
}

fn new_snubsquare(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = SNUBSQUARE_A;
    let b = SNUBSQUARE_B;

    g.tilesize = SNUBSQUARE_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* face position */
            let px = (a + b) * x;
            let py = (a + b) * y;

            /* generate square faces */
            g.add_face(4);
            if (x + y) % 2 != 0 {
                g.corner(0, px + a, py);
                g.corner(1, px + a + b, py + a);
                g.corner(2, px + b, py + a + b);
                g.corner(3, px, py + b);
            } else {
                g.corner(0, px + b, py);
                g.corner(1, px + a + b, py + b);
                g.corner(2, px + a, py + a + b);
                g.corner(3, px, py + a);
            }

            /* generate up/down triangles */
            if x > 0 {
                g.add_face(3);
                if (x + y) % 2 != 0 {
                    g.corner(0, px + a, py);
                    g.corner(1, px, py + b);
                    g.corner(2, px - a, py);
                } else {
                    g.corner(0, px, py + a);
                    g.corner(1, px + a, py + a + b);
                    g.corner(2, px - a, py + a + b);
                }
            }

            /* generate left/right triangles */
            if y > 0 {
                g.add_face(3);
                if (x + y) % 2 != 0 {
                    g.corner(0, px + a, py);
                    g.corner(1, px + a + b, py - a);
                    g.corner(2, px + a + b, py + a);
                } else {
                    g.corner(0, px, py - a);
                    g.corner(1, px + b, py);
                    g.corner(2, px, py + a);
                }
            }
        }
    }

    g.finish()
}

const CAIRO_TILESIZE: i32 = 40;
/* Vector for side of pentagon - ratio is close to (4+sqrt(7))/3 */
const CAIRO_A: i32 = 14;
const CAIRO_B: i32 = 31;

fn validate_params_cairo(width: i32, height: i32) -> Option<&'static CStr> {
    let b = CAIRO_B; /* a unused in determining grid size. */

    if width - 1 > (i32::MAX - 2*b) / (2*b) ||  /* xextent */
        height - 1 > (i32::MAX - 2*b) / (2*b) || /* yextent */
        width > i32::MAX / 2 / height ||         /* max_faces */
        width + 1 > i32::MAX / 3 / (height + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_cairo(width: i32, height: i32) -> (i32, i32, i32) {
    let b = CAIRO_B; /* a unused in determining grid size. */

    let tilesize = CAIRO_TILESIZE;
    let xextent = 2 * b * (width - 1) + 2 * b;
    let yextent = 2 * b * (height - 1) + 2 * b;
    (tilesize, xextent, yextent)
}

fn new_cairo(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = CAIRO_A;
    let b = CAIRO_B;

    g.tilesize = CAIRO_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* cell position */
            let px = 2 * b * x;
            let py = 2 * b * y;

            /* horizontal pentagons */
            if y > 0 {
                g.add_face(5);
                if (x + y) % 2 != 0 {
                    g.corner(0, px + a, py - b);
                    g.corner(1, px + 2 * b - a, py - b);
                    g.corner(2, px + 2 * b, py);
                    g.corner(3, px + b, py + a);
                    g.corner(4, px, py);
                } else {
                    g.corner(0, px, py);
                    g.corner(1, px + b, py - a);
                    g.corner(2, px + 2 * b, py);
                    g.corner(3, px + 2 * b - a, py + b);
                    g.corner(4, px + a, py + b);
                }
            }
            /* vertical pentagons */
            if x > 0 {
                g.add_face(5);
                if (x + y) % 2 != 0 {
                    g.corner(0, px, py);
                    g.corner(1, px + b, py + a);
                    g.corner(2, px + b, py + 2 * b - a);
                    g.corner(3, px, py + 2 * b);
                    g.corner(4, px - a, py + b);
                } else {
                    g.corner(0, px, py);
                    g.corner(1, px + a, py + b);
                    g.corner(2, px, py + 2 * b);
                    g.corner(3, px - b, py + 2 * b - a);
                    g.corner(4, px - b, py + a);
                }
            }
        }
    }

    g.finish()
}

const GREATHEX_TILESIZE: i32 = 18;
/* Vector for side of triangle - ratio is close to sqrt(3) */
const GREATHEX_A: i32 = 15;
const GREATHEX_B: i32 = 26;

fn validate_params_greathexagonal(width: i32, height: i32) -> Option<&'static CStr> {
    let a = GREATHEX_A;
    let b = GREATHEX_B;

    if width-1 > (i32::MAX - 4*a) / (3*a + b) ||          /* xextent */
        height-1 > (i32::MAX - (3*b + a)) / (2*a + 2*b) || /* yextent */
        width + 1 > i32::MAX / 6 / (height + 1)
    /* max_faces */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_greathexagonal(width: i32, height: i32) -> (i32, i32, i32) {
    let a = GREATHEX_A;
    let b = GREATHEX_B;

    let tilesize = GREATHEX_TILESIZE;
    let xextent = (3 * a + b) * (width - 1) + 4 * a;
    let yextent = (2 * a + 2 * b) * (height - 1) + 3 * b + a;
    (tilesize, xextent, yextent)
}

fn new_greathexagonal(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = GREATHEX_A;
    let b = GREATHEX_B;

    g.tilesize = GREATHEX_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* centre of hexagon */
            let px = (3 * a + b) * x;
            let mut py = (2 * a + 2 * b) * y;
            if x % 2 != 0 {
                py += a + b;
            }

            /* hexagon */
            g.add_face(6);
            g.corner(0, px - a, py - b);
            g.corner(1, px + a, py - b);
            g.corner(2, px + 2 * a, py);
            g.corner(3, px + a, py + b);
            g.corner(4, px - a, py + b);
            g.corner(5, px - 2 * a, py);

            /* square below hexagon */
            if y < height - 1 {
                g.add_face(4);
                g.corner(0, px - a, py + b);
                g.corner(1, px + a, py + b);
                g.corner(2, px + a, py + 2 * a + b);
                g.corner(3, px - a, py + 2 * a + b);
            }

            /* square below right */
            if (x < width - 1) && (((x % 2) == 0) || (y < height - 1)) {
                g.add_face(4);
                g.corner(0, px + 2 * a, py);
                g.corner(1, px + 2 * a + b, py + a);
                g.corner(2, px + a + b, py + a + b);
                g.corner(3, px + a, py + b);
            }

            /* square below left */
            if (x > 0) && (((x % 2) == 0) || (y < height - 1)) {
                g.add_face(4);
                g.corner(0, px - 2 * a, py);
                g.corner(1, px - a, py + b);
                g.corner(2, px - a - b, py + a + b);
                g.corner(3, px - 2 * a - b, py + a);
            }

            /* Triangle below right */
            if (x < width - 1) && (y < height - 1) {
                g.add_face(3);
                g.corner(0, px + a, py + b);
                g.corner(1, px + a + b, py + a + b);
                g.corner(2, px + a, py + 2 * a + b);
            }

            /* Triangle below left */
            if (x > 0) && (y < height - 1) {
                g.add_face(3);
                g.corner(0, px - a, py + b);
                g.corner(1, px - a, py + 2 * a + b);
                g.corner(2, px - a - b, py + a + b);
            }
        }
    }

    g.finish()
}

const KAGOME_TILESIZE: i32 = 18;
/* Vector for side of triangle - ratio is close to sqrt(3) */
const KAGOME_A: i32 = 15;
const KAGOME_B: i32 = 26;

fn validate_params_kagome(width: i32, height: i32) -> Option<&'static CStr> {
    let a = KAGOME_A;
    let b = KAGOME_B;

    if width-1 > (i32::MAX - 6*a) / (4*a) ||    /* xextent */
        height-1 > (i32::MAX - 2*b) / (2*b) ||   /* yextent */
        width + 1 > i32::MAX / 6 / (height + 1)
    /* max_faces */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_kagome(width: i32, height: i32) -> (i32, i32, i32) {
    let a = KAGOME_A;
    let b = KAGOME_B;

    let tilesize = KAGOME_TILESIZE;
    let xextent = (4 * a) * (width - 1) + 6 * a;
    let yextent = (2 * b) * (height - 1) + 2 * b;
    (tilesize, xextent, yextent)
}

fn new_kagome(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = KAGOME_A;
    let b = KAGOME_B;

    g.tilesize = KAGOME_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* centre of hexagon */
            let mut px = (4 * a) * x;
            let py = (2 * b) * y;
            if y % 2 != 0 {
                px += 2 * a;
            }

            /* hexagon */
            g.add_face(6);
            g.corner(0, px + a, py - b);
            g.corner(1, px + 2 * a, py);
            g.corner(2, px + a, py + b);
            g.corner(3, px - a, py + b);
            g.corner(4, px - 2 * a, py);
            g.corner(5, px - a, py - b);

            /* Triangle above right */
            if (x < width - 1) || ((y % 2 == 0) && y != 0) {
                g.add_face(3);
                g.corner(0, px + 3 * a, py - b);
                g.corner(1, px + 2 * a, py);
                g.corner(2, px + a, py - b);
            }

            /* Triangle below right */
            if (x < width - 1) || ((y % 2 == 0) && (y < height - 1)) {
                g.add_face(3);
                g.corner(0, px + 3 * a, py + b);
                g.corner(1, px + a, py + b);
                g.corner(2, px + 2 * a, py);
            }

            /* Left triangles */
            if x == 0 && (y % 2 != 0) {
                /* Triangle above left */
                g.add_face(3);
                g.corner(0, px - a, py - b);
                g.corner(1, px - 2 * a, py);
                g.corner(2, px - 3 * a, py - b);

                /* Triangle below left */
                if y < height - 1 {
                    g.add_face(3);
                    g.corner(0, px - a, py + b);
                    g.corner(1, px - 3 * a, py + b);
                    g.corner(2, px - 2 * a, py);
                }
            }
        }
    }

    g.finish()
}

const OCTAGONAL_TILESIZE: i32 = 40;
/* b/a approx sqrt(2) */
const OCTAGONAL_A: i32 = 29;
const OCTAGONAL_B: i32 = 41;

fn validate_params_octagonal(width: i32, height: i32) -> Option<&'static CStr> {
    let a = OCTAGONAL_A;
    let b = OCTAGONAL_B;

    if width > i32::MAX / (2*a + b) ||          /* xextent */
        height > i32::MAX / (2*a + b) ||         /* yextent */
        height + 1 > i32::MAX / 4 / (width + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_octagonal(width: i32, height: i32) -> (i32, i32, i32) {
    let a = OCTAGONAL_A;
    let b = OCTAGONAL_B;

    let tilesize = OCTAGONAL_TILESIZE;
    let xextent = (2 * a + b) * width;
    let yextent = (2 * a + b) * height;
    (tilesize, xextent, yextent)
}

fn new_octagonal(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = OCTAGONAL_A;
    let b = OCTAGONAL_B;

    g.tilesize = OCTAGONAL_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* cell position */
            let px = (2 * a + b) * x;
            let py = (2 * a + b) * y;
            /* octagon */
            g.add_face(8);
            g.corner(0, px + a, py);
            g.corner(1, px + a + b, py);
            g.corner(2, px + 2 * a + b, py + a);
            g.corner(3, px + 2 * a + b, py + a + b);
            g.corner(4, px + a + b, py + 2 * a + b);
            g.corner(5, px + a, py + 2 * a + b);
            g.corner(6, px, py + a + b);
            g.corner(7, px, py + a);

            /* diamond */
            if (x > 0) && (y > 0) {
                g.add_face(4);
                g.corner(0, px, py - a);
                g.corner(1, px + a, py);
                g.corner(2, px, py + a);
                g.corner(3, px - a, py);
            }
        }
    }

    g.finish()
}

const KITE_TILESIZE: i32 = 40;
/* b/a approx sqrt(3) */
const KITE_A: i32 = 15;
const KITE_B: i32 = 26;

fn validate_params_kites(width: i32, height: i32) -> Option<&'static CStr> {
    let a = KITE_A;
    let b = KITE_B;

    if width > (i32::MAX - 2*b) / (4*b) ||      /* xextent */
        height - 1 > (i32::MAX - 8*a) / (6*a) || /* yextent */
        width + 1 > i32::MAX / 6 / (height + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_kites(width: i32, height: i32) -> (i32, i32, i32) {
    let a = KITE_A;
    let b = KITE_B;

    let tilesize = KITE_TILESIZE;
    let xextent = 4 * b * width + 2 * b;
    let yextent = 6 * a * (height - 1) + 8 * a;
    (tilesize, xextent, yextent)
}

fn new_kites(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = KITE_A;
    let b = KITE_B;

    g.tilesize = KITE_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* position of order-6 dot */
            let mut px = 4 * b * x;
            let py = 6 * a * y;
            if y % 2 != 0 {
                px += 2 * b;
            }

            /* kite pointing up-left */
            g.add_face(4);
            g.corner(0, px, py);
            g.corner(1, px + 2 * b, py);
            g.corner(2, px + 2 * b, py + 2 * a);
            g.corner(3, px + b, py + 3 * a);

            /* kite pointing up */
            g.add_face(4);
            g.corner(0, px, py);
            g.corner(1, px + b, py + 3 * a);
            g.corner(2, px, py + 4 * a);
            g.corner(3, px - b, py + 3 * a);

            /* kite pointing up-right */
            g.add_face(4);
            g.corner(0, px, py);
            g.corner(1, px - b, py + 3 * a);
            g.corner(2, px - 2 * b, py + 2 * a);
            g.corner(3, px - 2 * b, py);

            /* kite pointing down-right */
            g.add_face(4);
            g.corner(0, px, py);
            g.corner(1, px - 2 * b, py);
            g.corner(2, px - 2 * b, py - 2 * a);
            g.corner(3, px - b, py - 3 * a);

            /* kite pointing down */
            g.add_face(4);
            g.corner(0, px, py);
            g.corner(1, px - b, py - 3 * a);
            g.corner(2, px, py - 4 * a);
            g.corner(3, px + b, py - 3 * a);

            /* kite pointing down-left */
            g.add_face(4);
            g.corner(0, px, py);
            g.corner(1, px + b, py - 3 * a);
            g.corner(2, px + 2 * b, py - 2 * a);
            g.corner(3, px + 2 * b, py);
        }
    }

    g.finish()
}

const FLORET_TILESIZE: i32 = 150;
/* -py/px is close to tan(30 - atan(sqrt(3)/9))
 * using py=26 makes everything lean to the left, rather than right
 */
const FLORET_PX: i32 = 75;
const FLORET_PY: i32 = -26;

fn validate_params_floret(width: i32, height: i32) -> Option<&'static CStr> {
    let px = FLORET_PX;
    let py = FLORET_PY; /* |( 75, -26)| = 79.43 */
    let qx = 4 * px / 5;
    let qy = -py * 2; /* |( 60,  52)| = 79.40 */
    let ry = qy - py;
    /* rx unused in determining grid size. */

    if width - 1 > (i32::MAX - (4*px + 2*qx)) / ((6*px+3*qx)/2) ||/* xextent */
        height - 1 > (i32::MAX - (4*ry - 2*qy)) / (5*qy-4*py) ||   /* yextent */
        width + 1 > i32::MAX / 9 / (height + 1)
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_floret(width: i32, height: i32) -> (i32, i32, i32) {
    let px = FLORET_PX;
    let py = FLORET_PY; /* |( 75, -26)| = 79.43 */
    let qx = 4 * px / 5;
    let qy = -py * 2; /* |( 60,  52)| = 79.40 */
    let ry = qy - py;
    /* rx unused in determining grid size. */

    let tilesize = FLORET_TILESIZE;
    let xextent = (6 * px + 3 * qx) / 2 * (width - 1) + 4 * px + 2 * qx;
    let mut yextent = (5 * qy - 4 * py) * (height - 1) + 4 * ry + 2 * qy;
    if height == 1 {
        yextent += (5 * qy - 4 * py) / 2;
    }
    (tilesize, xextent, yextent)
}

fn new_floret(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    /* Vectors for sides; weird numbers needed to keep puzzle aligned with window
     * -py/px is close to tan(30 - atan(sqrt(3)/9))
     * using py=26 makes everything lean to the left, rather than right
     */
    let px = FLORET_PX;
    let py = FLORET_PY; /* |( 75, -26)| = 79.43 */
    let qx = 4 * px / 5;
    let qy = -py * 2; /* |( 60,  52)| = 79.40 */
    let rx = qx - px;
    let ry = qy - py; /* |(-15,  78)| = 79.38 */

    g.tilesize = FLORET_TILESIZE;

    /* generate pentagonal faces */
    for y in 0..height {
        for x in 0..width {
            /* face centre */
            let cx = (6 * px + 3 * qx) / 2 * x;
            let mut cy = (4 * py - 5 * qy) * y;
            if x % 2 != 0 {
                cy -= (4 * py - 5 * qy) / 2;
            } else if y != 0 && y == height - 1 && width > 1 {
                continue; /* make better looking grids?  try 3x3 for instance */
            }

            g.add_face(5);
            g.corner(0, cx, cy);
            g.corner(1, cx + 2 * rx, cy + 2 * ry);
            g.corner(2, cx + 2 * rx + qx, cy + 2 * ry + qy);
            g.corner(3, cx + 2 * qx + rx, cy + 2 * qy + ry);
            g.corner(4, cx + 2 * qx, cy + 2 * qy);

            g.add_face(5);
            g.corner(0, cx, cy);
            g.corner(1, cx + 2 * qx, cy + 2 * qy);
            g.corner(2, cx + 2 * qx + px, cy + 2 * qy + py);
            g.corner(3, cx + 2 * px + qx, cy + 2 * py + qy);
            g.corner(4, cx + 2 * px, cy + 2 * py);

            g.add_face(5);
            g.corner(0, cx, cy);
            g.corner(1, cx + 2 * px, cy + 2 * py);
            g.corner(2, cx + 2 * px - rx, cy + 2 * py - ry);
            g.corner(3, cx - 2 * rx + px, cy - 2 * ry + py);
            g.corner(4, cx - 2 * rx, cy - 2 * ry);

            g.add_face(5);
            g.corner(0, cx, cy);
            g.corner(1, cx - 2 * rx, cy - 2 * ry);
            g.corner(2, cx - 2 * rx - qx, cy - 2 * ry - qy);
            g.corner(3, cx - 2 * qx - rx, cy - 2 * qy - ry);
            g.corner(4, cx - 2 * qx, cy - 2 * qy);

            g.add_face(5);
            g.corner(0, cx, cy);
            g.corner(1, cx - 2 * qx, cy - 2 * qy);
            g.corner(2, cx - 2 * qx - px, cy - 2 * qy - py);
            g.corner(3, cx - 2 * px - qx, cy - 2 * py - qy);
            g.corner(4, cx - 2 * px, cy - 2 * py);

            g.add_face(5);
            g.corner(0, cx, cy);
            g.corner(1, cx - 2 * px, cy - 2 * py);
            g.corner(2, cx - 2 * px + rx, cy - 2 * py + ry);
            g.corner(3, cx + 2 * rx - px, cy + 2 * ry - py);
            g.corner(4, cx + 2 * rx, cy + 2 * ry);
        }
    }

    g.finish()
}

/* DODEC_* are used for dodecagonal and great-dodecagonal grids. */
const DODEC_TILESIZE: i32 = 26;
/* Vector for side of triangle - ratio is close to sqrt(3) */
const DODEC_A: i32 = 15;
const DODEC_B: i32 = 26;

fn validate_params_dodecagonal(width: i32, height: i32) -> Option<&'static CStr> {
    let a = DODEC_A;
    let b = DODEC_B;

    if width - 1 > (i32::MAX - 3*(2*a + b)) / (4*a + 2*b) ||  /* xextent */
        height - 1 > (i32::MAX - 2*(2*a + b)) / (3*a + 2*b) || /* yextent */
        width > i32::MAX / 14 / height
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_dodecagonal(width: i32, height: i32) -> (i32, i32, i32) {
    let a = DODEC_A;
    let b = DODEC_B;

    let tilesize = DODEC_TILESIZE;
    let xextent = (4 * a + 2 * b) * (width - 1) + 3 * (2 * a + b);
    let yextent = (3 * a + 2 * b) * (height - 1) + 2 * (2 * a + b);
    (tilesize, xextent, yextent)
}

fn new_dodecagonal(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    let a = DODEC_A;
    let b = DODEC_B;

    g.tilesize = DODEC_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* centre of dodecagon */
            let mut px = (4 * a + 2 * b) * x;
            let py = (3 * a + 2 * b) * y;
            if y % 2 != 0 {
                px += 2 * a + b;
            }

            /* dodecagon */
            g.add_face(12);
            g.corner(0, px + (a), py - (2 * a + b));
            g.corner(1, px + (a + b), py - (a + b));
            g.corner(2, px + (2 * a + b), py - (a));
            g.corner(3, px + (2 * a + b), py + (a));
            g.corner(4, px + (a + b), py + (a + b));
            g.corner(5, px + (a), py + (2 * a + b));
            g.corner(6, px - (a), py + (2 * a + b));
            g.corner(7, px - (a + b), py + (a + b));
            g.corner(8, px - (2 * a + b), py + (a));
            g.corner(9, px - (2 * a + b), py - (a));
            g.corner(10, px - (a + b), py - (a + b));
            g.corner(11, px - (a), py - (2 * a + b));

            /* triangle below dodecagon */
            if y < height - 1 && (x < width - 1 || (y % 2 == 0)) && (x > 0 || (y % 2 != 0)) {
                g.add_face(3);
                g.corner(0, px + a, py + (2 * a + b));
                g.corner(1, px, py + (2 * a + 2 * b));
                g.corner(2, px - a, py + (2 * a + b));
            }

            /* triangle above dodecagon */
            if y != 0 && (x < width - 1 || (y % 2 == 0)) && (x > 0 || (y % 2 != 0)) {
                g.add_face(3);
                g.corner(0, px - a, py - (2 * a + b));
                g.corner(1, px, py - (2 * a + 2 * b));
                g.corner(2, px + a, py - (2 * a + b));
            }
        }
    }

    g.finish()
}

fn validate_params_greatdodecagonal(width: i32, height: i32) -> Option<&'static CStr> {
    let a = DODEC_A;
    let b = DODEC_B;

    if width - 1 > (i32::MAX - (2*(2*a + b) + 3*a + b)) / (6*a + 2*b) ||
        height - 1 > (i32::MAX - 2*(2*a + b)) / (3*a + 3*b) || /* yextent */
        width > i32::MAX / 200 / height
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_greatdodecagonal(width: i32, height: i32) -> (i32, i32, i32) {
    let a = DODEC_A;
    let b = DODEC_B;

    let tilesize = DODEC_TILESIZE;
    let xextent = (6 * a + 2 * b) * (width - 1) + 2 * (2 * a + b) + 3 * a + b;
    let yextent = (3 * a + 3 * b) * (height - 1) + 2 * (2 * a + b);
    (tilesize, xextent, yextent)
}

fn new_greatdodecagonal(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    /* Vector for side of triangle - ratio is close to sqrt(3) */
    let a = DODEC_A;
    let b = DODEC_B;

    g.tilesize = DODEC_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* centre of dodecagon */
            let mut px = (6 * a + 2 * b) * x;
            let py = (3 * a + 3 * b) * y;
            if y % 2 != 0 {
                px += 3 * a + b;
            }

            /* dodecagon */
            g.add_face(12);
            g.corner(0, px + (a), py - (2 * a + b));
            g.corner(1, px + (a + b), py - (a + b));
            g.corner(2, px + (2 * a + b), py - (a));
            g.corner(3, px + (2 * a + b), py + (a));
            g.corner(4, px + (a + b), py + (a + b));
            g.corner(5, px + (a), py + (2 * a + b));
            g.corner(6, px - (a), py + (2 * a + b));
            g.corner(7, px - (a + b), py + (a + b));
            g.corner(8, px - (2 * a + b), py + (a));
            g.corner(9, px - (2 * a + b), py - (a));
            g.corner(10, px - (a + b), py - (a + b));
            g.corner(11, px - (a), py - (2 * a + b));

            /* hexagon below dodecagon */
            if y < height - 1 && (x < width - 1 || (y % 2 == 0)) && (x > 0 || (y % 2 != 0)) {
                g.add_face(6);
                g.corner(0, px + a, py + (2 * a + b));
                g.corner(1, px + 2 * a, py + (2 * a + 2 * b));
                g.corner(2, px + a, py + (2 * a + 3 * b));
                g.corner(3, px - a, py + (2 * a + 3 * b));
                g.corner(4, px - 2 * a, py + (2 * a + 2 * b));
                g.corner(5, px - a, py + (2 * a + b));
            }

            /* hexagon above dodecagon */
            if y != 0 && (x < width - 1 || (y % 2 == 0)) && (x > 0 || (y % 2 != 0)) {
                g.add_face(6);
                g.corner(0, px - a, py - (2 * a + b));
                g.corner(1, px - 2 * a, py - (2 * a + 2 * b));
                g.corner(2, px - a, py - (2 * a + 3 * b));
                g.corner(3, px + a, py - (2 * a + 3 * b));
                g.corner(4, px + 2 * a, py - (2 * a + 2 * b));
                g.corner(5, px + a, py - (2 * a + b));
            }

            /* square on right of dodecagon */
            if x < width - 1 {
                g.add_face(4);
                g.corner(0, px + 2 * a + b, py - a);
                g.corner(1, px + 4 * a + b, py - a);
                g.corner(2, px + 4 * a + b, py + a);
                g.corner(3, px + 2 * a + b, py + a);
            }

            /* square on top right of dodecagon */
            if y != 0 && (x < width - 1 || (y % 2 == 0)) {
                g.add_face(4);
                g.corner(0, px + (a), py - (2 * a + b));
                g.corner(1, px + (2 * a), py - (2 * a + 2 * b));
                g.corner(2, px + (2 * a + b), py - (a + 2 * b));
                g.corner(3, px + (a + b), py - (a + b));
            }

            /* square on top left of dodecagon */
            if y != 0 && (x != 0 || (y % 2 != 0)) {
                g.add_face(4);
                g.corner(0, px - (a + b), py - (a + b));
                g.corner(1, px - (2 * a + b), py - (a + 2 * b));
                g.corner(2, px - (2 * a), py - (2 * a + 2 * b));
                g.corner(3, px - (a), py - (2 * a + b));
            }
        }
    }

    g.finish()
}

fn validate_params_greatgreatdodecagonal(width: i32, height: i32) -> Option<&'static CStr> {
    let a = DODEC_A;
    let b = DODEC_B;

    if width-1 > (i32::MAX - (2*(2*a + b) + 2*a + 2*b)) / (4*a + 4*b) ||
        height-1 > (i32::MAX - 2*(2*a + b)) / (6*a + 2*b) || /* yextent */
        width > i32::MAX / 300 / height
    /* max_dots */
    {
        return Some(c"Grid size must not be unreasonably large");
    }
    None
}

fn size_greatgreatdodecagonal(width: i32, height: i32) -> (i32, i32, i32) {
    let a = DODEC_A;
    let b = DODEC_B;

    let tilesize = DODEC_TILESIZE;
    let xextent = (4 * a + 4 * b) * (width - 1) + 2 * (2 * a + b) + 2 * a + 2 * b;
    let yextent = (6 * a + 2 * b) * (height - 1) + 2 * (2 * a + b);
    (tilesize, xextent, yextent)
}

fn new_greatgreatdodecagonal(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    /* Vector for side of triangle - ratio is close to sqrt(3) */
    let a = DODEC_A;
    let b = DODEC_B;

    g.tilesize = DODEC_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* centre of dodecagon */
            let mut px = (4 * a + 4 * b) * x;
            let py = (6 * a + 2 * b) * y;
            if y % 2 != 0 {
                px += 2 * a + 2 * b;
            }

            /* dodecagon */
            g.add_face(12);
            g.corner(0, px + (a), py - (2 * a + b));
            g.corner(1, px + (a + b), py - (a + b));
            g.corner(2, px + (2 * a + b), py - (a));
            g.corner(3, px + (2 * a + b), py + (a));
            g.corner(4, px + (a + b), py + (a + b));
            g.corner(5, px + (a), py + (2 * a + b));
            g.corner(6, px - (a), py + (2 * a + b));
            g.corner(7, px - (a + b), py + (a + b));
            g.corner(8, px - (2 * a + b), py + (a));
            g.corner(9, px - (2 * a + b), py - (a));
            g.corner(10, px - (a + b), py - (a + b));
            g.corner(11, px - (a), py - (2 * a + b));

            /* hexagon on top right of dodecagon */
            if y != 0 && (x < width - 1 || (y % 2 == 0)) {
                g.add_face(6);
                g.corner(0, px + (a + 2 * b), py - (4 * a + b));
                g.corner(1, px + (a + 2 * b), py - (2 * a + b));
                g.corner(2, px + (a + b), py - (a + b));
                g.corner(3, px + (a), py - (2 * a + b));
                g.corner(4, px + (a), py - (4 * a + b));
                g.corner(5, px + (a + b), py - (5 * a + b));
            }

            /* hexagon on right of dodecagon*/
            if x < width - 1 {
                g.add_face(6);
                g.corner(0, px + (2 * a + 3 * b), py - a);
                g.corner(1, px + (2 * a + 3 * b), py + a);
                g.corner(2, px + (2 * a + 2 * b), py + 2 * a);
                g.corner(3, px + (2 * a + b), py + a);
                g.corner(4, px + (2 * a + b), py - a);
                g.corner(5, px + (2 * a + 2 * b), py - 2 * a);
            }

            /* hexagon on bottom right of dodecagon */
            if (y < height - 1) && (x < width - 1 || (y % 2 == 0)) {
                g.add_face(6);
                g.corner(0, px + (a + 2 * b), py + (2 * a + b));
                g.corner(1, px + (a + 2 * b), py + (4 * a + b));
                g.corner(2, px + (a + b), py + (5 * a + b));
                g.corner(3, px + (a), py + (4 * a + b));
                g.corner(4, px + (a), py + (2 * a + b));
                g.corner(5, px + (a + b), py + (a + b));
            }

            /* square on top right of dodecagon */
            if y != 0 && (x < width - 1) {
                g.add_face(4);
                g.corner(0, px + (a + 2 * b), py - (2 * a + b));
                g.corner(1, px + (2 * a + 2 * b), py - (2 * a));
                g.corner(2, px + (2 * a + b), py - (a));
                g.corner(3, px + (a + b), py - (a + b));
            }

            /* square on bottom right of dodecagon */
            if (y < height - 1) && (x < width - 1) {
                g.add_face(4);
                g.corner(0, px + (2 * a + 2 * b), py + (2 * a));
                g.corner(1, px + (a + 2 * b), py + (2 * a + b));
                g.corner(2, px + (a + b), py + (a + b));
                g.corner(3, px + (2 * a + b), py + (a));
            }

            /* square below dodecagon */
            if (y < height - 1) && (x < width - 1 || (y % 2 == 0)) && (x > 0 || (y % 2 != 0)) {
                g.add_face(4);
                g.corner(0, px + a, py + (2 * a + b));
                g.corner(1, px + a, py + (4 * a + b));
                g.corner(2, px - a, py + (4 * a + b));
                g.corner(3, px - a, py + (2 * a + b));
            }

            /* square on bottom left of dodecagon */
            if x != 0 && (y < height - 1) {
                g.add_face(4);
                g.corner(0, px - (2 * a + b), py + (a));
                g.corner(1, px - (a + b), py + (a + b));
                g.corner(2, px - (a + 2 * b), py + (2 * a + b));
                g.corner(3, px - (2 * a + 2 * b), py + (2 * a));
            }

            /* square on top left of dodecagon */
            if x != 0 && y != 0 {
                g.add_face(4);
                g.corner(0, px - (a + b), py - (a + b));
                g.corner(1, px - (2 * a + b), py - (a));
                g.corner(2, px - (2 * a + 2 * b), py - (2 * a));
                g.corner(3, px - (a + 2 * b), py - (2 * a + b));
            }

            /* square above dodecagon */
            if y != 0 && (x < width - 1 || (y % 2 == 0)) && (x > 0 || (y % 2 != 0)) {
                g.add_face(4);
                g.corner(0, px + a, py - (4 * a + b));
                g.corner(1, px + a, py - (2 * a + b));
                g.corner(2, px - a, py - (2 * a + b));
                g.corner(3, px - a, py - (4 * a + b));
            }

            /* upper triangle (v) */
            if y != 0 && (x < width - 1) {
                g.add_face(3);
                g.corner(0, px + (3 * a + 2 * b), py - (2 * a + b));
                g.corner(1, px + (2 * a + 2 * b), py - (2 * a));
                g.corner(2, px + (a + 2 * b), py - (2 * a + b));
            }

            /* lower triangle (^) */
            if (y < height - 1) && (x < width - 1) {
                g.add_face(3);
                g.corner(0, px + (3 * a + 2 * b), py + (2 * a + b));
                g.corner(1, px + (a + 2 * b), py + (2 * a + b));
                g.corner(2, px + (2 * a + 2 * b), py + (2 * a));
            }
        }
    }

    g.finish()
}

fn validate_params_compassdodecagonal(width: i32, height: i32) -> Option<&'static CStr> {
    let a = DODEC_A;
    let b = DODEC_B;

    if width > i32::MAX / (4*a + 2*b) ||  /* xextent */
        height > i32::MAX / (4*a + 2*b) || /* yextent */
        width > i32::MAX / 18 / height
    /* max_dots */
    {
        return Some(c"Grid must not be unreasonably large");
    }
    None
}

fn size_compassdodecagonal(width: i32, height: i32) -> (i32, i32, i32) {
    let a = DODEC_A;
    let b = DODEC_B;

    let tilesize = DODEC_TILESIZE;
    let xextent = (4 * a + 2 * b) * width;
    let yextent = (4 * a + 2 * b) * height;
    (tilesize, xextent, yextent)
}

fn new_compassdodecagonal(width: i32, height: i32) -> Grid {
    let mut g = Builder::new();
    /* Vector for side of triangle - ratio is close to sqrt(3) */
    let a = DODEC_A;
    let b = DODEC_B;

    g.tilesize = DODEC_TILESIZE;

    for y in 0..height {
        for x in 0..width {
            /* centre of dodecagon */
            let px = (4 * a + 2 * b) * x;
            let py = (4 * a + 2 * b) * y;

            /* dodecagon */
            g.add_face(12);
            g.corner(0, px + (a), py - (2 * a + b));
            g.corner(1, px + (a + b), py - (a + b));
            g.corner(2, px + (2 * a + b), py - (a));
            g.corner(3, px + (2 * a + b), py + (a));
            g.corner(4, px + (a + b), py + (a + b));
            g.corner(5, px + (a), py + (2 * a + b));
            g.corner(6, px - (a), py + (2 * a + b));
            g.corner(7, px - (a + b), py + (a + b));
            g.corner(8, px - (2 * a + b), py + (a));
            g.corner(9, px - (2 * a + b), py - (a));
            g.corner(10, px - (a + b), py - (a + b));
            g.corner(11, px - (a), py - (2 * a + b));

            if x < width - 1 && y < height - 1 {
                /* north triangle */
                g.add_face(3);
                g.corner(0, px + (2 * a + b), py + (a));
                g.corner(1, px + (3 * a + b), py + (a + b));
                g.corner(2, px + (a + b), py + (a + b));

                /* east triangle */
                g.add_face(3);
                g.corner(0, px + (3 * a + 2 * b), py + (2 * a + b));
                g.corner(1, px + (3 * a + b), py + (3 * a + b));
                g.corner(2, px + (3 * a + b), py + (a + b));

                /* south triangle */
                g.add_face(3);
                g.corner(0, px + (3 * a + b), py + (3 * a + b));
                g.corner(1, px + (2 * a + b), py + (3 * a + 2 * b));
                g.corner(2, px + (a + b), py + (3 * a + b));

                /* west triangle */
                g.add_face(3);
                g.corner(0, px + (a + b), py + (a + b));
                g.corner(1, px + (a + b), py + (3 * a + b));
                g.corner(2, px + (a), py + (2 * a + b));

                /* square in center */
                g.add_face(4);
                g.corner(0, px + (3 * a + b), py + (a + b));
                g.corner(1, px + (3 * a + b), py + (3 * a + b));
                g.corner(2, px + (a + b), py + (3 * a + b));
                g.corner(3, px + (a + b), py + (a + b));
            }
        }
    }

    g.finish()
}

/*
 * Penrose tilings. For historical reasons, we support two totally
 * different generation algorithms: the legacy one is only supported
 * by grid_new_penrose, for backwards compatibility with game
 * descriptions generated before we switched. New grid generation uses
 * only the new system.
 */

// ----------------------------------------------------------------------
// The aperiodic tilings: Penrose (in two generations of code), hats and
// spectres. The tiling code is the C's; here are the descriptions and
// the building of a grid from the tiles.

mod c {
    use super::*;

    pub const PENROSE_P2: c_int = 0;
    pub const PENROSE_P3: c_int = 1;

    #[repr(C)]
    pub struct PenrosePatchParams {
        pub start_vertex: c_uint,
        pub orientation: c_int,
        pub ncoords: usize,
        pub coords: *mut c_char,
    }

    /// A point of the old Penrose code, opaque here.
    #[repr(C)]
    pub struct Vector {
        _private: [u8; 0],
    }

    #[repr(C)]
    pub struct PenroseLegacyState {
        pub start_size: c_int,
        pub max_depth: c_int,
        pub new_tile: extern "C" fn(*mut PenroseLegacyState, *mut Vector, c_int, c_int) -> c_int,
        pub ctx: *mut c_void,
    }

    #[repr(C)]
    pub struct HatPatchParams {
        pub ncoords: usize,
        pub coords: *mut u8,
        pub final_metatile: c_char,
    }

    #[repr(C)]
    pub struct SpectrePatchParams {
        pub orientation: c_int,
        pub ncoords: usize,
        pub coords: *mut u8,
        pub final_hex: c_char,
    }

    extern "C" {
        pub fn n_times_root_k(n: c_int, k: c_int) -> c_int;

        pub fn penrose_valid_letter(c: c_char, which: c_int) -> bool;
        pub fn penrose_tiling_randomise(
            params: *mut PenrosePatchParams,
            which: c_int,
            w: c_int,
            h: c_int,
            rs: *mut RandomState,
        );
        pub fn penrose_tiling_params_invalid(
            params: *const PenrosePatchParams,
            which: c_int,
        ) -> *const c_char;
        pub fn penrose_tiling_generate(
            params: *const PenrosePatchParams,
            w: c_int,
            h: c_int,
            cb: extern "C" fn(*mut c_void, *const c_int),
            cbctx: *mut c_void,
        );

        pub fn penrose_legacy_vx(vs: *mut Vector, i: c_int) -> f64;
        pub fn penrose_legacy_vy(vs: *mut Vector, i: c_int) -> f64;
        pub fn penrose_legacy(state: *mut PenroseLegacyState, which: c_int, angle: c_int) -> c_int;
        pub fn penrose_legacy_calculate_size(
            which: c_int,
            tilesize: c_int,
            w: c_int,
            h: c_int,
            required_radius: *mut f64,
            start_size: *mut c_int,
            depth: *mut c_int,
        );

        pub fn hat_tiling_randomise(params: *mut HatPatchParams, w: c_int, h: c_int, rs: *mut RandomState);
        pub fn hat_tiling_params_invalid(params: *const HatPatchParams) -> *const c_char;
        pub fn hat_tiling_generate(
            params: *const HatPatchParams,
            w: c_int,
            h: c_int,
            cb: extern "C" fn(*mut c_void, usize, *mut c_int),
            cbctx: *mut c_void,
        );

        pub fn spectre_tiling_randomise(
            params: *mut SpectrePatchParams,
            w: c_int,
            h: c_int,
            rs: *mut RandomState,
        );
        pub fn spectre_tiling_params_invalid(params: *const SpectrePatchParams) -> *const c_char;
        pub fn spectre_tiling_generate(
            params: *const SpectrePatchParams,
            w: c_int,
            h: c_int,
            cb: extern "C" fn(*mut c_void, *const c_int),
            cbctx: *mut c_void,
        );
    }
}

/// A message the C handed back: a string constant, or null for none.
unsafe fn message(p: *const c_char) -> Option<&'static CStr> {
    if p.is_null() {
        None
    } else {
        Some(CStr::from_ptr(p))
    }
}

const PENROSE_TILESIZE: i32 = 100;

fn validate_params_penrose(width: i32, height: i32) -> Option<&'static CStr> {
    let l = PENROSE_TILESIZE;
    if width > i32::MAX / l ||                  /* xextent */
        height > i32::MAX / l ||                 /* yextent */
        width > i32::MAX / (3 * 3 * 4 * height)
    /* max_dots */
    {
        return Some(c"Grid must not be unreasonably large");
    }
    None
}

fn size_penrose(width: i32, height: i32) -> (i32, i32, i32) {
    let l = PENROSE_TILESIZE;
    (l, l * width, l * height)
}

fn penrose_which(kind: i32) -> c_int {
    if kind == GRID_PENROSE_P2 {
        c::PENROSE_P2
    } else {
        c::PENROSE_P3
    }
}

// The old Penrose grids, from before the tiling was described by
// combinatorial coordinates: a window on one huge fixed patch, given
// as "G" and the window's offset and rotation. Descriptions like that
// are no longer made, but still load.

struct PenroseLegacyCtx {
    xmin: i32,
    xmax: i32,
    ymin: i32,
    ymax: i32,
    g: Builder,
}

fn round_int_nearest_away(r: f64) -> f64 {
    unsafe {
        if r > 0.0 {
            sys::floor(r + 0.5)
        } else {
            sys::ceil(r - 0.5)
        }
    }
}

extern "C" fn penrose_legacy_set_faces(
    state: *mut c::PenroseLegacyState,
    vs: *mut c::Vector,
    n: c_int,
    depth: c_int,
) -> c_int {
    unsafe {
        let ctx = &mut *((*state).ctx as *mut PenroseLegacyCtx);
        if depth < (*state).max_depth {
            return 0;
        }
        let n = n as usize;
        let mut xs = [0i32; 4];
        let mut ys = [0i32; 4];
        for i in 0..n {
            let tx = c::penrose_legacy_vx(vs, i as c_int);
            let ty = c::penrose_legacy_vy(vs, i as c_int);
            xs[i] = round_int_nearest_away(tx) as i32;
            ys[i] = round_int_nearest_away(ty) as i32;
            if xs[i] < ctx.xmin || xs[i] > ctx.xmax {
                return 0;
            }
            if ys[i] < ctx.ymin || ys[i] > ctx.ymax {
                return 0;
            }
        }
        ctx.g.add_face(n);
        for i in 0..n {
            let d = ctx.g.get_dot(xs[i], ys[i]);
            ctx.g.set_dot(d, i);
        }
        0
    }
}

/// `sscanf(desc, "G%d,%d,%d", ...)`.
fn scan_penrose_legacy(desc: &[u8]) -> Option<(i32, i32, i32)> {
    let rest = desc.strip_prefix(b"G")?;
    let (xoff, rest) = util::scan_int(rest)?;
    let (yoff, rest) = util::scan_int(rest.strip_prefix(b",")?)?;
    let (aoff, _) = util::scan_int(rest.strip_prefix(b",")?)?;
    Some((xoff, yoff, aoff))
}

fn validate_desc_penrose_legacy(kind: i32, width: i32, height: i32, desc: &[u8]) -> Option<&'static CStr> {
    let which = penrose_which(kind);
    let (mut outer_radius, mut startsz, mut depth) = (0.0f64, 0, 0);
    unsafe {
        c::penrose_legacy_calculate_size(
            which,
            PENROSE_TILESIZE,
            width,
            height,
            &mut outer_radius,
            &mut startsz,
            &mut depth,
        )
    };
    // (Integer sums, as in the C.)
    let squares = |a: i32, b: i32| a.wrapping_mul(a).wrapping_add(b.wrapping_mul(b)) as f64;
    let inner_radius = (outer_radius - unsafe { sys::sqrt(squares(width, height)) }) as i32;

    let Some((xoff, yoff, aoff)) = scan_penrose_legacy(desc) else {
        return Some(c"Invalid format grid description string.");
    };
    if unsafe { sys::sqrt(squares(xoff, yoff)) } > inner_radius as f64 {
        return Some(c"Patch offset out of bounds.");
    }
    if (aoff % 36) != 0 || !(0..360).contains(&aoff) {
        return Some(c"Angle offset out of bounds.");
    }

    // Test-generate to ensure these parameters don't end us up with no
    // grid at all.
    if new_penrose_legacy(width, height, which, desc).is_none() {
        return Some(c"Patch coordinates do not identify a usable grid fragment");
    }
    None
}

fn new_penrose_legacy(width: i32, height: i32, which: c_int, desc: &[u8]) -> Option<Grid> {
    let tilesize = PENROSE_TILESIZE;
    let (xoff, yoff, aoff) = scan_penrose_legacy(desc).expect("Invalid grid description.");
    let (mut rradius, mut start_size, mut max_depth) = (0.0f64, 0, 0);
    unsafe {
        c::penrose_legacy_calculate_size(
            which,
            tilesize,
            width,
            height,
            &mut rradius,
            &mut start_size,
            &mut max_depth,
        )
    };

    let xsz = width * tilesize;
    let ysz = height * tilesize;
    let mut ctx = PenroseLegacyCtx {
        xmin: xoff.wrapping_sub(xsz / 2),
        xmax: xoff.wrapping_add(xsz / 2),
        ymin: yoff.wrapping_sub(ysz / 2),
        ymax: yoff.wrapping_add(ysz / 2),
        g: Builder::new(),
    };
    ctx.g.tilesize = tilesize;
    let mut ps = c::PenroseLegacyState {
        start_size,
        max_depth,
        new_tile: penrose_legacy_set_faces,
        ctx: &mut ctx as *mut PenroseLegacyCtx as *mut c_void,
    };
    unsafe { c::penrose_legacy(&mut ps, which, aoff) };
    let PenroseLegacyCtx { xmin, xmax, ymin, ymax, mut g } = ctx;

    // Return None if we ended up with an empty grid, either before or
    // after trimming.
    if g.num_faces() == 0 || g.dots.is_empty() {
        return None;
    }
    g.trim_vigorously(false);
    if g.num_faces() == 0 || g.dots.is_empty() {
        return None;
    }
    let mut g = g.finish();

    // Centre the grid in its originally promised rectangle.
    g.lowest_x -= ((xmax - xmin) - (g.highest_x - g.lowest_x)) / 2;
    g.highest_x = g.lowest_x + (xmax - xmin);
    g.lowest_y -= ((ymax - ymin) - (g.highest_y - g.lowest_y)) / 2;
    g.highest_y = g.lowest_y + (ymax - ymin);
    Some(g)
}

// The Penrose grids of today.

const PENROSE_XUNIT_P2: i32 = 37;
const PENROSE_YUNIT_P2: i32 = 44;
const PENROSE_XUNIT_P3: i32 = 30;
const PENROSE_YUNIT_P3: i32 = 35;

/// The size to ask the tiling code for, as (w, h).
fn api_size_penrose(width: i32, height: i32, which: c_int) -> (i32, i32) {
    let xunit = if which == c::PENROSE_P2 { PENROSE_XUNIT_P2 } else { PENROSE_XUNIT_P3 };
    let yunit = if which == c::PENROSE_P2 { PENROSE_YUNIT_P2 } else { PENROSE_YUNIT_P3 };
    (width * PENROSE_TILESIZE / yunit, height * PENROSE_TILESIZE / xunit)
}

fn new_desc_penrose(kind: i32, width: i32, height: i32, rs: &mut RandomState) -> Vec<u8> {
    let which = penrose_which(kind);
    let (w, h) = api_size_penrose(width, height, which);
    let mut tries = 0;
    loop {
        tries += 1;
        let buf = unsafe {
            let mut params: c::PenrosePatchParams = core::mem::zeroed();
            c::penrose_tiling_randomise(&mut params, which, h, w, rs);
            let mut buf = Vec::with_capacity(params.ncoords + 2);
            buf.push(b'0' + params.orientation as u8);
            buf.push(b'0' + params.start_vertex as u8);
            buf.extend_from_slice(core::slice::from_raw_parts(params.coords as *const u8, params.ncoords));
            sys::free(params.coords as *mut c_void);
            buf
        };
        if tries == DESC_TRIES || usable(|| penrose_patch(width, height, which, &buf)) {
            return buf;
        }
    }
}

/// What a Penrose description says: the orientation, the starting
/// vertex and the letters.
fn desc_to_penrose_params(desc: &[u8], which: c_int) -> Result<(i32, u32, &[u8]), &'static CStr> {
    if desc.is_empty() {
        return Err(c"empty grid description");
    }
    if !desc[0].is_ascii_digit() {
        return Err(c"expected digit at start of grid description");
    }
    let orientation = (desc[0] - b'0') as i32;
    // (The C goes on to make room for a negative number of letters when
    // the description is one digit long.)
    let start_vertex = match desc.get(1) {
        Some(&c @ b'0'..=b'2') => (c - b'0') as u32,
        _ => return Err(c"expected digit as second char of grid description"),
    };
    let coords = &desc[2..];
    if coords.iter().any(|&c| !unsafe { c::penrose_valid_letter(c as c_char, which) }) {
        return Err(c"expected tile letter in grid description");
    }
    Ok((orientation, start_vertex, coords))
}

fn validate_desc_penrose(kind: i32, width: i32, height: i32, desc: Option<&[u8]>) -> Option<&'static CStr> {
    let which = penrose_which(kind);
    let Some(desc) = desc else {
        return Some(c"Missing grid description string.");
    };
    if desc.first() == Some(&b'G') {
        return validate_desc_penrose_legacy(kind, width, height, desc);
    }
    match desc_to_penrose_params(desc, which) {
        Err(e) => Some(e),
        Ok((orientation, start_vertex, coords)) => {
            let params = c::PenrosePatchParams {
                start_vertex,
                orientation,
                ncoords: coords.len(),
                coords: coords.as_ptr() as *mut c_char,
            };
            if let Some(e) = unsafe { message(c::penrose_tiling_params_invalid(&params, which)) } {
                return Some(e);
            }
            if !usable(|| penrose_patch(width, height, which, desc)) {
                return Some(EMPTY_PATCH);
            }
            None
        }
    }
}

struct PenroseCtx {
    g: Builder,
    xunit: i32,
    yunit: i32,
}

extern "C" fn penrose_callback(vctx: *mut c_void, coords: *const c_int) {
    unsafe {
        let ctx = &mut *(vctx as *mut PenroseCtx);
        let coords = core::slice::from_raw_parts(coords, 16);
        ctx.g.add_face(4);
        for i in 0..4 {
            // A coordinate is a + b sqrt 5; x and y change places.
            let x = coords[4 * i + 2] * ctx.yunit + c::n_times_root_k(coords[4 * i + 3] * ctx.yunit, 5);
            let y = coords[4 * i] * ctx.xunit + c::n_times_root_k(coords[4 * i + 1] * ctx.xunit, 5);
            let d = ctx.g.get_dot(x, y);
            ctx.g.set_dot(d, i);
        }
    }
}

/// Moves the bounds of a grid so that it sits in the middle of a
/// rectangle `w` by `h`.
fn recentre(g: &mut Grid, w: i32, h: i32) {
    g.lowest_x -= (w - (g.highest_x - g.lowest_x)) / 2;
    g.lowest_y -= (h - (g.highest_y - g.lowest_y)) / 2;
    g.highest_x = g.lowest_x + w;
    g.highest_y = g.lowest_y + h;
}

/// What the C says of an old Penrose description that leaves nothing
/// in the window. It does not look for the same in the descriptions
/// of today, and makes a grid of nothing, or stops on an assertion.
const EMPTY_PATCH: &CStr = c"Patch coordinates do not identify a usable grid fragment";

/// Whether a patch of a tiling has enough in it for a puzzle: two
/// tiles, as one alone has no loop to find but its own edge.
///
/// A small patch can come out with no tiles, or (in the C) with none
/// left after trimming. The C makes a grid of it all the same, or stops
/// on an assertion. Here a description like that is not valid, and a
/// new one is drawn again until it gives something: more random numbers
/// than the C draws, but only where the C does not get as far as a
/// puzzle.
fn usable(patch: impl FnOnce() -> Builder) -> bool {
    patch().num_faces() >= 2
}

/// How many times to draw a description before giving up on a size
/// that seems too small for any tile to fit.
const DESC_TRIES: usize = 1000;

/// The tiles a Penrose description gives, trimmed.
fn penrose_patch(width: i32, height: i32, which: c_int, desc: &[u8]) -> Builder {
    let (orientation, start_vertex, coords) =
        desc_to_penrose_params(desc, which).expect("validate_desc_penrose should have failed");
    let mut ctx = PenroseCtx {
        g: Builder::new(),
        xunit: if which == c::PENROSE_P2 { PENROSE_XUNIT_P2 } else { PENROSE_XUNIT_P3 },
        yunit: if which == c::PENROSE_P2 { PENROSE_YUNIT_P2 } else { PENROSE_YUNIT_P3 },
    };
    ctx.g.tilesize = PENROSE_TILESIZE;
    let (w, h) = api_size_penrose(width, height, which);
    unsafe {
        let params = c::PenrosePatchParams {
            start_vertex,
            orientation,
            ncoords: coords.len(),
            coords: coords.as_ptr() as *mut c_char,
        };
        c::penrose_tiling_generate(
            &params,
            h,
            w,
            penrose_callback,
            &mut ctx as *mut PenroseCtx as *mut c_void,
        );
    }
    let mut b = ctx.g;
    b.trim_vigorously(true);
    b
}

fn new_penrose(width: i32, height: i32, kind: i32, desc: &[u8]) -> Grid {
    let which = penrose_which(kind);
    if desc.first() == Some(&b'G') {
        return new_penrose_legacy(width, height, which, desc).expect("Invalid grid description.");
    }
    let b = penrose_patch(width, height, which, desc);
    assert!(b.num_faces() >= 2, "Invalid grid description.");
    let mut g = b.finish();
    recentre(&mut g, width * PENROSE_TILESIZE, height * PENROSE_TILESIZE);
    g
}

// Hats.

const HATS_TILESIZE: i32 = 32;
const HATS_XSQUARELEN: i32 = 4;
const HATS_YSQUARELEN: i32 = 6;
const HATS_XUNIT: i32 = 14;
const HATS_YUNIT: i32 = 8;

fn validate_params_hats(width: i32, height: i32) -> Option<&'static CStr> {
    let l = HATS_TILESIZE;
    if width > i32::MAX / l ||                  /* xextent */
        height > i32::MAX / l ||                 /* yextent */
        width > i32::MAX / (6 * height)
    /* max_dots */
    {
        return Some(c"Grid must not be unreasonably large");
    }
    None
}

fn size_hats(width: i32, height: i32) -> (i32, i32, i32) {
    (HATS_TILESIZE, width * HATS_XUNIT * HATS_XSQUARELEN, height * HATS_YUNIT * HATS_YSQUARELEN)
}

/// Writes a number in decimal.
fn push_decimal(buf: &mut Vec<u8>, n: u32) {
    if n >= 10 {
        push_decimal(buf, n / 10);
    }
    buf.push(b'0' + (n % 10) as u8);
}

fn new_desc_hats(width: i32, height: i32, rs: &mut RandomState) -> Vec<u8> {
    let mut tries = 0;
    loop {
        tries += 1;
        let buf = unsafe {
            let mut hp: c::HatPatchParams = core::mem::zeroed();
            c::hat_tiling_randomise(&mut hp, width, height, rs);
            let mut buf = Vec::new();
            for &coord in core::slice::from_raw_parts(hp.coords, hp.ncoords) {
                push_decimal(&mut buf, coord as u32);
                buf.push(b',');
            }
            buf.push(hp.final_metatile as u8);
            sys::free(hp.coords as *mut c_void);
            buf
        };
        if tries == DESC_TRIES || usable(|| hats_patch(width, height, &buf)) {
            return buf;
        }
    }
}

/// What a hat description says: the coordinates and the last metatile.
fn desc_to_hat_params(desc: &[u8]) -> Result<(Vec<u8>, u8), &'static CStr> {
    let mut coords = Vec::new();
    let mut p = desc;
    while p.first().is_some_and(|c| c.is_ascii_digit()) {
        let len = util::digits(p);
        let n = util::atoi(&p[..len]);
        if p.get(len) != Some(&b',') {
            return Err(c"expected ',' in grid description");
        }
        if len > 2 || n > 0xFF {
            return Err(c"too-large coordinate in grid description");
        }
        p = &p[len + 1..];
        coords.push(n as u8);
    }
    match p.first() {
        Some(&c @ (b'H' | b'T' | b'P' | b'F')) => Ok((coords, c)),
        _ => Err(c"invalid character in grid description"),
    }
}

fn validate_desc_hats(width: i32, height: i32, desc: Option<&[u8]>) -> Option<&'static CStr> {
    let Some(desc) = desc else {
        return Some(c"Missing grid description string.");
    };
    match desc_to_hat_params(desc) {
        Err(e) => Some(e),
        Ok((mut coords, final_metatile)) => {
            let hp = c::HatPatchParams {
                ncoords: coords.len(),
                coords: coords.as_mut_ptr(),
                final_metatile: final_metatile as c_char,
            };
            if let Some(e) = unsafe { message(c::hat_tiling_params_invalid(&hp)) } {
                return Some(e);
            }
            if !usable(|| hats_patch(width, height, desc)) {
                return Some(EMPTY_PATCH);
            }
            None
        }
    }
}

extern "C" fn hats_callback(vctx: *mut c_void, nvertices: usize, coords: *mut c_int) {
    unsafe {
        let g = &mut *(vctx as *mut Builder);
        let coords = core::slice::from_raw_parts(coords, 2 * nvertices);
        g.add_face(nvertices);
        for i in 0..nvertices {
            g.corner(i, coords[2 * i] * HATS_XUNIT, coords[2 * i + 1] * HATS_YUNIT);
        }
    }
}

/// The tiles a hat description gives, trimmed.
fn hats_patch(width: i32, height: i32, desc: &[u8]) -> Builder {
    let (mut coords, final_metatile) =
        desc_to_hat_params(desc).expect("validate_desc_hats should have failed");
    let mut g = Builder::new();
    g.tilesize = HATS_TILESIZE;
    unsafe {
        let hp = c::HatPatchParams {
            ncoords: coords.len(),
            coords: coords.as_mut_ptr(),
            final_metatile: final_metatile as c_char,
        };
        c::hat_tiling_generate(&hp, width, height, hats_callback, &mut g as *mut Builder as *mut c_void);
    }
    g.trim_vigorously(true);
    g
}

fn new_hats(width: i32, height: i32, desc: &[u8]) -> Grid {
    let b = hats_patch(width, height, desc);
    assert!(b.num_faces() >= 2, "Invalid grid description.");
    b.finish()
}

// Spectres.

const SPECTRE_TILESIZE: i32 = 32;
const SPECTRE_SQUARELEN: i32 = 7;
const SPECTRE_UNIT: i32 = 8;
const SPECTRE_NVERTICES: usize = 14;

fn validate_params_spectres(width: i32, height: i32) -> Option<&'static CStr> {
    let l = SPECTRE_UNIT * SPECTRE_SQUARELEN;
    if width > i32::MAX / l ||                  /* xextent */
        height > i32::MAX / l ||                 /* yextent */
        width > (i32::MAX / SPECTRE_SQUARELEN / SPECTRE_SQUARELEN / height)
    /* max_dots */
    {
        return Some(c"Grid must not be unreasonably large");
    }
    None
}

fn size_spectres(width: i32, height: i32) -> (i32, i32, i32) {
    (SPECTRE_TILESIZE, width * SPECTRE_UNIT * SPECTRE_SQUARELEN, height * SPECTRE_UNIT * SPECTRE_SQUARELEN)
}

fn new_desc_spectres(width: i32, height: i32, rs: &mut RandomState) -> Vec<u8> {
    let mut tries = 0;
    loop {
        tries += 1;
        let buf = new_desc_spectres_once(width, height, rs);
        if tries == DESC_TRIES || usable(|| spectres_patch(width, height, &buf)) {
            return buf;
        }
    }
}

fn new_desc_spectres_once(width: i32, height: i32, rs: &mut RandomState) -> Vec<u8> {
    unsafe {
        let mut sp: c::SpectrePatchParams = core::mem::zeroed();
        c::spectre_tiling_randomise(&mut sp, width * SPECTRE_SQUARELEN, height * SPECTRE_SQUARELEN, rs);
        let mut buf = Vec::with_capacity(sp.ncoords + 2);
        buf.push(if sp.orientation < 10 {
            b'0' + sp.orientation as u8
        } else {
            b'A' + sp.orientation as u8 - 10
        });
        for &coord in core::slice::from_raw_parts(sp.coords, sp.ncoords) {
            assert!(coord < 10);
            buf.push(b'0' + coord);
        }
        buf.push(sp.final_hex as u8);
        sys::free(sp.coords as *mut c_void);
        buf
    }
}

/// What a spectre description says: the orientation, the coordinates
/// and the last hexagon.
fn desc_to_spectre_params(desc: &[u8]) -> Result<(i32, Vec<u8>, u8), &'static CStr> {
    if desc.is_empty() {
        return Err(c"empty grid description");
    }
    if desc.len() < 2 {
        return Err(c"expected at least one numeric coordinate");
    }
    let orientation = match desc[0] {
        c @ b'0'..=b'9' => (c - b'0') as i32,
        c @ (b'A' | b'B') => 10 + (c - b'A') as i32,
        _ => return Err(c"expected digit or A,B at start of grid description"),
    };
    let digits = &desc[1..desc.len() - 1];
    if digits.iter().any(|c| !c.is_ascii_digit()) {
        return Err(c"expected digit in grid description");
    }
    Ok((orientation, digits.iter().map(|c| c - b'0').collect(), desc[desc.len() - 1]))
}

fn validate_desc_spectres(width: i32, height: i32, desc: Option<&[u8]>) -> Option<&'static CStr> {
    let Some(desc) = desc else {
        return Some(c"Missing grid description string.");
    };
    match desc_to_spectre_params(desc) {
        Err(e) => Some(e),
        Ok((orientation, mut coords, final_hex)) => {
            let sp = c::SpectrePatchParams {
                orientation,
                ncoords: coords.len(),
                coords: coords.as_mut_ptr(),
                final_hex: final_hex as c_char,
            };
            if let Some(e) = unsafe { message(c::spectre_tiling_params_invalid(&sp)) } {
                return Some(e);
            }
            if !usable(|| spectres_patch(width, height, desc)) {
                return Some(EMPTY_PATCH);
            }
            None
        }
    }
}

extern "C" fn spectres_callback(vctx: *mut c_void, coords: *const c_int) {
    unsafe {
        let g = &mut *(vctx as *mut Builder);
        let coords = core::slice::from_raw_parts(coords, 4 * SPECTRE_NVERTICES);
        g.add_face(SPECTRE_NVERTICES);
        for i in 0..SPECTRE_NVERTICES {
            // A coordinate is a + b sqrt 3.
            let x = coords[4 * i] * SPECTRE_UNIT + c::n_times_root_k(coords[4 * i + 1] * SPECTRE_UNIT, 3);
            let y = coords[4 * i + 2] * SPECTRE_UNIT + c::n_times_root_k(coords[4 * i + 3] * SPECTRE_UNIT, 3);
            g.corner(i, x, y);
        }
    }
}

/// The tiles a spectre description gives, trimmed.
fn spectres_patch(width: i32, height: i32, desc: &[u8]) -> Builder {
    let width2 = width * SPECTRE_SQUARELEN;
    let height2 = height * SPECTRE_SQUARELEN;
    let (orientation, mut coords, final_hex) =
        desc_to_spectre_params(desc).expect("validate_desc_spectres should have failed");
    let mut b = Builder::new();
    b.tilesize = SPECTRE_TILESIZE;
    unsafe {
        let sp = c::SpectrePatchParams {
            orientation,
            ncoords: coords.len(),
            coords: coords.as_mut_ptr(),
            final_hex: final_hex as c_char,
        };
        c::spectre_tiling_generate(
            &sp,
            width2,
            height2,
            spectres_callback,
            &mut b as *mut Builder as *mut c_void,
        );
    }
    b.trim_vigorously(true);
    b
}

fn new_spectres(width: i32, height: i32, desc: &[u8]) -> Grid {
    let b = spectres_patch(width, height, desc);
    assert!(b.num_faces() >= 2, "Invalid grid description.");
    let mut g = b.finish();
    recentre(&mut g, width * SPECTRE_SQUARELEN * SPECTRE_UNIT, height * SPECTRE_SQUARELEN * SPECTRE_UNIT);
    g
}

// ----------------------------------------------------------------------
// The way in.

/// What is wrong with a size for a shape of grid, if anything.
pub fn validate_params(kind: i32, width: i32, height: i32) -> Option<&'static CStr> {
    if width <= 0 || height <= 0 {
        return Some(c"Width and height must both be positive");
    }
    match kind {
        GRID_SQUARE => validate_params_square(width, height),
        GRID_HONEYCOMB => validate_params_honeycomb(width, height),
        GRID_TRIANGULAR => validate_params_triangular(width, height),
        GRID_SNUBSQUARE => validate_params_snubsquare(width, height),
        GRID_CAIRO => validate_params_cairo(width, height),
        GRID_GREATHEXAGONAL => validate_params_greathexagonal(width, height),
        GRID_KAGOME => validate_params_kagome(width, height),
        GRID_OCTAGONAL => validate_params_octagonal(width, height),
        GRID_KITE => validate_params_kites(width, height),
        GRID_FLORET => validate_params_floret(width, height),
        GRID_DODECAGONAL => validate_params_dodecagonal(width, height),
        GRID_GREATDODECAGONAL => validate_params_greatdodecagonal(width, height),
        GRID_GREATGREATDODECAGONAL => validate_params_greatgreatdodecagonal(width, height),
        GRID_COMPASSDODECAGONAL => validate_params_compassdodecagonal(width, height),
        GRID_PENROSE_P2 | GRID_PENROSE_P3 => validate_params_penrose(width, height),
        GRID_HATS => validate_params_hats(width, height),
        GRID_SPECTRES => validate_params_spectres(width, height),
        _ => panic!("no such grid type"),
    }
}

/// The extra description a shape needs to say which grid of that size
/// is meant (the aperiodic tilings, and "0" for today's triangles), or
/// `None`. It never has an underscore in it.
pub fn new_desc(kind: i32, width: i32, height: i32, rs: &mut RandomState) -> Option<Vec<u8>> {
    match kind {
        GRID_PENROSE_P2 | GRID_PENROSE_P3 => Some(new_desc_penrose(kind, width, height, rs)),
        GRID_HATS => Some(new_desc_hats(width, height, rs)),
        GRID_SPECTRES => Some(new_desc_spectres(width, height, rs)),
        GRID_TRIANGULAR => Some(b"0".to_vec()),
        _ => None,
    }
}

pub fn validate_desc(kind: i32, width: i32, height: i32, desc: Option<&[u8]>) -> Option<&'static CStr> {
    match kind {
        GRID_PENROSE_P2 | GRID_PENROSE_P3 => validate_desc_penrose(kind, width, height, desc),
        GRID_HATS => validate_desc_hats(width, height, desc),
        GRID_SPECTRES => validate_desc_spectres(width, height, desc),
        GRID_TRIANGULAR => match desc {
            None | Some(b"0") => None,
            _ => Some(c"Unrecognised grid description."),
        },
        _ => {
            if desc.is_some() {
                return Some(c"Grid description strings not used with this grid type");
            }
            None
        }
    }
}

/// The size of a tile and of the whole grid, in grid coordinates.
pub fn compute_size(kind: i32, width: i32, height: i32) -> (i32, i32, i32) {
    match kind {
        GRID_SQUARE => size_square(width, height),
        GRID_HONEYCOMB => size_honeycomb(width, height),
        GRID_TRIANGULAR => size_triangular(width, height),
        GRID_SNUBSQUARE => size_snubsquare(width, height),
        GRID_CAIRO => size_cairo(width, height),
        GRID_GREATHEXAGONAL => size_greathexagonal(width, height),
        GRID_KAGOME => size_kagome(width, height),
        GRID_OCTAGONAL => size_octagonal(width, height),
        GRID_KITE => size_kites(width, height),
        GRID_FLORET => size_floret(width, height),
        GRID_DODECAGONAL => size_dodecagonal(width, height),
        GRID_GREATDODECAGONAL => size_greatdodecagonal(width, height),
        GRID_GREATGREATDODECAGONAL => size_greatgreatdodecagonal(width, height),
        GRID_COMPASSDODECAGONAL => size_compassdodecagonal(width, height),
        GRID_PENROSE_P2 | GRID_PENROSE_P3 => size_penrose(width, height),
        GRID_HATS => size_hats(width, height),
        GRID_SPECTRES => size_spectres(width, height),
        _ => panic!("no such grid type"),
    }
}

impl Grid {
    /// The grid of a shape and size. `desc` must have passed
    /// `validate_desc`.
    pub fn new(kind: i32, width: i32, height: i32, desc: Option<&[u8]>) -> Grid {
        let needed = || desc.expect("Invalid grid description.");
        match kind {
            GRID_SQUARE => new_square(width, height),
            GRID_HONEYCOMB => new_honeycomb(width, height),
            GRID_TRIANGULAR => new_triangular(width, height, desc),
            GRID_SNUBSQUARE => new_snubsquare(width, height),
            GRID_CAIRO => new_cairo(width, height),
            GRID_GREATHEXAGONAL => new_greathexagonal(width, height),
            GRID_KAGOME => new_kagome(width, height),
            GRID_OCTAGONAL => new_octagonal(width, height),
            GRID_KITE => new_kites(width, height),
            GRID_FLORET => new_floret(width, height),
            GRID_DODECAGONAL => new_dodecagonal(width, height),
            GRID_GREATDODECAGONAL => new_greatdodecagonal(width, height),
            GRID_GREATGREATDODECAGONAL => new_greatgreatdodecagonal(width, height),
            GRID_COMPASSDODECAGONAL => new_compassdodecagonal(width, height),
            GRID_PENROSE_P2 | GRID_PENROSE_P3 => new_penrose(width, height, kind, needed()),
            GRID_HATS => new_hats(width, height, needed()),
            GRID_SPECTRES => new_spectres(width, height, needed()),
            _ => panic!("no such grid type"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::CString;
    use std::format;
    use std::string::String;

    /// The C's structures, to read its grids.
    mod cref {
        use super::*;

        #[repr(C)]
        pub struct Face {
            pub index: c_int,
            pub order: c_int,
            pub edges: *mut *mut Edge,
            pub dots: *mut *mut Dot,
            pub has_incentre: bool,
            pub ix: c_int,
            pub iy: c_int,
        }

        #[repr(C)]
        pub struct Edge {
            pub dot1: *mut Dot,
            pub dot2: *mut Dot,
            pub face1: *mut Face,
            pub face2: *mut Face,
            pub index: c_int,
        }

        #[repr(C)]
        pub struct Dot {
            pub index: c_int,
            pub order: c_int,
            pub edges: *mut *mut Edge,
            pub faces: *mut *mut Face,
            pub x: c_int,
            pub y: c_int,
        }

        #[repr(C)]
        pub struct Grid {
            pub num_faces: c_int,
            pub size_faces: c_int,
            pub faces: *mut *mut Face,
            pub num_edges: c_int,
            pub size_edges: c_int,
            pub edges: *mut *mut Edge,
            pub num_dots: c_int,
            pub size_dots: c_int,
            pub dots: *mut *mut Dot,
            pub lowest_x: c_int,
            pub lowest_y: c_int,
            pub highest_x: c_int,
            pub highest_y: c_int,
            pub tilesize: c_int,
            pub refcount: c_int,
        }

        extern "C" {
            pub fn grid_validate_params(kind: c_int, width: c_int, height: c_int) -> *const c_char;
            pub fn grid_new_desc(
                kind: c_int,
                width: c_int,
                height: c_int,
                rs: *mut RandomState,
            ) -> *mut c_char;
            pub fn grid_validate_desc(
                kind: c_int,
                width: c_int,
                height: c_int,
                desc: *const c_char,
            ) -> *const c_char;
            pub fn grid_new(kind: c_int, width: c_int, height: c_int, desc: *const c_char) -> *mut Grid;
            pub fn grid_free(g: *mut Grid);
            pub fn grid_nearest_edge(g: *mut Grid, x: c_int, y: c_int) -> *mut Edge;
            pub fn grid_compute_size(
                kind: c_int,
                width: c_int,
                height: c_int,
                tilesize: *mut c_int,
                xextent: *mut c_int,
                yextent: *mut c_int,
            );
            pub fn grid_find_incentre(f: *mut Face);
        }
    }

    const REGULAR: core::ops::Range<i32> = GRID_SQUARE..GRID_PENROSE_P2;
    const ALL: core::ops::Range<i32> = GRID_SQUARE..GRID_SPECTRES + 1;

    fn text(m: Option<&CStr>) -> Option<String> {
        m.map(|m| m.to_str().unwrap().into())
    }

    fn c_validate_desc(kind: i32, w: i32, h: i32, desc: Option<&[u8]>) -> Option<String> {
        let owned = desc.map(|d| CString::new(d).unwrap());
        let p = owned.as_ref().map_or(core::ptr::null(), |d| d.as_ptr());
        unsafe { text(message(cref::grid_validate_desc(kind, w, h, p))) }
    }

    fn c_new_desc(kind: i32, w: i32, h: i32, seed: &[u8]) -> (Option<Vec<u8>>, u64) {
        let mut rs = RandomState::new(seed);
        unsafe {
            let p = cref::grid_new_desc(kind, w, h, &mut rs);
            let desc = if p.is_null() {
                None
            } else {
                let d = CStr::from_ptr(p).to_bytes().to_vec();
                sys::free(p as *mut c_void);
                Some(d)
            };
            (desc, rs.upto(1 << 20))
        }
    }

    /// Everything about a grid, the same way from either side.
    #[derive(PartialEq, Eq, Debug)]
    struct Picture {
        edges: Vec<Edge>,
        face_dots: Vec<Vec<u32>>,
        face_edges: Vec<Vec<u32>>,
        dot_edges: Vec<Vec<u32>>,
        dot_faces: Vec<Vec<u32>>,
        dot_xy: Vec<(i32, i32)>,
        incentres: Vec<(i32, i32)>,
        bounds: (i32, i32, i32, i32),
        tilesize: i32,
        nearest: Vec<Option<usize>>,
    }

    /// The points to ask for the nearest edge to: a lattice over the
    /// grid and a little beyond, at a spacing that is not a round
    /// number of anything.
    fn probes(bounds: (i32, i32, i32, i32), tilesize: i32) -> Vec<(i32, i32)> {
        let (x0, y0, x1, y1) = bounds;
        let step = (((x1 - x0).max(y1 - y0) + 2 * tilesize) / 37).max(1);
        let mut out = Vec::new();
        let mut y = y0 - tilesize;
        while y <= y1 + tilesize {
            let mut x = x0 - tilesize;
            while x <= x1 + tilesize {
                out.push((x, y));
                x += step;
            }
            y += step;
        }
        out
    }

    fn rust_picture(g: &Grid) -> Picture {
        let bounds = (g.lowest_x, g.lowest_y, g.highest_x, g.highest_y);
        // Asking twice must give the same answer.
        let incentres: Vec<_> = (0..g.num_faces()).map(|f| g.incentre(f)).collect();
        assert_eq!(incentres, (0..g.num_faces()).map(|f| g.incentre(f)).collect::<Vec<_>>());
        Picture {
            edges: g.edges.clone(),
            face_dots: (0..g.num_faces()).map(|f| g.face_dots(f).to_vec()).collect(),
            face_edges: (0..g.num_faces()).map(|f| g.face_edges(f).to_vec()).collect(),
            dot_edges: (0..g.num_dots()).map(|d| g.dot_edges(d).to_vec()).collect(),
            dot_faces: (0..g.num_dots()).map(|d| g.dot_faces(d).to_vec()).collect(),
            dot_xy: (0..g.num_dots()).map(|d| g.dot_xy(d)).collect(),
            incentres,
            bounds,
            tilesize: g.tilesize,
            nearest: probes(bounds, g.tilesize).into_iter().map(|(x, y)| g.nearest_edge(x, y)).collect(),
        }
    }

    fn c_picture(kind: i32, w: i32, h: i32, desc: Option<&[u8]>) -> Picture {
        let owned = desc.map(|d| CString::new(d).unwrap());
        let p = owned.as_ref().map_or(core::ptr::null(), |d| d.as_ptr());
        unsafe {
            let raw = cref::grid_new(kind, w, h, p);
            let g = &*raw;
            let (nf, ne, nd) = (g.num_faces as usize, g.num_edges as usize, g.num_dots as usize);
            let face_index = |f: *mut cref::Face| if f.is_null() { None } else { Some((*f).index as u32) };
            let faces: Vec<&cref::Face> = (0..nf).map(|i| &**g.faces.add(i)).collect();
            let dots: Vec<&cref::Dot> = (0..nd).map(|i| &**g.dots.add(i)).collect();
            let c_edges: Vec<&cref::Edge> = (0..ne).map(|i| &**g.edges.add(i)).collect();
            for (i, f) in faces.iter().enumerate() {
                assert_eq!(f.index as usize, i);
            }
            for (i, d) in dots.iter().enumerate() {
                assert_eq!(d.index as usize, i);
            }
            for (i, e) in c_edges.iter().enumerate() {
                assert_eq!(e.index as usize, i);
            }
            let bounds = (g.lowest_x, g.lowest_y, g.highest_x, g.highest_y);
            let picture = Picture {
                edges: c_edges
                    .iter()
                    .map(|e| Edge {
                        dot1: (*e.dot1).index as u32,
                        dot2: (*e.dot2).index as u32,
                        face1: face_index(e.face1),
                        face2: face_index(e.face2),
                    })
                    .collect(),
                face_dots: faces
                    .iter()
                    .map(|f| (0..f.order as usize).map(|j| (**f.dots.add(j)).index as u32).collect())
                    .collect(),
                face_edges: faces
                    .iter()
                    .map(|f| (0..f.order as usize).map(|j| (**f.edges.add(j)).index as u32).collect())
                    .collect(),
                dot_edges: dots
                    .iter()
                    .map(|d| (0..d.order as usize).map(|j| (**d.edges.add(j)).index as u32).collect())
                    .collect(),
                dot_faces: dots
                    .iter()
                    .map(|d| {
                        (0..d.order as usize)
                            .map(|j| face_index(*d.faces.add(j)).unwrap_or(OUTSIDE))
                            .collect()
                    })
                    .collect(),
                dot_xy: dots.iter().map(|d| (d.x, d.y)).collect(),
                incentres: (0..nf)
                    .map(|i| {
                        let f = *g.faces.add(i);
                        cref::grid_find_incentre(f);
                        ((*f).ix, (*f).iy)
                    })
                    .collect(),
                bounds,
                tilesize: g.tilesize,
                nearest: probes(bounds, g.tilesize)
                    .into_iter()
                    .map(|(x, y)| {
                        let e = cref::grid_nearest_edge(raw, x, y);
                        if e.is_null() {
                            None
                        } else {
                            Some((*e).index as usize)
                        }
                    })
                    .collect(),
            };
            cref::grid_free(raw);
            picture
        }
    }

    fn assert_same_grid(kind: i32, w: i32, h: i32, desc: Option<&[u8]>) {
        let what = format!("kind {kind} {w}x{h} {:?}", desc.map(String::from_utf8_lossy));
        assert_eq!(text(validate_desc(kind, w, h, desc)), None, "{what}");
        let c = c_picture(kind, w, h, desc);
        let rust = rust_picture(&Grid::new(kind, w, h, desc));
        // Field by field, so that a failure does not print the lot.
        assert_eq!(rust.dot_xy, c.dot_xy, "{what}: dots");
        assert_eq!(rust.face_dots, c.face_dots, "{what}: face dots");
        assert_eq!(rust.edges, c.edges, "{what}: edges");
        assert_eq!(rust.face_edges, c.face_edges, "{what}: face edges");
        assert_eq!(rust.dot_edges, c.dot_edges, "{what}: dot edges");
        assert_eq!(rust.dot_faces, c.dot_faces, "{what}: dot faces");
        assert_eq!(rust.incentres, c.incentres, "{what}: incentres");
        assert_eq!(rust.bounds, c.bounds, "{what}: bounds");
        assert_eq!(rust.tilesize, c.tilesize, "{what}: tilesize");
        assert_eq!(rust.nearest, c.nearest, "{what}: nearest edges");
    }

    #[test]
    fn regular_grids_match_c() {
        let sizes =
            [(1, 1), (1, 2), (2, 1), (2, 2), (1, 5), (5, 1), (3, 3), (3, 4), (4, 3), (5, 6), (6, 5), (9, 8)];
        for kind in REGULAR {
            for (w, h) in sizes {
                if validate_params(kind, w, h).is_some() {
                    continue;
                }
                let desc = c_new_desc(kind, w, h, b"regular").0;
                assert_same_grid(kind, w, h, desc.as_deref());
            }
        }
    }

    #[test]
    fn old_triangular_grids_match_c() {
        for (w, h) in [(1, 1), (1, 2), (2, 1), (3, 3), (4, 5), (5, 4), (8, 7)] {
            assert_same_grid(GRID_TRIANGULAR, w, h, None);
        }
    }

    #[test]
    fn tilings_match_c() {
        // At sizes where the C always has something left after trimming.
        for kind in GRID_PENROSE_P2..=GRID_SPECTRES {
            for (w, h) in [(5, 5), (5, 8), (6, 6), (9, 7), (12, 12)] {
                for seed in 0..4 {
                    let seed = format!("tiling{kind}-{w}-{h}-{seed}");
                    let (desc, next) = c_new_desc(kind, w, h, seed.as_bytes());
                    let mut rs = RandomState::new(seed.as_bytes());
                    assert_eq!(new_desc(kind, w, h, &mut rs), desc, "{seed}");
                    assert_eq!(rs.upto(1 << 20), next, "{seed}");
                    assert_same_grid(kind, w, h, desc.as_deref());
                }
            }
        }
    }

    /// Whether the C keeps anything of this grid: it needs a dot with
    /// faces all round it.
    fn has_landlocked_dot(g: &Grid) -> bool {
        (0..g.num_dots()).any(|d| !g.dot_faces(d).contains(&OUTSIDE))
    }

    #[test]
    fn small_tilings_always_give_a_grid() {
        // Down to the smallest Loopy allows, the C often has nothing
        // left (bug 96). Here there is always a grid, and it is the
        // C's whenever the C has one.
        let (mut compared, mut rescued) = (0, 0);
        for kind in GRID_PENROSE_P2..=GRID_SPECTRES {
            for (w, h) in [(3, 3), (3, 4), (4, 3), (4, 4), (3, 7)] {
                for seed in 0..12 {
                    let seed = format!("small{kind}-{w}-{h}-{seed}");
                    let mut rs = RandomState::new(seed.as_bytes());
                    let desc = new_desc(kind, w, h, &mut rs).unwrap();
                    assert_eq!(text(validate_desc(kind, w, h, Some(&desc))), None, "{seed}");
                    let g = Grid::new(kind, w, h, Some(&desc));
                    assert!(g.num_faces() >= 2, "{seed}");
                    // Euler: a patch joined edge to edge has one more
                    // dot and face than edges.
                    assert_eq!(g.num_dots() + g.num_faces(), g.num_edges() + 1, "{seed}");
                    for f in 0..g.num_faces() {
                        g.incentre(f);
                    }
                    if has_landlocked_dot(&g) {
                        assert_same_grid(kind, w, h, Some(&desc));
                        compared += 1;
                    } else {
                        rescued += 1;
                    }
                }
            }
        }
        assert!(compared > 100 && rescued > 10, "{compared} compared, {rescued} rescued");
    }

    #[test]
    fn descriptions_of_nothing_are_refused() {
        // (The C takes these: "21U" stops it on an assertion.)
        assert_eq!(validate_desc(GRID_PENROSE_P2, 3, 3, Some(b"21U")), Some(EMPTY_PATCH));
        let mut rs = RandomState::new(b"nothing");
        let desc = new_desc(GRID_PENROSE_P3, 1, 1, &mut rs).unwrap();
        assert_eq!(validate_desc(GRID_PENROSE_P3, 1, 1, Some(&desc)), Some(EMPTY_PATCH));
    }

    #[test]
    fn old_penrose_grids_match_c() {
        let mut made = 0;
        for kind in [GRID_PENROSE_P2, GRID_PENROSE_P3] {
            for (w, h) in [(3, 3), (5, 4), (6, 8)] {
                for desc in
                    ["G0,0,0", "G120,-75,36", "G-200,310,324", "G13,7,180", "G0,0,72trailing", "G 5, 5, 0"]
                {
                    let desc = desc.as_bytes();
                    let c = c_validate_desc(kind, w, h, Some(desc));
                    assert_eq!(text(validate_desc(kind, w, h, Some(desc))), c, "{w}x{h} {desc:?}");
                    if c.is_none() {
                        assert_same_grid(kind, w, h, Some(desc));
                        made += 1;
                    }
                }
            }
        }
        assert!(made >= 12, "only {made} old Penrose grids made");
    }

    #[test]
    fn sizes_and_limits_match_c() {
        let big = [
            1,
            2,
            3,
            7,
            10,
            100,
            1000,
            9999,
            46340,
            46341,
            100_000,
            1_000_000,
            10_000_000,
            21_474_836,
            21_474_837,
            100_000_000,
            715_827_882,
            1_073_741_823,
            i32::MAX,
        ];
        for kind in ALL {
            for w in [-1, 0].into_iter().chain(big) {
                for h in [-1, 0].into_iter().chain(big) {
                    let c = unsafe { text(message(cref::grid_validate_params(kind, w, h))) };
                    assert_eq!(text(validate_params(kind, w, h)), c, "kind {kind} {w}x{h}");
                }
            }
            for w in 1..12 {
                for h in 1..12 {
                    let (mut t, mut x, mut y) = (0, 0, 0);
                    unsafe { cref::grid_compute_size(kind, w, h, &mut t, &mut x, &mut y) };
                    assert_eq!(compute_size(kind, w, h), (t, x, y), "kind {kind} {w}x{h}");
                }
            }
        }
    }

    #[test]
    fn descriptions_are_judged_as_c_judges_them() {
        let mut rs = RandomState::new(b"mangle");
        let mut same = 0;
        for kind in ALL {
            let (w, h) = (6, 6);
            let mut descs: Vec<Option<Vec<u8>>> =
                vec![None, Some(vec![]), Some(b"0".to_vec()), Some(b"1".to_vec())];
            for d in [
                "00",
                "03",
                "0a",
                "x",
                "G",
                "G1,2",
                "G0,0,35",
                "G0,0,360",
                "G99999,0,0",
                "5,H",
                "5,",
                "5",
                "H",
            ] {
                descs.push(Some(d.as_bytes().to_vec()));
            }
            for d in
                ["100,H", "256,7,H", "7,,H", "A0", "C0", "0", "00S", "0x0S", "B123456G", "99", "999,H", "25,"]
            {
                descs.push(Some(d.as_bytes().to_vec()));
            }
            if let (Some(good), _) = c_new_desc(kind, w, h, b"mangle") {
                descs.push(Some(good.clone()));
                for _ in 0..60 {
                    let mut d = good.clone();
                    match rs.upto(4) {
                        0 => {
                            let i = rs.upto(d.len() as u64) as usize;
                            d[i] = b"0123456789ABCDEFGHPSTUVXY,abcdefz "[rs.upto(34) as usize];
                        }
                        1 => {
                            let i = rs.upto(d.len() as u64) as usize;
                            d.remove(i);
                        }
                        2 => {
                            let i = rs.upto(d.len() as u64 + 1) as usize;
                            d.insert(i, b"0123456789ABCDEFGHPSTUVXY,abcdefz "[rs.upto(34) as usize]);
                        }
                        _ => d.truncate(rs.upto(d.len() as u64) as usize),
                    }
                    descs.push(Some(d));
                }
            }
            for desc in descs {
                let desc = desc.as_deref();
                // (A Penrose description one character long has the C
                // ask for all the memory there is.)
                if (kind == GRID_PENROSE_P2 || kind == GRID_PENROSE_P3)
                    && desc.is_some_and(|d| d.len() < 2 && d != b"G")
                {
                    assert!(validate_desc(kind, w, h, desc).is_some());
                    continue;
                }
                let c = c_validate_desc(kind, w, h, desc);
                let what = format!("kind {kind} {:?}", desc.map(String::from_utf8_lossy));
                let rust = validate_desc(kind, w, h, desc);
                if rust == Some(EMPTY_PATCH) && c.is_none() {
                    // (A description of nothing, which the C lets by.)
                    continue;
                }
                assert_eq!(text(rust), c, "{what}");
                // Whatever passes must make a grid, and the same one
                // if the C has anything left of it.
                if c.is_none() {
                    if has_landlocked_dot(&Grid::new(kind, w, h, desc)) {
                        assert_same_grid(kind, w, h, desc);
                        same += 1;
                    }
                }
            }
        }
        assert!(same > 40, "only {same} descriptions made grids");
    }
}
