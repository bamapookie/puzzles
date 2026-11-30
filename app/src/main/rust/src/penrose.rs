//! The Penrose tilings (`penrose.c`): kites and darts (P2), and thick
//! and thin rhombs (P3).
//!
//! Each tile is two triangles side by side, and the triangles are what
//! the tiling is made of here: four kinds for each tiling (A, B, U, V
//! for P2 and C, D, X, Y for P3), each of which expands to two or
//! three smaller triangles of the same four kinds. A triangle is known
//! by its coordinates: its own letter, the letter of the triangle it
//! is part of, and so on up. `transition` says what lies across each
//! edge of a triangle: a sibling within the same parent, or an edge of
//! the parent to cross first.
//!
//! As with the spectres (see `spectre`), nothing is laid out from the
//! top: a patch spreads from one triangle, the levels above are made up
//! at random as steps come to need them, and the letters that got made
//! up are the description of the patch.

use crate::random::RandomState;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};

/// Kites and darts.
pub const PENROSE_P2: i32 = 0;
/// Thick and thin rhombs.
pub const PENROSE_P3: i32 = 1;

/// The corners of a tile.
pub const NVERTICES: usize = 4;

pub fn valid_letter(c: u8, which: i32) -> bool {
    match c {
        b'A' | b'B' | b'U' | b'V' => which == PENROSE_P2,
        b'C' | b'D' | b'X' | b'Y' => which == PENROSE_P3,
        _ => false,
    }
}

/// What lies across an edge of a triangle.
#[derive(Clone, Copy)]
enum Transition {
    /// Another child of the same parent, entered by this edge of it.
    Internal(u8, u32),
    /// The way out of the parent, by this edge of it, at this end of
    /// the edge (-1 or 1, or 0 for an edge that is not divided).
    External(u32, i32),
    /// No such thing: the letters do not go together.
    Fail,
}
use Transition::{External, Fail, Internal};

/// Across edge `edge` of a `child` within a `parent`.
fn transition(parent: u8, child: u8, edge: u32) -> Transition {
    match (parent, child, edge) {
        (b'A', b'A', 0) => External(2, -1),
        (b'A', b'A', 1) => External(0, 0),
        (b'A', b'A', 2) => Internal(b'B', 1),
        (b'A', b'B', 0) => Internal(b'U', 1),
        (b'A', b'B', 1) => Internal(b'A', 2),
        (b'A', b'B', 2) => External(1, 1),
        (b'A', b'U', 0) => External(2, 1),
        (b'A', b'U', 1) => Internal(b'B', 0),
        (b'A', b'U', 2) => External(1, -1),

        (b'B', b'A', 0) => Internal(b'V', 2),
        (b'B', b'A', 1) => External(2, -1),
        (b'B', b'A', 2) => Internal(b'B', 1),
        (b'B', b'B', 0) => External(1, 1),
        (b'B', b'B', 1) => Internal(b'A', 2),
        (b'B', b'B', 2) => External(0, 0),
        (b'B', b'V', 0) => External(1, -1),
        (b'B', b'V', 1) => External(2, 1),
        (b'B', b'V', 2) => Internal(b'A', 0),

        (b'U', b'B', 0) => Internal(b'U', 1),
        (b'U', b'B', 1) => External(2, 0),
        (b'U', b'B', 2) => External(0, 1),
        (b'U', b'U', 0) => External(1, 0),
        (b'U', b'U', 1) => Internal(b'B', 0),
        (b'U', b'U', 2) => External(0, -1),

        (b'V', b'A', 0) => Internal(b'V', 2),
        (b'V', b'A', 1) => External(0, -1),
        (b'V', b'A', 2) => External(1, 0),
        (b'V', b'V', 0) => External(2, 0),
        (b'V', b'V', 1) => External(0, 1),
        (b'V', b'V', 2) => Internal(b'A', 0),

        (b'C', b'C', 0) => External(1, 1),
        (b'C', b'C', 1) => Internal(b'Y', 1),
        (b'C', b'C', 2) => External(0, 0),
        (b'C', b'Y', 0) => External(2, 0),
        (b'C', b'Y', 1) => Internal(b'C', 1),
        (b'C', b'Y', 2) => External(1, -1),

        (b'D', b'D', 0) => External(2, -1),
        (b'D', b'D', 1) => External(0, 0),
        (b'D', b'D', 2) => Internal(b'X', 2),
        (b'D', b'X', 0) => External(1, 0),
        (b'D', b'X', 1) => External(2, 1),
        (b'D', b'X', 2) => Internal(b'D', 2),

        (b'X', b'C', 0) => External(2, 1),
        (b'X', b'C', 1) => Internal(b'Y', 1),
        (b'X', b'C', 2) => Internal(b'X', 1),
        (b'X', b'X', 0) => External(1, 0),
        (b'X', b'X', 1) => Internal(b'C', 2),
        (b'X', b'X', 2) => External(0, -1),
        (b'X', b'Y', 0) => External(0, 1),
        (b'X', b'Y', 1) => Internal(b'C', 1),
        (b'X', b'Y', 2) => External(2, -1),

        (b'Y', b'D', 0) => External(1, -1),
        (b'Y', b'D', 1) => Internal(b'Y', 2),
        (b'Y', b'D', 2) => Internal(b'X', 2),
        (b'Y', b'X', 0) => External(0, -1),
        (b'Y', b'X', 1) => External(1, 1),
        (b'Y', b'X', 2) => Internal(b'D', 2),
        (b'Y', b'Y', 0) => External(2, 0),
        (b'Y', b'Y', 1) => External(0, 1),
        (b'Y', b'Y', 2) => Internal(b'D', 1),

        _ => Fail,
    }
}

/// Coming into a `parent` by its edge `edge`, at end `end` of it: the
/// child arrived in and the edge of it arrived by.
fn transition_in(parent: u8, edge: u32, end: i32) -> Transition {
    match (parent, edge, end) {
        (b'A', 0, 0) => Internal(b'A', 1),
        (b'A', 1, -1) => Internal(b'B', 2),
        (b'A', 1, 1) => Internal(b'U', 2),
        (b'A', 2, -1) => Internal(b'U', 0),
        (b'A', 2, 1) => Internal(b'A', 0),

        (b'B', 0, 0) => Internal(b'B', 2),
        (b'B', 1, -1) => Internal(b'B', 0),
        (b'B', 1, 1) => Internal(b'V', 0),
        (b'B', 2, -1) => Internal(b'V', 1),
        (b'B', 2, 1) => Internal(b'A', 1),

        (b'U', 0, -1) => Internal(b'B', 2),
        (b'U', 0, 1) => Internal(b'U', 2),
        (b'U', 1, 0) => Internal(b'U', 0),
        (b'U', 2, 0) => Internal(b'B', 1),

        (b'V', 0, -1) => Internal(b'V', 1),
        (b'V', 0, 1) => Internal(b'A', 1),
        (b'V', 1, 0) => Internal(b'A', 2),
        (b'V', 2, 0) => Internal(b'V', 0),

        (b'C', 0, 0) => Internal(b'C', 2),
        (b'C', 1, -1) => Internal(b'C', 0),
        (b'C', 1, 1) => Internal(b'Y', 2),
        (b'C', 2, 0) => Internal(b'Y', 0),

        (b'D', 0, 0) => Internal(b'D', 1),
        (b'D', 1, 0) => Internal(b'X', 0),
        (b'D', 2, -1) => Internal(b'X', 1),
        (b'D', 2, 1) => Internal(b'D', 0),

        (b'X', 0, -1) => Internal(b'Y', 0),
        (b'X', 0, 1) => Internal(b'X', 2),
        (b'X', 1, 0) => Internal(b'X', 0),
        (b'X', 2, -1) => Internal(b'C', 0),
        (b'X', 2, 1) => Internal(b'Y', 2),

        (b'Y', 0, 1) => Internal(b'X', 0),
        (b'Y', 0, -1) => Internal(b'Y', 1),
        (b'Y', 1, -1) => Internal(b'X', 1),
        (b'Y', 1, 1) => Internal(b'D', 0),
        (b'Y', 2, 0) => Internal(b'Y', 0),

        _ => Fail,
    }
}

/// A point of the plane: a sum of whole multiples of 1, t, t^2 and
/// t^3, where t is a tenth of a turn as a complex number.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Point {
    coeffs: [i32; 4],
}

impl Point {
    fn add(self, b: Point) -> Point {
        Point { coeffs: core::array::from_fn(|i| self.coeffs[i] + b.coeffs[i]) }
    }

    fn sub(self, b: Point) -> Point {
        Point { coeffs: core::array::from_fn(|i| self.coeffs[i] - b.coeffs[i]) }
    }

    /// (t^4 = t^3 - t^2 + t - 1.)
    fn mul_by_t(self) -> Point {
        let x = self.coeffs;
        Point { coeffs: [-x[3], x[0] + x[3], x[1] - x[3], x[2] + x[3]] }
    }

    fn mul(self, b: Point) -> Point {
        let a = self.coeffs;
        let mut r = Point { coeffs: core::array::from_fn(|j| a[j] * b.coeffs[3]) };
        for i in (0..3).rev() {
            r = r.mul_by_t();
            for j in 0..4 {
                r.coeffs[j] += a[j] * b.coeffs[i];
            }
        }
        r
    }

    /// t to the power `s`: a turn by `s` tenths.
    fn rot(s: i32) -> Point {
        let mut r = Point { coeffs: [1, 0, 0, 0] };
        let mut tpower = Point { coeffs: [0, 1, 0, 0] };
        let mut s = s.rem_euclid(10);
        loop {
            if s & 1 != 0 {
                r = r.mul(tpower);
            }
            s >>= 1;
            if s == 0 {
                break;
            }
            tpower = tpower.mul(tpower);
        }
        r
    }

    /// Four times the x coordinate.
    fn x(self) -> Coord {
        let p = self.coeffs;
        Coord { c1: 4 * p[0] + p[1] - p[2] + p[3], cr5: p[1] + p[2] - p[3] }
    }

    /// The y coordinate, in units of its own (the tiling is stretched
    /// to fit whole numbers and multiples of sqrt 5).
    fn y(self) -> Coord {
        let p = self.coeffs;
        Coord { c1: 2 * p[1] + p[2] + p[3], cr5: p[2] + p[3] }
    }
}

/// A real number c1 + cr5 sqrt 5.
#[derive(Clone, Copy)]
struct Coord {
    c1: i32,
    cr5: i32,
}

impl Coord {
    fn sign(self) -> i32 {
        let (c1, cr5) = (self.c1 as i64, self.cr5 as i64);
        if c1 == 0 && cr5 == 0 {
            0
        } else if c1 >= 0 && cr5 >= 0 {
            1
        } else if c1 <= 0 && cr5 <= 0 {
            -1
        } else if c1 * c1 > 5 * cr5 * cr5 {
            // The signs differ, and the larger part wins.
            if c1 < 0 {
                -1
            } else {
                1
            }
        } else if cr5 < 0 {
            -1
        } else {
            1
        }
    }

    /// The sign of `self - b`.
    fn cmp(self, b: Coord) -> i32 {
        Coord { c1: self.c1 - b.c1, cr5: self.cr5 - b.cr5 }.sign()
    }
}

struct Triangle {
    vertices: [Point; 3],
    /// Its coordinates: its letter, then its parents' letters.
    pc: Vec<u8>,
    /// Whether the tile it is half of has been handed out.
    reported: bool,
}

/// What to multiply one edge of a triangle by, as a vector, to get the
/// next.
fn triangle_post_edge(c: u8, edge: usize) -> Point {
    const ACUTE: [Point; 3] =
        [Point { coeffs: [-1, 1, 0, 1] }, Point { coeffs: [-1, 1, -1, 1] }, Point { coeffs: [-1, 1, 0, 0] }];
    const OBTUSE: [Point; 3] =
        [Point { coeffs: [0, -1, 1, 0] }, Point { coeffs: [0, 0, 1, 0] }, Point { coeffs: [-1, 0, 0, 1] }];
    match c {
        b'A' | b'B' | b'C' | b'D' => ACUTE[edge],
        _ => OBTUSE[edge],
    }
}

/// The corners of a triangle of kind `kind`, given two of them: `u` is
/// corner `index_of_u` and `v` the corner after it.
fn place(kind: u8, u: Point, v: Point, index_of_u: usize) -> [Point; 3] {
    let mut vertices = [Point::default(); 3];
    let mut here = u;
    let mut delta = v.sub(u);
    for i in 0..3 {
        let edge = (index_of_u + i) % 3;
        vertices[edge] = here;
        here = here.add(delta);
        delta = delta.mul(triangle_post_edge(kind, edge));
    }
    vertices
}

/// How common each kind of triangle is, as two neighbouring Fibonacci
/// numbers.
fn relative_probability(c: u8) -> c_ulong {
    match c {
        b'A' | b'B' | b'X' | b'Y' => 63245986,
        b'C' | b'D' | b'U' | b'V' => 39088169,
        _ => 0,
    }
}

fn choose_random(possibilities: &[u8], rs: &mut RandomState) -> u8 {
    let limit: c_ulong = possibilities.iter().map(|&p| relative_probability(p)).sum();
    let mut value = rs.upto(limit);
    for &p in possibilities {
        let curr = relative_probability(p);
        if value < curr {
            return p;
        }
        value -= curr;
    }
    unreachable!("Probability overflow!");
}

fn starting_tiles(which: i32) -> &'static [u8] {
    if which == PENROSE_P2 {
        b"ABUV"
    } else {
        b"CDXY"
    }
}

/// The kinds of triangle one of this kind can be part of.
fn valid_parents(tile: u8) -> &'static [u8] {
    match tile {
        b'A' => b"ABV",
        b'B' => b"ABU",
        b'U' => b"AU",
        b'V' => b"BV",
        b'C' => b"CX",
        b'D' => b"DY",
        b'X' => b"DXY",
        b'Y' => b"CXY",
        _ => unreachable!("a triangle's letter"),
    }
}

/// The length of edge 0 of a triangle.
fn triangle_edge_0_length(c: u8) -> Point {
    const ONE: Point = Point { coeffs: [1, 0, 0, 0] };
    const PHI: Point = Point { coeffs: [1, 0, 1, -1] };
    const INVPHI: Point = Point { coeffs: [0, 0, 1, -1] };
    match c {
        b'A' | b'B' => INVPHI,
        b'U' | b'V' => ONE,
        b'C' | b'D' => INVPHI,
        _ => PHI,
    }
}

/// The edge of a triangle that its other half is across.
fn sibling_edge_index(c: u8) -> usize {
    match c {
        b'A' | b'U' => 2,
        b'B' | b'V' => 1,
        _ => 0,
    }
}

/// The random numbers a patch draws on when it needs another level
/// (see `spectre::Source`).
enum Source<'a> {
    Given(&'a mut RandomState),
    Fixed(Option<RandomState>),
}

impl Source<'_> {
    fn get(&mut self) -> &mut RandomState {
        match self {
            Source::Given(rs) => rs,
            Source::Fixed(rs) => rs.get_or_insert_with(|| RandomState::new(b"dummy")),
        }
    }
}

struct Context<'a> {
    rs: Source<'a>,
    /// Which corner of the first triangle is the origin.
    start_vertex: u32,
    /// Which way up the first triangle is, in tenths of a turn.
    orientation: i32,
    /// The coordinates of the first triangle, as far up as anything
    /// has yet needed.
    prototype: Vec<u8>,
}

impl Context<'_> {
    /// Makes `pc` know of at least `n` levels, making up new ones for
    /// the whole patch if need be.
    fn extend_coords(&mut self, pc: &mut Vec<u8>, n: usize) {
        while self.prototype.len() < n {
            let top = self.prototype[self.prototype.len() - 1];
            let parent = choose_random(valid_parents(top), self.rs.get());
            self.prototype.push(parent);
        }
        while pc.len() < n {
            pc.push(self.prototype[pc.len()]);
        }
    }

    /// Moves the triangle at level `depth` of `pc` to the one across
    /// its edge `edge`, and returns the edge of that one arrived by.
    fn step(&mut self, pc: &mut Vec<u8>, depth: usize, edge: u32) -> u32 {
        self.extend_coords(pc, depth + 2);
        let mut tr = transition(pc[depth + 1], pc[depth], edge);
        if let External(parent_edge, end) = tr {
            let parent_outedge = self.step(pc, depth + 1, parent_edge);
            tr = transition_in(pc[depth + 1], parent_outedge, end);
        }
        let Internal(new_child, new_edge) = tr else {
            panic!("triangles that do not go together");
        };
        pc[depth] = new_child;
        new_edge
    }

    fn initial(&self) -> Triangle {
        let kind = self.prototype[0];
        let edge0 = triangle_edge_0_length(kind).mul(Point::rot(self.orientation));
        let mut vertices = place(kind, Point::default(), edge0, 0);
        let negoffset = vertices[self.start_vertex as usize];
        for v in vertices.iter_mut() {
            *v = v.sub(negoffset);
        }
        Triangle { vertices, pc: self.prototype.clone(), reported: false }
    }

    fn adjacent(&mut self, src: &Triangle, src_edge: usize) -> Triangle {
        let mut pc = src.pc.clone();
        let dst_edge = self.step(&mut pc, 0, src_edge as u32);
        Triangle {
            vertices: place(
                pc[0],
                src.vertices[(src_edge + 1) % 3],
                src.vertices[src_edge],
                dst_edge as usize,
            ),
            pc,
            reported: false,
        }
    }

    /// Spreads from the first triangle over every triangle `inbounds`
    /// accepts, breadth first, and hands `tile` the four corners of
    /// each pair of triangles that are the two halves of a tile.
    fn generate(&mut self, inbounds: &dyn Fn(&Triangle) -> bool, tile: &mut dyn FnMut(&[Point; 4])) {
        // A triangle is known by its first two corners.
        let key = |t: &Triangle| -> [i32; 8] { core::array::from_fn(|i| t.vertices[i / 4].coeffs[i % 4]) };
        let mut placed: BTreeMap<[i32; 8], usize> = BTreeMap::new();
        // Every triangle placed, which is also the queue.
        let mut tris: Vec<Triangle> = Vec::new();

        let tri = self.initial();
        if !inbounds(&tri) {
            return;
        }
        placed.insert(key(&tri), 0);
        tris.push(tri);

        let mut head = 0;
        while head < tris.len() {
            let sibling_edge = sibling_edge_index(tris[head].pc[0]);
            for edge in 0..3 {
                let new_tri = self.adjacent(&tris[head], edge);
                if !inbounds(&new_tri) {
                    continue;
                }
                if let Some(&found) = placed.get(&key(&new_tri)) {
                    if edge == sibling_edge && !tris[head].reported && !tris[found].reported {
                        let new_sibling_edge = sibling_edge_index(tris[found].pc[0]);
                        tile(&[
                            tris[head].vertices[(sibling_edge + 1) % 3],
                            tris[head].vertices[(sibling_edge + 2) % 3],
                            tris[found].vertices[(new_sibling_edge + 1) % 3],
                            tris[found].vertices[(new_sibling_edge + 2) % 3],
                        ]);
                        tris[head].reported = true;
                        tris[found].reported = true;
                    }
                    continue;
                }
                placed.insert(key(&new_tri), tris.len());
                tris.push(new_tri);
            }
            head += 1;
        }
    }
}

/// The description of a patch.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PatchParams {
    /// Which corner of the first triangle is the origin.
    pub start_vertex: u32,
    /// Which way up the first triangle is, in tenths of a turn.
    pub orientation: i32,
    /// The first triangle's letter, then its parents'.
    pub coords: Vec<u8>,
}

pub fn tiling_params_invalid(params: &PatchParams, which: i32) -> Option<&'static CStr> {
    if params.coords.is_empty() {
        return Some(c"expected at least one coordinate");
    }
    for i in 0..params.coords.len() {
        if !valid_letter(params.coords[i], which) {
            return Some(c"invalid coordinate letter");
        }
        if i > 0 && !valid_parents(params.coords[i - 1]).contains(&params.coords[i]) {
            return Some(c"invalid pair of consecutive coordinates");
        }
    }
    None
}

/// The rectangle a patch must stay in, and how its coordinates are
/// moved to be handed out.
struct Bounds {
    xoff: i32,
    yoff: i32,
    xmin: i32,
    xmax: i32,
    ymin: i32,
    ymax: i32,
}

impl Bounds {
    fn new(w: i32, h: i32) -> Bounds {
        let (xoff, yoff) = (w / 2, h / 2);
        Bounds { xoff, yoff, xmin: -xoff, xmax: -xoff + w, ymin: yoff - h, ymax: yoff }
    }

    fn inbounds(&self, tri: &Triangle) -> bool {
        let whole = |c1: i32| Coord { c1, cr5: 0 };
        tri.vertices.iter().all(|v| {
            let (x, y) = (v.x(), v.y());
            x.cmp(whole(self.xmin)) >= 0
                && x.cmp(whole(self.xmax)) <= 0
                && y.cmp(whole(self.ymin)) >= 0
                && y.cmp(whole(self.ymax)) <= 0
        })
    }
}

/// Makes up a patch to fill `w` by `h`, and returns its description.
pub fn tiling_randomise(which: i32, w: i32, h: i32, rs: &mut RandomState) -> PatchParams {
    let bounds = Bounds::new(w, h);
    let first = choose_random(starting_tiles(which), rs);
    let start_vertex = rs.upto(3) as u32;
    let orientation = rs.upto(10) as i32;
    let mut ctx = Context { rs: Source::Given(rs), start_vertex, orientation, prototype: alloc::vec![first] };
    ctx.generate(&|tri| bounds.inbounds(tri), &mut |_| {});
    PatchParams { start_vertex, orientation, coords: ctx.prototype }
}

/// Makes the patch of a description again, telling `callback` of each
/// tile inside `w` by `h`: for each corner, x as a whole number and a
/// multiple of sqrt 5, then y the same.
pub fn tiling_generate(
    params: &PatchParams,
    w: i32,
    h: i32,
    callback: &mut dyn FnMut(&[i32; 4 * NVERTICES]),
) {
    let bounds = Bounds::new(w, h);
    let mut ctx = Context {
        rs: Source::Fixed(None),
        start_vertex: params.start_vertex,
        orientation: params.orientation,
        prototype: params.coords.clone(),
    };
    ctx.generate(&|tri| bounds.inbounds(tri), &mut |vertices| {
        let mut coords = [0; 4 * NVERTICES];
        for (i, v) in vertices.iter().enumerate() {
            let (x, y) = (v.x(), v.y());
            coords[4 * i] = x.c1 + bounds.xoff;
            coords[4 * i + 1] = x.cr5;
            coords[4 * i + 2] = y.c1 + bounds.yoff;
            coords[4 * i + 3] = y.cr5;
        }
        callback(&coords);
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::{c_char, c_int, c_uint, c_void};
    use std::format;

    #[repr(C)]
    struct CParams {
        start_vertex: c_uint,
        orientation: c_int,
        ncoords: usize,
        coords: *mut c_char,
    }

    extern "C" {
        fn penrose_valid_letter(c: c_char, which: c_int) -> bool;
        fn penrose_tiling_randomise(
            params: *mut CParams,
            which: c_int,
            w: c_int,
            h: c_int,
            rs: *mut RandomState,
        );
        fn penrose_tiling_params_invalid(params: *const CParams, which: c_int) -> *const c_char;
        fn penrose_tiling_generate(
            params: *const CParams,
            w: c_int,
            h: c_int,
            cb: extern "C" fn(*mut c_void, *const c_int),
            cbctx: *mut c_void,
        );
        fn free(p: *mut c_void);
    }

    fn c_randomise(which: i32, w: i32, h: i32, seed: &[u8]) -> (PatchParams, core::ffi::c_ulong) {
        let mut rs = RandomState::new(seed);
        unsafe {
            let mut ps: CParams = core::mem::zeroed();
            penrose_tiling_randomise(&mut ps, which, w, h, &mut rs);
            let coords = core::slice::from_raw_parts(ps.coords as *const u8, ps.ncoords).to_vec();
            free(ps.coords as *mut c_void);
            (
                PatchParams { start_vertex: ps.start_vertex, orientation: ps.orientation, coords },
                rs.upto(1 << 20),
            )
        }
    }

    fn with_c<T>(ps: &PatchParams, f: impl FnOnce(*const CParams) -> T) -> T {
        let mut coords = ps.coords.clone();
        let c = CParams {
            start_vertex: ps.start_vertex,
            orientation: ps.orientation,
            ncoords: coords.len(),
            coords: coords.as_mut_ptr() as *mut c_char,
        };
        f(&c)
    }

    extern "C" fn collect(ctx: *mut c_void, coords: *const c_int) {
        unsafe {
            let out = &mut *(ctx as *mut Vec<[i32; 16]>);
            out.push(*(coords as *const [i32; 16]));
        }
    }

    fn c_generate(ps: &PatchParams, w: i32, h: i32) -> Vec<[i32; 16]> {
        let mut out: Vec<[i32; 16]> = Vec::new();
        with_c(ps, |c| unsafe {
            penrose_tiling_generate(c, w, h, collect, &mut out as *mut Vec<[i32; 16]> as *mut c_void)
        });
        out
    }

    fn rust_generate(ps: &PatchParams, w: i32, h: i32) -> Vec<[i32; 16]> {
        let mut out = Vec::new();
        tiling_generate(ps, w, h, &mut |coords| out.push(*coords));
        out
    }

    #[test]
    fn letters_match_c() {
        for which in [PENROSE_P2, PENROSE_P3] {
            for c in 0..=255u8 {
                assert_eq!(
                    valid_letter(c, which),
                    unsafe { penrose_valid_letter(c as c_char, which) },
                    "{c}"
                );
            }
        }
    }

    #[test]
    fn patches_match_c() {
        let mut tiles = 0;
        for which in [PENROSE_P2, PENROSE_P3] {
            for (w, h) in [(1, 1), (6, 8), (10, 10), (25, 14), (40, 40), (33, 90), (120, 100)] {
                for seed in 0..6 {
                    let seed = format!("penrose{which}-{w}x{h}-{seed}");
                    let (c, next) = c_randomise(which, w, h, seed.as_bytes());
                    let mut rs = RandomState::new(seed.as_bytes());
                    let rust = tiling_randomise(which, w, h, &mut rs);
                    assert_eq!(rust, c, "{seed}");
                    assert_eq!(rs.upto(1 << 20), next, "{seed}");
                    assert_eq!(tiling_params_invalid(&rust, which), None);

                    let made = rust_generate(&rust, w, h);
                    assert!(made == c_generate(&rust, w, h), "{seed}");
                    tiles += made.len();

                    // The same description in a larger window, where
                    // the patch runs past what was made up for it.
                    let made = rust_generate(&rust, w + 30, h + 45);
                    assert!(made == c_generate(&rust, w + 30, h + 45), "{seed} larger");
                }
            }
        }
        assert!(tiles > 5000, "{tiles}");
    }

    #[test]
    fn descriptions_are_judged_as_c_judges_them() {
        let mut rs = RandomState::new(b"judge");
        let mut good = 0;
        for _ in 0..4000 {
            let which = rs.upto(2) as i32;
            let n = rs.upto(6) as usize;
            let letters: &[u8] = if which == PENROSE_P2 { b"ABUVABUVC" } else { b"CDXYCDXYA" };
            let ps = PatchParams {
                start_vertex: rs.upto(3) as u32,
                orientation: rs.upto(10) as i32,
                coords: (0..n).map(|_| letters[rs.upto(9) as usize]).collect(),
            };
            let c = with_c(&ps, |c| unsafe {
                let m = penrose_tiling_params_invalid(c, which);
                (!m.is_null()).then(|| CStr::from_ptr(m))
            });
            assert_eq!(tiling_params_invalid(&ps, which), c, "{ps:?}");
            if c.is_none() {
                good += 1;
                assert!(rust_generate(&ps, 30, 30) == c_generate(&ps, 30, 30), "{ps:?}");
            }
        }
        assert!(good > 100, "{good}");
    }
}
