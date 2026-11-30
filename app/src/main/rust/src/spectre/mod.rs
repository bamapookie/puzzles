//! The spectre tiling (`spectre.c`): an aperiodic tiling by one shape
//! with fourteen edges, never reflected.
//!
//! The tiling is described from the top down. Spectres are grouped into
//! hexagons of nine kinds (a G hexagon holds two spectres, the others
//! one), and seven or eight hexagons make up a larger hexagon of one of
//! the same nine kinds, and so on for ever. A spectre is known by its
//! coordinates: which spectre of its hexagon it is, which child that
//! hexagon is of its parent, and so on up. The tables say, for each
//! edge of a spectre or a hexagon, what lies across it: a sibling, or
//! an edge of the parent to cross first.
//!
//! Nothing is laid out from the top. A patch starts from one spectre
//! with coordinates as deep as they have been needed so far, and
//! spreads from tile to tile; when a step needs to know the next level
//! up, that level is made up at random (in the proportions the kinds
//! really come in) and remembered. The coordinates that got made up
//! are the description of the patch, from which it can be made again.

mod tables;

use crate::random::RandomState;
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};
use tables::*;

/// The corners of a spectre.
pub const NVERTICES: usize = 14;

/// The kinds of hexagon.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Hex {
    G,
    D,
    J,
    L,
    X,
    P,
    S,
    F,
    Y,
}

const LETTERS: &[u8; 9] = b"GDJLXPSFY";

pub fn valid_hex_letter(letter: u8) -> bool {
    LETTERS.contains(&letter)
}

fn hex_from_letter(letter: u8) -> u8 {
    LETTERS.iter().position(|&l| l == letter).expect("a hexagon's letter") as u8
}

const HEX_G: u8 = Hex::G as u8;

/// How many hexagons a hexagon of this kind expands to.
fn num_subhexes(h: u8) -> u32 {
    if h == HEX_G {
        7
    } else {
        8
    }
}

/// How many spectres a hexagon of this kind holds.
fn num_spectres(h: u8) -> u32 {
    if h == HEX_G {
        2
    } else {
        1
    }
}

/// What lies across an edge. If `internal`, child `hi` of the same
/// parent, entered by its edge `lo`. If not, the way leads out of the
/// parent by its edge `hi`, at place `lo` of those along that edge.
pub struct MapEntry {
    internal: bool,
    hi: u8,
    lo: u8,
}

/// Where the places along one edge of a parent start in its table of
/// ways in, and how many there are.
pub struct MapEdge {
    startindex: u8,
    len: u8,
}

/// One thing a hexagon may be within its parent: child `lo` of a
/// parent of kind `hi`, as likely as `prob` among the possibilities.
pub struct Possibility {
    hi: u8,
    lo: u8,
    prob: u32,
}

struct HexData {
    hexmap: &'static [MapEntry],
    hexin: &'static [MapEntry],
    specmap: &'static [MapEntry],
    specin: &'static [MapEntry],
    hexedges: &'static [MapEdge],
    specedges: &'static [MapEdge],
    subhexes: &'static [Hex],
    poss: &'static [Possibility],
}

macro_rules! hexdata {
    ($($map:ident $hexin:ident $specmap:ident $specin:ident $hexedges:ident $specedges:ident $sub:ident $poss:ident;)*) => {
        [$(HexData {
            hexmap: $map,
            hexin: $hexin,
            specmap: $specmap,
            specin: $specin,
            hexedges: $hexedges,
            specedges: $specedges,
            subhexes: $sub,
            poss: $poss,
        }),*]
    };
}

static HEXDATA: [HexData; 9] = hexdata! {
    HEXMAP_G HEXIN_G SPECMAP_G SPECIN_G HEXEDGES_G SPECEDGES_G SUBHEXES_G POSS_G;
    HEXMAP_D HEXIN_D SPECMAP_D SPECIN_D HEXEDGES_D SPECEDGES_D SUBHEXES_D POSS_D;
    HEXMAP_J HEXIN_J SPECMAP_J SPECIN_J HEXEDGES_J SPECEDGES_J SUBHEXES_J POSS_J;
    HEXMAP_L HEXIN_L SPECMAP_L SPECIN_L HEXEDGES_L SPECEDGES_L SUBHEXES_L POSS_L;
    HEXMAP_X HEXIN_X SPECMAP_X SPECIN_X HEXEDGES_X SPECEDGES_X SUBHEXES_X POSS_X;
    HEXMAP_P HEXIN_P SPECMAP_P SPECIN_P HEXEDGES_P SPECEDGES_P SUBHEXES_P POSS_P;
    HEXMAP_S HEXIN_S SPECMAP_S SPECIN_S HEXEDGES_S SPECEDGES_S SUBHEXES_S POSS_S;
    HEXMAP_F HEXIN_F SPECMAP_F SPECIN_F HEXEDGES_F SPECEDGES_F SUBHEXES_F POSS_F;
    HEXMAP_Y HEXIN_Y SPECMAP_Y SPECIN_Y HEXEDGES_Y SPECEDGES_Y SUBHEXES_Y POSS_Y;
};

fn choose_poss(rs: &mut RandomState, poss: &'static [Possibility]) -> &'static Possibility {
    let limit: c_ulong = poss.iter().map(|p| p.prob as c_ulong).sum();
    let mut value = rs.upto(limit);
    for p in &poss[..poss.len() - 1] {
        if value < p.prob as c_ulong {
            return p;
        }
        value -= p.prob as c_ulong;
    }
    let last = &poss[poss.len() - 1];
    assert!(value < last.prob as c_ulong);
    last
}

/// One level of a spectre's coordinates: a hexagon's kind, and which
/// child of its parent it is (-1 at the top, where that is not yet
/// known).
#[derive(Clone, Copy)]
struct HexCoord {
    index: i32,
    kind: u8,
}

/// Where a spectre is in the tiling.
#[derive(Clone)]
struct SpectreCoords {
    /// Which spectre of its hexagon.
    index: i32,
    /// The hexagons it is in, smallest first.
    c: Vec<HexCoord>,
    // A colouring of the hexagons in three colours, kept up as steps
    // are taken (nothing here uses it).
    hex_colour: u8,
    prev_hex_colour: u8,
    incoming_hex_edge: u8,
}

/// A point of the plane: a sum of whole multiples of 1, d, d^2 and
/// d^3, where d is a twelfth of a turn as a complex number.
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

    /// (d^4 = d^2 - 1.)
    fn mul_by_d(self) -> Point {
        let x = self.coeffs;
        Point { coeffs: [-x[3], x[0], x[1] + x[3], x[2]] }
    }

    fn mul(self, b: Point) -> Point {
        let a = self.coeffs;
        let mut r = Point { coeffs: core::array::from_fn(|j| a[j] * b.coeffs[3]) };
        for i in (0..3).rev() {
            r = r.mul_by_d();
            for j in 0..4 {
                r.coeffs[j] += a[j] * b.coeffs[i];
            }
        }
        r
    }

    /// d to the power `s`: a turn by `s` twelfths.
    fn rot(s: i32) -> Point {
        let mut r = Point { coeffs: [1, 0, 0, 0] };
        let mut dpower = Point { coeffs: [0, 1, 0, 0] };
        let mut s = s.rem_euclid(12);
        loop {
            if s & 1 != 0 {
                r = r.mul(dpower);
            }
            s >>= 1;
            if s == 0 {
                break;
            }
            dpower = dpower.mul(dpower);
        }
        r
    }

    fn x(self) -> Coord {
        Coord { c1: 2 * self.coeffs[0] + self.coeffs[2], cr3: self.coeffs[1] }
    }

    fn y(self) -> Coord {
        Coord { c1: 2 * self.coeffs[3] + self.coeffs[1], cr3: self.coeffs[2] }
    }
}

/// A real number c1 + cr3 sqrt 3: twice an x or y of a `Point`.
#[derive(Clone, Copy)]
struct Coord {
    c1: i32,
    cr3: i32,
}

impl Coord {
    fn sign(self) -> i32 {
        let (c1, cr3) = (self.c1 as i64, self.cr3 as i64);
        if c1 == 0 && cr3 == 0 {
            0
        } else if c1 >= 0 && cr3 >= 0 {
            1
        } else if c1 <= 0 && cr3 <= 0 {
            -1
        } else if c1 * c1 > 3 * cr3 * cr3 {
            // The signs differ, and the larger part wins.
            if c1 < 0 {
                -1
            } else {
                1
            }
        } else if cr3 < 0 {
            -1
        } else {
            1
        }
    }

    /// The sign of `self - b`.
    fn cmp(self, b: Coord) -> i32 {
        Coord { c1: self.c1 - b.c1, cr3: self.cr3 - b.cr3 }.sign()
    }
}

struct Spectre {
    vertices: [Point; NVERTICES],
    sc: SpectreCoords,
}

/// The corners of a spectre, given two of them next to each other: `u`
/// is corner `index_of_u` and `v` the corner after it.
fn spectre_place(u: Point, v: Point, index_of_u: usize) -> [Point; NVERTICES] {
    let mut vertices = [Point::default(); NVERTICES];
    let mut u = u;
    let mut disp = v.sub(u);
    for i in 0..NVERTICES {
        vertices[(i + index_of_u) % NVERTICES] = u;
        u = u.add(disp);
        disp = disp.mul(Point::rot(SPECTRE_ANGLES[(i + 1 + index_of_u) % NVERTICES]));
    }
    vertices
}

/// The random numbers a patch draws on when it needs another level.
enum Source<'a> {
    /// The caller's, when a new patch is being made up.
    Given(&'a mut RandomState),
    /// When a patch is made again from its description, and a step goes
    /// above what the description says: random numbers from a fixed
    /// seed, started when first wanted, so that the same description
    /// always gives the same patch.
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
    /// Corners 0 and 1 of the first spectre.
    start_vertices: [Point; 2],
    /// Which way up the first spectre is, in twelfths of a turn.
    orientation: i32,
    /// The coordinates of the first spectre, as far up as anything has
    /// yet needed.
    prototype: SpectreCoords,
}

fn start_vertices(orientation: i32) -> [Point; 2] {
    let minus_sqrt3 = Point::rot(5).add(Point::rot(-5));
    let basicedge = Point::rot(0).add(Point::rot(-3)).mul(Point::rot(orientation));
    let diagonal = basicedge.add(basicedge.mul(Point::rot(-3)));
    let start = diagonal.mul(minus_sqrt3);
    [start, start.add(basicedge)]
}

impl<'a> Context<'a> {
    fn new_random(rs: &'a mut RandomState) -> Context<'a> {
        let poss = choose_poss(rs, POSS_SPECTRE);
        let index = poss.lo as i32;
        let orientation = rs.upto(6) as i32 * 2 + index;
        Context {
            rs: Source::Given(rs),
            start_vertices: start_vertices(orientation),
            orientation,
            prototype: SpectreCoords {
                index,
                c: alloc::vec![HexCoord { index: -1, kind: poss.hi }],
                hex_colour: 0,
                prev_hex_colour: 0,
                incoming_hex_edge: 0,
            },
        }
    }

    fn from_params(ps: &PatchParams) -> Context<'static> {
        let n = ps.coords.len();
        let mut c: Vec<HexCoord> =
            ps.coords[1..].iter().map(|&i| HexCoord { index: i as i32, kind: 0 }).collect();
        c.push(HexCoord { index: -1, kind: hex_from_letter(ps.final_hex) });
        for i in (0..n - 1).rev() {
            c[i].kind = HEXDATA[c[i + 1].kind as usize].subhexes[c[i].index as usize] as u8;
        }
        Context {
            rs: Source::Fixed(None),
            start_vertices: start_vertices(ps.orientation),
            orientation: ps.orientation,
            prototype: SpectreCoords {
                index: ps.coords[0] as i32,
                c,
                hex_colour: 0,
                prev_hex_colour: 0,
                incoming_hex_edge: 0,
            },
        }
    }

    /// Makes `sc` know of at least `n` levels of hexagon, making up new
    /// ones for the whole patch if need be.
    fn extend_coords(&mut self, sc: &mut SpectreCoords, n: usize) {
        while self.prototype.c.len() < n {
            let top = self.prototype.c.len() - 1;
            let h = &HEXDATA[self.prototype.c[top].kind as usize];
            let poss = choose_poss(self.rs.get(), h.poss);
            self.prototype.c[top].index = poss.lo as i32;
            self.prototype.c.push(HexCoord { index: -1, kind: poss.hi });
        }
        while sc.c.len() < n {
            let top = sc.c.len() - 1;
            assert!(sc.c[top].index == -1);
            assert!(sc.c[top].kind == self.prototype.c[top].kind);
            sc.c[top].index = self.prototype.c[top].index;
            sc.c.push(HexCoord { index: -1, kind: self.prototype.c[top + 1].kind });
        }
    }

    /// Moves the hexagon at level `depth` of `sc` to the one across its
    /// edge `edge`, and returns the edge of that one arrived by.
    fn step_hex(&mut self, sc: &mut SpectreCoords, depth: usize, edge: u32) -> u32 {
        self.extend_coords(sc, depth + 2);
        assert!(0 <= sc.c[depth].index);
        assert!((sc.c[depth].index as u32) < num_subhexes(sc.c[depth].kind));
        assert!(edge < 6);

        let mut h = &HEXDATA[sc.c[depth + 1].kind as usize];
        let mut m = &h.hexmap[6 * sc.c[depth].index as usize + edge as usize];
        if !m.internal {
            // Out of the parent: step that, and come in by the edge it
            // was entered by, at the matching place counted from the
            // other end.
            let recedge = self.step_hex(sc, depth + 1, m.hi as u32);
            assert!(recedge < 6);
            h = &HEXDATA[sc.c[depth + 1].kind as usize];
            let me = &h.hexedges[recedge as usize];
            assert!(m.lo < me.len);
            m = &h.hexin[(me.startindex + me.len - 1 - m.lo) as usize];
            assert!(m.internal);
        }
        sc.c[depth].index = m.hi as i32;
        sc.c[depth].kind = h.subhexes[m.hi as usize] as u8;

        if depth == 0 {
            // The colour of the new hexagon: that of the one before
            // last if the way in and the way out were edges of the
            // same parity, and the third colour if not.
            let new_hex_colour = if (edge ^ sc.incoming_hex_edge as u32) & 1 == 0 {
                sc.prev_hex_colour
            } else {
                3 - sc.hex_colour - sc.prev_hex_colour
            };
            sc.prev_hex_colour = sc.hex_colour;
            sc.hex_colour = new_hex_colour;
            sc.incoming_hex_edge = m.lo;
        }
        m.lo as u32
    }

    /// Moves `sc` to the spectre across its edge `edge`, and returns
    /// the edge of that one arrived by.
    fn step(&mut self, sc: &mut SpectreCoords, edge: u32) -> u32 {
        assert!(0 <= sc.index);
        assert!((sc.index as u32) < num_spectres(sc.c[0].kind));
        assert!(edge < 14);

        let mut h = &HEXDATA[sc.c[0].kind as usize];
        let mut m = &h.specmap[14 * sc.index as usize + edge as usize];
        while !m.internal {
            let recedge = self.step_hex(sc, 0, m.hi as u32);
            assert!(recedge < 6);
            h = &HEXDATA[sc.c[0].kind as usize];
            let me = &h.specedges[recedge as usize];
            assert!(m.lo < me.len);
            m = &h.specin[(me.startindex + me.len - 1 - m.lo) as usize];
        }
        sc.index = m.hi as i32;
        m.lo as u32
    }

    fn initial(&self) -> Spectre {
        Spectre {
            vertices: spectre_place(self.start_vertices[0], self.start_vertices[1], 0),
            sc: self.prototype.clone(),
        }
    }

    fn adjacent(&mut self, src: &Spectre, src_edge: usize) -> Spectre {
        let mut sc = src.sc.clone();
        let dst_edge = self.step(&mut sc, src_edge as u32);
        Spectre {
            vertices: spectre_place(
                src.vertices[(src_edge + 1) % NVERTICES],
                src.vertices[src_edge],
                dst_edge as usize,
            ),
            sc,
        }
    }

    /// Spreads from the first spectre over every spectre `callback`
    /// accepts, breadth first.
    fn generate(&mut self, callback: &mut dyn FnMut(&Spectre) -> bool) {
        // A spectre is known by its first two corners.
        let key = |s: &Spectre| -> [i32; 8] { core::array::from_fn(|i| s.vertices[i / 4].coeffs[i % 4]) };
        let mut placed: BTreeSet<[i32; 8]> = BTreeSet::new();
        let mut queue: Vec<Spectre> = Vec::new();

        let spec = self.initial();
        placed.insert(key(&spec));
        if callback(&spec) {
            queue.push(spec);
        }

        let mut head = 0;
        while head < queue.len() {
            for edge in 0..NVERTICES {
                let new_spec = self.adjacent(&queue[head], edge);
                if placed.contains(&key(&new_spec)) {
                    continue;
                }
                if !callback(&new_spec) {
                    continue;
                }
                placed.insert(key(&new_spec));
                queue.push(new_spec);
            }
            head += 1;
        }
    }
}

/// The description of a patch.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PatchParams {
    /// Which way up the first spectre is, in twelfths of a turn.
    pub orientation: i32,
    /// The first spectre's coordinates: which spectre of its hexagon,
    /// then which child each hexagon is of the next.
    pub coords: Vec<u8>,
    /// The letter of the largest hexagon.
    pub final_hex: u8,
}

pub fn tiling_params_invalid(params: &PatchParams) -> Option<&'static CStr> {
    if params.coords.is_empty() {
        return Some(c"expected at least one numeric coordinate");
    }
    if !valid_hex_letter(params.final_hex) {
        return Some(c"invalid final hexagon type");
    }
    let mut h = hex_from_letter(params.final_hex);
    for i in (0..params.coords.len()).rev() {
        let limit = if i == 0 { num_spectres(h) } else { num_subhexes(h) };
        if params.coords[i] as u32 >= limit {
            return Some(c"coordinate out of range");
        }
        if i > 0 {
            h = HEXDATA[h as usize].subhexes[params.coords[i] as usize] as u8;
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

    /// The corners of a spectre for the caller, if all are inside:
    /// for each, x as a whole number and a multiple of sqrt 3, then y
    /// the same (with y turned to run downwards).
    fn output(&self, spec: &Spectre) -> Option<[i32; 4 * NVERTICES]> {
        let whole = |c1: i32| Coord { c1, cr3: 0 };
        let mut out = [0; 4 * NVERTICES];
        for (i, p) in spec.vertices.iter().enumerate() {
            let (x, y) = (p.x(), p.y());
            if x.cmp(whole(self.xmin)) < 0
                || x.cmp(whole(self.xmax)) > 0
                || y.cmp(whole(self.ymin)) < 0
                || y.cmp(whole(self.ymax)) > 0
            {
                return None;
            }
            out[4 * i] = self.xoff + x.c1;
            out[4 * i + 1] = x.cr3;
            out[4 * i + 2] = self.yoff - y.c1;
            out[4 * i + 3] = -y.cr3;
        }
        Some(out)
    }
}

/// Makes up a patch to fill `w` by `h`, and returns its description.
pub fn tiling_randomise(w: i32, h: i32, rs: &mut RandomState) -> PatchParams {
    let bounds = Bounds::new(w, h);
    let mut ctx = Context::new_random(rs);
    ctx.generate(&mut |spec| bounds.output(spec).is_some());

    let mut coords = Vec::with_capacity(ctx.prototype.c.len());
    coords.push(ctx.prototype.index as u8);
    let n = ctx.prototype.c.len();
    coords.extend(ctx.prototype.c[..n - 1].iter().map(|c| c.index as u8));
    PatchParams {
        orientation: ctx.orientation,
        coords,
        final_hex: LETTERS[ctx.prototype.c[n - 1].kind as usize],
    }
}

/// Makes the patch of a description again, telling `callback` of each
/// spectre inside `w` by `h` (see `Bounds::output`).
pub fn tiling_generate(
    params: &PatchParams,
    w: i32,
    h: i32,
    callback: &mut dyn FnMut(&[i32; 4 * NVERTICES]),
) {
    let bounds = Bounds::new(w, h);
    let mut ctx = Context::from_params(params);
    ctx.generate(&mut |spec| match bounds.output(spec) {
        Some(coords) => {
            callback(&coords);
            true
        }
        None => false,
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::{c_char, c_int, c_void};
    use std::format;

    #[repr(C)]
    struct CParams {
        orientation: c_int,
        ncoords: usize,
        coords: *mut u8,
        final_hex: c_char,
    }

    extern "C" {
        fn spectre_valid_hex_letter(c: c_char) -> bool;
        fn spectre_tiling_randomise(params: *mut CParams, w: c_int, h: c_int, rs: *mut RandomState);
        fn spectre_tiling_params_invalid(params: *const CParams) -> *const c_char;
        fn spectre_tiling_generate(
            params: *const CParams,
            w: c_int,
            h: c_int,
            cb: extern "C" fn(*mut c_void, *const c_int),
            cbctx: *mut c_void,
        );
        fn free(p: *mut c_void);
    }

    fn c_randomise(w: i32, h: i32, seed: &[u8]) -> (PatchParams, u64) {
        let mut rs = RandomState::new(seed);
        unsafe {
            let mut ps: CParams = core::mem::zeroed();
            spectre_tiling_randomise(&mut ps, w, h, &mut rs);
            let coords = core::slice::from_raw_parts(ps.coords, ps.ncoords).to_vec();
            free(ps.coords as *mut c_void);
            (
                PatchParams { orientation: ps.orientation, coords, final_hex: ps.final_hex as u8 },
                rs.upto(1 << 20),
            )
        }
    }

    fn with_c<T>(ps: &PatchParams, f: impl FnOnce(*const CParams) -> T) -> T {
        let mut coords = ps.coords.clone();
        let c = CParams {
            orientation: ps.orientation,
            ncoords: coords.len(),
            coords: coords.as_mut_ptr(),
            final_hex: ps.final_hex as c_char,
        };
        f(&c)
    }

    extern "C" fn collect(ctx: *mut c_void, coords: *const c_int) {
        unsafe {
            let out = &mut *(ctx as *mut Vec<[i32; 56]>);
            out.push(*(coords as *const [i32; 56]));
        }
    }

    fn c_generate(ps: &PatchParams, w: i32, h: i32) -> Vec<[i32; 56]> {
        let mut out: Vec<[i32; 56]> = Vec::new();
        with_c(ps, |c| unsafe {
            spectre_tiling_generate(c, w, h, collect, &mut out as *mut Vec<[i32; 56]> as *mut c_void)
        });
        out
    }

    fn rust_generate(ps: &PatchParams, w: i32, h: i32) -> Vec<[i32; 56]> {
        let mut out = Vec::new();
        tiling_generate(ps, w, h, &mut |coords| out.push(*coords));
        out
    }

    #[test]
    fn letters_match_c() {
        for c in 1..=255u8 {
            assert_eq!(valid_hex_letter(c), unsafe { spectre_valid_hex_letter(c as c_char) }, "{c}");
        }
    }

    #[test]
    fn patches_match_c() {
        let mut tiles = 0;
        for (w, h) in [(1, 1), (7, 7), (14, 21), (42, 42), (30, 70), (84, 84), (150, 120)] {
            for seed in 0..6 {
                let seed = format!("spectre{w}x{h}-{seed}");
                let (c, next) = c_randomise(w, h, seed.as_bytes());
                let mut rs = RandomState::new(seed.as_bytes());
                let rust = tiling_randomise(w, h, &mut rs);
                assert_eq!(rust, c, "{seed}");
                assert_eq!(rs.upto(1 << 20), next, "{seed}");
                assert_eq!(tiling_params_invalid(&rust), None);

                let made = rust_generate(&rust, w, h);
                assert!(made == c_generate(&rust, w, h), "{seed}");
                tiles += made.len();

                // The same description in a larger window, where the
                // patch runs past what was made up for it.
                let made = rust_generate(&rust, w + 40, h + 25);
                assert!(made == c_generate(&rust, w + 40, h + 25), "{seed} larger");
            }
        }
        assert!(tiles > 2000);
    }

    #[test]
    fn descriptions_are_judged_as_c_judges_them() {
        let mut rs = RandomState::new(b"judge");
        let mut good = 0;
        for _ in 0..3000 {
            let n = rs.upto(5) as usize;
            let ps = PatchParams {
                orientation: rs.upto(12) as i32,
                coords: (0..n).map(|_| rs.upto(9) as u8).collect(),
                final_hex: b"GDJLXPSFYAZ"[rs.upto(11) as usize],
            };
            let c = with_c(&ps, |c| unsafe {
                let m = spectre_tiling_params_invalid(c);
                (!m.is_null()).then(|| CStr::from_ptr(m))
            });
            assert_eq!(tiling_params_invalid(&ps), c, "{ps:?}");
            if c.is_none() {
                good += 1;
                assert!(rust_generate(&ps, 30, 30) == c_generate(&ps, 30, 30), "{ps:?}");
            }
        }
        assert!(good > 100, "{good}");
    }
}
