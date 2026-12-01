//! The hat tiling (`hat.c`): an aperiodic tiling by one shape, a
//! thirteen-sided "hat" made of eight kites, a few of them reflected.
//!
//! The kites are those of the grid made by cutting every hexagon of a
//! honeycomb into six, so the plane is covered by walking over that
//! grid of kites a kite at a time, and the question at each is which
//! hat it belongs to. That is answered from the top down, as for the
//! spectres (see `spectre`). Hats come in four kinds of group
//! ("metatiles" H, T, P and F, of four hats, one, two and two), and
//! each metatile expands to a cluster of metatiles of the same four
//! kinds. A kite is known by its coordinates: which kite of its hat,
//! which hat of its metatile, which child that metatile is of its
//! parent, and so on up. Stepping to a neighbouring kite changes the
//! coordinates by tables; the levels above are made up at random as
//! steps come to need them, and what got made up is the description of
//! the patch.
//!
//! The clusters overlap: a metatile at the edge of one cluster is also
//! in the next, so the same kite can have several sets of coordinates.
//! When a step cannot be taken within a cluster, the coordinates are
//! rewritten to another way of saying the same thing and tried again.

mod tables;

use crate::random::RandomState;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};
use tables::{CHILDREN, HATS_IN_METATILE, KITEMAP, METAMAP};

/// The corners a hat is given by (one of them in the middle of a
/// straight side).
pub const NVERTICES: usize = 14;

/// A point, in coordinates that make the kites' corners whole numbers:
/// along two axes 60 degrees apart.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Point {
    x: i32,
    y: i32,
}

fn pointscale(scale: i32, a: Point) -> Point {
    Point { x: scale * a.x, y: scale * a.y }
}

fn pointadd(a: Point, b: Point) -> Point {
    Point { x: a.x + b.x, y: a.y + b.y }
}

/// A kite: the centre of its hexagon, the two corners either side, and
/// the corner of the hexagon.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Kite {
    centre: Point,
    left: Point,
    right: Point,
    outer: Point,
}

impl Kite {
    /// The next kite round the centre, on the left.
    fn left(self) -> Kite {
        Kite {
            centre: self.centre,
            right: self.left,
            outer: pointadd(pointscale(2, self.left), pointscale(-1, self.outer)),
            left: pointadd(pointadd(self.centre, self.left), pointscale(-1, self.right)),
        }
    }

    fn right(self) -> Kite {
        Kite {
            centre: self.centre,
            left: self.right,
            outer: pointadd(pointscale(2, self.right), pointscale(-1, self.outer)),
            right: pointadd(pointadd(self.centre, self.right), pointscale(-1, self.left)),
        }
    }

    /// The kite across the outer left edge, in the next hexagon.
    fn forward_left(self) -> Kite {
        Kite {
            outer: self.outer,
            right: self.left,
            centre: pointadd(pointscale(2, self.left), pointscale(-1, self.centre)),
            left: pointadd(pointadd(self.right, self.left), pointscale(-1, self.centre)),
        }
    }

    fn forward_right(self) -> Kite {
        Kite {
            outer: self.outer,
            left: self.right,
            centre: pointadd(pointscale(2, self.right), pointscale(-1, self.centre)),
            right: pointadd(pointadd(self.left, self.right), pointscale(-1, self.centre)),
        }
    }

    fn step(self, step: KiteStep) -> Kite {
        match step {
            KiteStep::Left => self.left(),
            KiteStep::Right => self.right(),
            KiteStep::FLeft => self.forward_left(),
            KiteStep::FRight => self.forward_right(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KiteStep {
    Left,
    Right,
    /// Never taken by the walk over a patch, but one of the C's four.
    #[allow(dead_code)]
    FLeft,
    FRight,
}

/// How many kites back a walk may need to step from.
const KE_NKEEP: usize = 3;

/// A walk over every kite of a rectangle, each a step from one of the
/// last few.
struct KiteEnum {
    state: i32,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
    curr_index: usize,
    recent: [Kite; KE_NKEEP],
    /// The kite the current one was stepped to from, and by which step.
    last_index: usize,
    last_step: KiteStep,
}

impl KiteEnum {
    fn first(w: i32, h: i32) -> KiteEnum {
        let start = Kite {
            centre: Point { x: 0, y: 0 },
            left: Point { x: 0, y: 3 },
            right: Point { x: 3, y: 0 },
            outer: Point { x: 2, y: 2 },
        };
        KiteEnum {
            state: 1,
            x: 0,
            y: 0,
            w,
            h,
            curr_index: 0,
            recent: [start; KE_NKEEP],
            last_index: 0,
            last_step: KiteStep::Left,
        }
    }

    fn curr(&self) -> Kite {
        self.recent[self.curr_index]
    }

    fn next(&mut self) -> bool {
        use KiteStep::*;
        let lastbut1 = self.last_index;
        self.last_index = self.curr_index;
        self.curr_index = (self.curr_index + 1) % KE_NKEEP;

        match self.state {
            // Rightwards along a row, three kites of a hexagon at a time.
            1 => {
                self.last_step = FRight;
                self.state = 2;
            }
            2 => {
                if self.x + 1 >= self.w {
                    self.last_step = FRight;
                    self.state = 4;
                } else {
                    self.last_step = Right;
                    self.state = 3;
                    self.x += 1;
                }
            }
            3 => {
                self.last_step = Right;
                self.state = 1;
            }
            // Turning at the right-hand end.
            4 => {
                self.last_step = Left;
                self.state = 5;
            }
            5 => {
                self.last_step = Right;
                self.last_index = lastbut1;
                self.state = 6;
            }
            // Leftwards along the row above.
            6 => {
                if self.x <= 0 {
                    if self.y + 1 >= self.h {
                        self.state = 0;
                        return false;
                    }
                    self.last_step = Right;
                    self.state = 9;
                    self.y += 1;
                } else {
                    self.last_step = FRight;
                    self.state = 7;
                    self.x -= 1;
                }
            }
            7 => {
                self.last_step = Right;
                self.state = 8;
            }
            8 => {
                self.last_step = Right;
                self.state = 6;
            }
            // Rightwards along the next row.
            9 => {
                self.last_step = Right;
                self.state = 10;
            }
            10 => {
                self.last_step = Right;
                self.state = 11;
            }
            11 => {
                if self.x + 1 >= self.w {
                    self.last_step = FRight;
                    self.last_index = lastbut1;
                    self.state = 12;
                } else {
                    self.last_step = FRight;
                    self.state = 9;
                    self.x += 1;
                }
            }
            // And leftwards again.
            12 => {
                self.last_step = FRight;
                self.state = 13;
            }
            13 => {
                if self.x <= 0 {
                    if self.y + 1 >= self.h {
                        self.state = 0;
                        return false;
                    }
                    self.last_step = Left;
                    self.state = 1;
                    self.y += 1;
                } else {
                    self.last_step = Right;
                    self.state = 14;
                    self.x -= 1;
                }
            }
            14 => {
                self.last_step = Right;
                self.state = 12;
            }
            _ => return false,
        }

        self.recent[self.curr_index] = self.recent[self.last_index].step(self.last_step);
        true
    }
}

// The types of thing a level of coordinates can be: the four metatiles,
// and below them a hat and a kite.
const TT_H: u8 = 0;
const TT_T: u8 = 1;
const TT_P: u8 = 2;
const TT_F: u8 = 3;
const TT_KITE: u8 = 4;
const TT_HAT: u8 = 5;

const TILECHARS: &[u8; 4] = b"HTPF";

/// The kites of a hat.
const HAT_KITES: c_ulong = 8;
/// The most metatiles a metatile expands to.
const MT_MAXEXPAND: usize = 13;

fn kitemap_index(step: KiteStep, kite: u32, hat: u32, meta: u32) -> usize {
    step as usize + 4 * (kite as usize + 8 * (hat as usize + 4 * meta as usize))
}

fn metamap_index(meta: u32, meta2: u32) -> usize {
    meta2 as usize * MT_MAXEXPAND + meta as usize
}

/// One level of a kite's coordinates: what kind of thing, and which
/// child of the next level up it is (-1 at the top, where that is not
/// yet known).
#[derive(Clone, Copy)]
struct HatCoord {
    index: i32,
    kind: u8,
}

type HatCoords = Vec<HatCoord>;

/// A thing a metatile may be within its parent (or a hat within its
/// metatile): child `index` of a parent of type `kind`, as likely as
/// `probability` among the possibilities.
struct PossibleParent {
    kind: u8,
    index: u32,
    probability: c_ulong,
}

const fn pp(kind: u8, index: u32, probability: c_ulong) -> PossibleParent {
    PossibleParent { kind, index, probability }
}

// How common each type of metatile is.
const PROB_H: c_ulong = 10000000;
const PROB_T: c_ulong = 1458980;
const PROB_P: c_ulong = 7082039;
const PROB_F: c_ulong = 11458980;

const PARENTS_H: &[PossibleParent] = &[
    pp(TT_H, 0, PROB_H),
    pp(TT_H, 1, PROB_H),
    pp(TT_H, 2, PROB_H),
    pp(TT_T, 0, PROB_T),
    pp(TT_P, 0, PROB_P),
    pp(TT_P, 1, PROB_P),
    pp(TT_F, 0, PROB_F),
    pp(TT_F, 1, PROB_F),
];
const PARENTS_T: &[PossibleParent] = &[pp(TT_H, 3, PROB_H)];
const PARENTS_P: &[PossibleParent] = &[
    pp(TT_H, 4, PROB_H),
    pp(TT_H, 5, PROB_H),
    pp(TT_H, 6, PROB_H),
    pp(TT_P, 4, PROB_P),
    pp(TT_F, 3, PROB_F),
];
const PARENTS_F: &[PossibleParent] = &[
    pp(TT_H, 8, PROB_H),
    pp(TT_H, 9, PROB_H),
    pp(TT_H, 12, PROB_H),
    pp(TT_P, 5, PROB_P),
    pp(TT_P, 10, PROB_P),
    pp(TT_F, 6, PROB_F),
    pp(TT_F, 8, PROB_F),
    pp(TT_F, 10, PROB_F),
];
const POSSIBLE_PARENTS: [&[PossibleParent]; 4] = [PARENTS_H, PARENTS_T, PARENTS_P, PARENTS_F];

/// The hats a patch can start from, by metatile and place in it. (The
/// one in a T has the weight of a P, in the C as here.)
const STARTING_HATS: &[PossibleParent] = &[
    pp(TT_H, 0, PROB_H),
    pp(TT_H, 1, PROB_H),
    pp(TT_H, 2, PROB_H),
    pp(TT_H, 3, PROB_H),
    pp(TT_T, 0, PROB_P),
    pp(TT_P, 0, PROB_P),
    pp(TT_P, 1, PROB_P),
    pp(TT_F, 0, PROB_F),
    pp(TT_F, 1, PROB_F),
];

fn choose_mpp(rs: &mut RandomState, parents: &'static [PossibleParent]) -> &'static PossibleParent {
    let limit: c_ulong = parents.iter().map(|p| p.probability).sum();
    let mut value = rs.upto(limit);
    for p in &parents[..parents.len() - 1] {
        if value < p.probability {
            return p;
        }
        value -= p.probability;
    }
    let last = &parents[parents.len() - 1];
    assert!(value < last.probability);
    last
}

fn metatile_char_to_enum(metatile: u8) -> Option<u8> {
    TILECHARS.iter().position(|&c| c == metatile).map(|i| i as u8)
}

struct Context<'a> {
    /// Where new levels come from when a patch is being made up. When
    /// one is made again from its description and runs above what the
    /// description says, there is none, and the first possibility is
    /// taken each time.
    rs: Option<&'a mut RandomState>,
    /// The coordinates of the first kite, as far up as anything has
    /// yet needed.
    prototype: HatCoords,
}

impl<'a> Context<'a> {
    fn new_random(rs: &'a mut RandomState) -> Context<'a> {
        let starting_hat = choose_mpp(rs, STARTING_HATS);
        let kite = rs.upto(HAT_KITES) as i32;
        Context {
            rs: Some(rs),
            prototype: alloc::vec![
                HatCoord { index: kite, kind: TT_KITE },
                HatCoord { index: starting_hat.index as i32, kind: TT_HAT },
                HatCoord { index: -1, kind: starting_hat.kind },
            ],
        }
    }

    fn from_params(hp: &PatchParams) -> Context<'static> {
        let n = hp.coords.len();
        assert!(n >= 3);
        let mut c: HatCoords = hp.coords.iter().map(|&i| HatCoord { index: i as i32, kind: 0 }).collect();
        c.push(HatCoord {
            index: -1,
            kind: metatile_char_to_enum(hp.final_metatile).expect("a metatile's letter"),
        });
        c[0].kind = TT_KITE;
        c[1].kind = TT_HAT;
        for i in (2..n).rev() {
            let metatile = c[i + 1].kind as usize;
            assert!((hp.coords[i] as usize) < CHILDREN[metatile].len());
            c[i].kind = CHILDREN[metatile][hp.coords[i] as usize];
        }
        assert!(hp.coords[0] < 8);
        Context { rs: None, prototype: c }
    }

    /// Makes `hc` know of at least `n` levels, making up new ones for
    /// the whole patch if need be.
    fn extend_coords(&mut self, hc: &mut HatCoords, n: usize) {
        while self.prototype.len() < n {
            let top = self.prototype.len() - 1;
            let kind = self.prototype[top].kind as usize;
            assert!(self.prototype[top].index == -1);
            let parent = match self.rs.as_deref_mut() {
                Some(rs) => choose_mpp(rs, POSSIBLE_PARENTS[kind]),
                None => &POSSIBLE_PARENTS[kind][0],
            };
            self.prototype[top].index = parent.index as i32;
            self.prototype.push(HatCoord { index: -1, kind: parent.kind });
        }
        while hc.len() < n {
            let top = hc.len() - 1;
            assert!(hc[top].index == -1);
            assert!(hc[top].kind == self.prototype[top].kind);
            hc[top].index = self.prototype[top].index;
            hc.push(HatCoord { index: -1, kind: self.prototype[top + 1].kind });
        }
    }

    /// The step within one cluster of metatiles, if it stays in it.
    fn try_step_kitemap(&mut self, hc_in: &mut HatCoords, step: KiteStep) -> Option<HatCoords> {
        self.extend_coords(hc_in, 4);
        let (kite, hat, meta) = (hc_in[0].index as u32, hc_in[1].index as u32, hc_in[2].index as u32);
        let meta2type = hc_in[3].kind as usize;
        let ke = KITEMAP[meta2type][kitemap_index(step, kite, hat, meta)];
        if ke[0] < 0 {
            return None;
        }
        let mut hc_out = hc_in.clone();
        hc_out[2] = HatCoord { index: ke[2] as i32, kind: CHILDREN[meta2type][ke[2] as usize] };
        hc_out[1] = HatCoord { index: ke[1] as i32, kind: TT_HAT };
        hc_out[0] = HatCoord { index: ke[0] as i32, kind: TT_KITE };
        Some(hc_out)
    }

    /// The step, trying every way of saying which child of which child
    /// the metatile at level `depth` is within the one two levels up.
    fn try_step_metamap(&mut self, hc_in: &mut HatCoords, step: KiteStep, depth: usize) -> Option<HatCoords> {
        self.extend_coords(hc_in, depth + 3);
        let meta_orig = hc_in[depth].index;
        let meta2_orig = hc_in[depth + 1].index;
        let meta3type = hc_in[depth + 2].kind as usize;
        let (mut meta, mut meta2) = (meta_orig as u32, meta2_orig as u32);
        let mut hc_tmp: Option<HatCoords> = None;

        loop {
            let hc_curr: &mut HatCoords = match hc_tmp.as_mut() {
                Some(tmp) => tmp,
                None => &mut *hc_in,
            };
            let hc_out = if depth > 2 {
                self.try_step_metamap(hc_curr, step, depth - 1)
            } else {
                self.try_step_kitemap(hc_curr, step)
            };
            if hc_out.is_some() {
                return hc_out;
            }

            let me = METAMAP[meta3type][metamap_index(meta, meta2)];
            assert!(me[0] != -1);
            if me[0] as i32 == meta_orig && me[1] as i32 == meta2_orig {
                // Back where we started.
                return None;
            }
            meta = me[0] as u32;
            meta2 = me[1] as u32;

            let tmp = hc_tmp.get_or_insert_with(|| hc_in.clone());
            tmp[depth + 1] = HatCoord { index: meta2 as i32, kind: CHILDREN[meta3type][meta2 as usize] };
            tmp[depth] =
                HatCoord { index: meta as i32, kind: CHILDREN[tmp[depth + 1].kind as usize][meta as usize] };
        }
    }

    /// The coordinates of the kite a step away from the kite at
    /// `hc_in` (which may be made to know more levels on the way).
    fn step(&mut self, hc_in: &mut HatCoords, step: KiteStep) -> HatCoords {
        if let Some(out) = self.try_step_kitemap(hc_in, step) {
            return out;
        }
        let mut depth = 2;
        loop {
            if let Some(out) = self.try_step_metamap(hc_in, step, depth) {
                return out;
            }
            depth += 1;
        }
    }

    /// Walks over the kites of `w` by `h`, working out the coordinates
    /// of each, and tells `visit` of each kite and its coordinates.
    fn walk(&mut self, w: i32, h: i32, visit: &mut dyn FnMut(Kite, &HatCoords)) {
        let mut s = KiteEnum::first(w, h);
        let mut coords: [HatCoords; KE_NKEEP] = Default::default();
        coords[s.curr_index] = self.prototype.clone();
        visit(s.curr(), &coords[s.curr_index]);
        while s.next() {
            let mut from = core::mem::take(&mut coords[s.last_index]);
            let stepped = self.step(&mut from, s.last_step);
            coords[s.last_index] = from;
            coords[s.curr_index] = stepped;
            visit(s.curr(), &coords[s.curr_index]);
        }
    }
}

/// The description of a patch.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PatchParams {
    /// The first kite's coordinates: which kite of its hat, which hat
    /// of its metatile, then which child each metatile is of the next.
    pub coords: Vec<u8>,
    /// The letter of the largest metatile.
    pub final_metatile: u8,
}

/// Makes up a patch to fill `w` by `h`, and returns its description.
pub fn tiling_randomise(w: i32, h: i32, rs: &mut RandomState) -> PatchParams {
    let mut ctx = Context::new_random(rs);
    ctx.walk(w, h, &mut |_, _| {});
    let n = ctx.prototype.len() - 1;
    PatchParams {
        coords: ctx.prototype[..n].iter().map(|c| c.index as u8).collect(),
        final_metatile: TILECHARS[ctx.prototype[n].kind as usize],
    }
}

pub fn tiling_params_invalid(hp: &PatchParams) -> Option<&'static CStr> {
    if hp.coords.len() < 3 {
        return Some(c"Grid parameters require at least three coordinates");
    }
    let Some(mut metatile) = metatile_char_to_enum(hp.final_metatile) else {
        return Some(c"Grid parameters contain an invalid final metatile");
    };
    if hp.coords[0] >= 8 {
        return Some(c"Grid parameters contain an invalid kite index");
    }
    for i in (2..hp.coords.len()).rev() {
        let children = CHILDREN[metatile as usize];
        if hp.coords[i] as usize >= children.len() {
            return Some(c"Grid parameters contain an invalid metatile index");
        }
        metatile = children[hp.coords[i] as usize];
    }
    if hp.coords[1] as u32 >= HATS_IN_METATILE[metatile as usize] {
        return Some(c"Grid parameters contain an invalid hat index");
    }
    None
}

/// If `kite` is the first kite of its hat, and the hat lies inside `w`
/// by `h`, the corners of the hat, clockwise, as x and y in units a
/// caller can scale to make the hexagons regular.
fn hat_outline(w: i32, h: i32, mut kite: Kite, hc: &HatCoords) -> Option<[i32; 2 * NVERTICES]> {
    if hc[0].index != 0 {
        return None;
    }

    // One hat of the four in an H is a mirror image of the rest.
    let reversed = hc[2].kind == TT_H && hc[1].index == 3;
    if reversed {
        core::mem::swap(&mut kite.left, &mut kite.right);
    }

    // Round the hat from kite to kite, picking up corners.
    let mut vertices = [Point::default(); NVERTICES];
    vertices[0] = kite.centre;
    vertices[1] = kite.right;
    vertices[2] = kite.outer;
    vertices[3] = kite.left;
    kite = kite.left();
    kite = kite.forward_right();
    vertices[4] = kite.centre;
    kite = kite.right();
    vertices[5] = kite.right;
    vertices[6] = kite.outer;
    kite = kite.forward_left();
    vertices[7] = kite.left;
    vertices[8] = kite.centre;
    kite = kite.right();
    kite = kite.right();
    kite = kite.right();
    vertices[9] = kite.right;
    vertices[10] = kite.outer;
    vertices[11] = kite.left;
    kite = kite.left();
    vertices[12] = kite.outer;
    vertices[13] = kite.left;

    if reversed {
        vertices.reverse();
    }

    let mut coords = [0; 2 * NVERTICES];
    for (i, v) in vertices.iter().enumerate() {
        let (x, y) = ((v.x * 2 + v.y) / 3, v.y);
        if x < 0 || x > 4 * w || y < 0 || y > 6 * h {
            // Sticks out of the rectangle.
            return None;
        }
        coords[2 * i] = x;
        coords[2 * i + 1] = y;
    }
    Some(coords)
}

/// Makes the patch of a description again, telling `callback` of each
/// hat inside `w` by `h` (see `hat_outline`).
pub fn tiling_generate(hp: &PatchParams, w: i32, h: i32, callback: &mut dyn FnMut(&[i32; 2 * NVERTICES])) {
    let mut ctx = Context::from_params(hp);
    ctx.walk(w, h, &mut |kite, hc| {
        if let Some(coords) = hat_outline(w, h, kite, hc) {
            callback(&coords);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::{c_char, c_int, c_void};
    use std::format;

    #[repr(C)]
    struct CParams {
        ncoords: usize,
        coords: *mut u8,
        final_metatile: c_char,
    }

    extern "C" {
        fn hat_tiling_randomise(params: *mut CParams, w: c_int, h: c_int, rs: *mut RandomState);
        fn hat_tiling_params_invalid(params: *const CParams) -> *const c_char;
        fn hat_tiling_generate(
            params: *const CParams,
            w: c_int,
            h: c_int,
            cb: extern "C" fn(*mut c_void, usize, *mut c_int),
            cbctx: *mut c_void,
        );
        fn free(p: *mut c_void);
    }

    fn c_randomise(w: i32, h: i32, seed: &[u8]) -> (PatchParams, core::ffi::c_ulong) {
        let mut rs = RandomState::new(seed);
        unsafe {
            let mut hp: CParams = core::mem::zeroed();
            hat_tiling_randomise(&mut hp, w, h, &mut rs);
            let coords = core::slice::from_raw_parts(hp.coords, hp.ncoords).to_vec();
            free(hp.coords as *mut c_void);
            (PatchParams { coords, final_metatile: hp.final_metatile as u8 }, rs.upto(1 << 20))
        }
    }

    fn with_c<T>(hp: &PatchParams, f: impl FnOnce(*const CParams) -> T) -> T {
        let mut coords = hp.coords.clone();
        let c = CParams {
            ncoords: coords.len(),
            coords: coords.as_mut_ptr(),
            final_metatile: hp.final_metatile as c_char,
        };
        f(&c)
    }

    extern "C" fn collect(ctx: *mut c_void, nvertices: usize, coords: *mut c_int) {
        unsafe {
            assert_eq!(nvertices, NVERTICES);
            let out = &mut *(ctx as *mut Vec<[i32; 28]>);
            out.push(*(coords as *const [i32; 28]));
        }
    }

    fn c_generate(hp: &PatchParams, w: i32, h: i32) -> Vec<[i32; 28]> {
        let mut out: Vec<[i32; 28]> = Vec::new();
        with_c(hp, |c| unsafe {
            hat_tiling_generate(c, w, h, collect, &mut out as *mut Vec<[i32; 28]> as *mut c_void)
        });
        out
    }

    fn rust_generate(hp: &PatchParams, w: i32, h: i32) -> Vec<[i32; 28]> {
        let mut out = Vec::new();
        tiling_generate(hp, w, h, &mut |coords| out.push(*coords));
        out
    }

    #[test]
    fn patches_match_c() {
        let mut tiles = 0;
        for (w, h) in [(1, 1), (2, 5), (6, 6), (10, 7), (9, 20), (25, 25), (60, 40)] {
            for seed in 0..6 {
                let seed = format!("hat{w}x{h}-{seed}");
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
                let made = rust_generate(&rust, w + 9, h + 14);
                assert!(made == c_generate(&rust, w + 9, h + 14), "{seed} larger");
            }
        }
        assert!(tiles > 3000, "{tiles}");
    }

    #[test]
    fn descriptions_are_judged_as_c_judges_them() {
        let mut rs = RandomState::new(b"judge");
        let mut good = 0;
        for _ in 0..4000 {
            let n = rs.upto(7) as usize;
            let hp = PatchParams {
                coords: (0..n)
                    .map(|i| if rs.upto(30) == 0 { 200 } else { rs.upto(if i < 2 { 5 } else { 12 }) as u8 })
                    .collect(),
                final_metatile: b"HTPFHTPFX"[rs.upto(9) as usize],
            };
            let c = with_c(&hp, |c| unsafe {
                let m = hat_tiling_params_invalid(c);
                (!m.is_null()).then(|| CStr::from_ptr(m))
            });
            assert_eq!(tiling_params_invalid(&hp), c, "{hp:?}");
            if c.is_none() {
                good += 1;
                assert!(rust_generate(&hp, 12, 9) == c_generate(&hp, 12, 9), "{hp:?}");
            }
        }
        assert!(good > 100, "{good}");
    }
}
