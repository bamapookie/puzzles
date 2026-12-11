//! Light Up: place lights in the white squares so that every one is lit,
//! no light shines on another, and each numbered black square has that
//! many lights beside it. A port of `lightup.c`.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_BLACK: i32 = 2;
const COL_LIGHT: i32 = 3;
const COL_LIT: i32 = 4;
const COL_ERROR: i32 = 5;
const COL_CURSOR: i32 = 6;
const NCOLOURS: usize = 7;

const SYMM_NONE: i32 = 0;
const SYMM_REF2: i32 = 1;
const SYMM_ROT2: i32 = 2;
const SYMM_REF4: i32 = 3;
const SYMM_ROT4: i32 = 4;
const SYMM_MAX: i32 = 5;

/// The hardest difficulty (so there are three: 0, 1 and 2).
const DIFFCOUNT: i32 = 2;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    /// Percentage of black squares.
    blackpc: i32,
    symm: i32,
    difficulty: i32,
}

const fn preset(w: i32, symm: i32, difficulty: i32) -> Params {
    Params { w, h: w, blackpc: 20, symm, difficulty }
}

const PRESETS: [Params; 9] = [
    preset(7, SYMM_REF4, 0),
    preset(7, SYMM_REF4, 1),
    preset(7, SYMM_REF4, 2),
    preset(10, SYMM_ROT2, 0),
    preset(10, SYMM_ROT2, 1),
    preset(10, SYMM_ROT2, 2),
    preset(14, SYMM_ROT2, 0),
    preset(14, SYMM_ROT2, 1),
    preset(14, SYMM_ROT2, 2),
];

const F_BLACK: u32 = 1;
// Black squares only.
/// It has a number.
const F_NUMBERED: u32 = 2;
/// The solver needed this number.
const F_NUMBERUSED: u32 = 4;
// White squares only.
/// There cannot be a light here.
const F_IMPOSSIBLE: u32 = 8;
const F_LIGHT: u32 = 16;

const F_MARK: u32 = 32;

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    nlights: i32,
    /// For a black square, its number if it has one; for a white square,
    /// how many lights shine on it.
    lights: Vec<i32>,
    flags: Vec<u32>,
    completed: bool,
    used_solve: bool,
}

/// The squares a light at one square would light: the run of white
/// squares along its row and the run along its column.
#[derive(Clone, Copy)]
struct Lit {
    ox: i32,
    oy: i32,
    minx: i32,
    maxx: i32,
    miny: i32,
    maxy: i32,
    include_origin: bool,
}

impl Lit {
    /// The row from left to right without the origin, then the column
    /// from the top, with the origin if it is wanted.
    fn squares(self) -> impl Iterator<Item = (i32, i32)> {
        let row = (self.minx..=self.maxx).filter(move |&x| x != self.ox).map(move |x| (x, self.oy));
        let col = (self.miny..=self.maxy)
            .filter(move |&y| self.include_origin || y != self.oy)
            .map(move |y| (self.ox, y));
        row.chain(col)
    }
}

/// The squares beside one square: left, right, above, below.
#[derive(Clone, Copy, Default)]
struct Surrounds {
    points: [(i32, i32); 4],
    marked: [bool; 4],
    npoints: usize,
}

impl Surrounds {
    fn push(&mut self, x: i32, y: i32) {
        self.points[self.npoints] = (x, y);
        self.npoints += 1;
    }

    fn iter(&self) -> impl Iterator<Item = (i32, i32)> + '_ {
        self.points[..self.npoints].iter().copied()
    }
}

/// A set of squares at least one of which must hold a light, with a
/// count or a mark for each.
type SetScratch = Vec<(i32, i32, i32)>;
/// Lists of squares for working out what a set rules out.
type Bufs = [Vec<(i32, i32)>; 3];

const F_SOLVE_FORCEUNIQUE: u32 = 1;
const F_SOLVE_DISCOUNTSETS: u32 = 2;
const F_SOLVE_ALLOWRECURSE: u32 = 4;

fn flags_from_difficulty(difficulty: i32) -> u32 {
    let mut sflags = F_SOLVE_FORCEUNIQUE;
    assert!(difficulty <= DIFFCOUNT);
    if difficulty >= 1 {
        sflags |= F_SOLVE_DISCOUNTSETS;
    }
    if difficulty >= 2 {
        sflags |= F_SOLVE_ALLOWRECURSE;
    }
    sflags
}

const MAXRECURSE: i32 = 5;

fn could_place_light(flags: u32, lights: i32) -> bool {
    flags & (F_BLACK | F_IMPOSSIBLE) == 0 && lights <= 0
}

impl State {
    fn new(params: &Params) -> State {
        let wh = (params.w * params.h) as usize;
        State {
            w: params.w,
            h: params.h,
            nlights: 0,
            lights: vec![0; wh],
            flags: vec![0; wh],
            completed: false,
            used_solve: false,
        }
    }

    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.w + x) as usize
    }

    fn surrounds(&self, ox: i32, oy: i32) -> Surrounds {
        assert!(ox >= 0 && ox < self.w && oy >= 0 && oy < self.h);
        let mut s = Surrounds::default();
        if ox > 0 {
            s.push(ox - 1, oy);
        }
        if ox < self.w - 1 {
            s.push(ox + 1, oy);
        }
        if oy > 0 {
            s.push(ox, oy - 1);
        }
        if oy < self.h - 1 {
            s.push(ox, oy + 1);
        }
        s
    }

    /// The number of lights in the squares beside one.
    fn lights_beside(&self, x: i32, y: i32) -> i32 {
        let s = self.surrounds(x, y);
        s.iter().filter(|&(px, py)| self.flags[self.at(px, py)] & F_LIGHT != 0).count() as i32
    }

    // ---- Tests for a finished game ----

    /// Whether every white square is lit.
    fn grid_lit(&self) -> bool {
        self.flags.iter().zip(&self.lights).all(|(&f, &l)| f & F_BLACK != 0 || l != 0)
    }

    /// Whether any light shines on another.
    fn grid_overlap(&self) -> bool {
        self.flags.iter().zip(&self.lights).any(|(&f, &l)| f & F_LIGHT != 0 && l > 1)
    }

    /// Whether a number is certainly wrong: it has too many lights
    /// round it, or would have too few even with a light in every
    /// square beside it that could still take one.
    fn number_wrong(&self, x: i32, y: i32) -> bool {
        let lights = self.lights[self.at(x, y)];
        assert!(self.flags[self.at(x, y)] & F_NUMBERED != 0);

        let (mut n, mut empty) = (0, 0);
        for (px, py) in self.surrounds(x, y).iter() {
            let i = self.at(px, py);
            if self.flags[i] & F_LIGHT != 0 {
                n += 1;
                continue;
            }
            if self.flags[i] & (F_BLACK | F_IMPOSSIBLE) != 0 || self.lights[i] != 0 {
                continue;
            }
            empty += 1;
        }
        n > lights || n + empty < lights
    }

    fn number_correct(&self, x: i32, y: i32) -> bool {
        let lights = self.lights[self.at(x, y)];
        assert!(self.flags[self.at(x, y)] & F_NUMBERED != 0);
        self.lights_beside(x, y) == lights
    }

    /// Whether every number has the right count of lights round it.
    fn grid_addsup(&self) -> bool {
        for x in 0..self.w {
            for y in 0..self.h {
                if self.flags[self.at(x, y)] & F_NUMBERED != 0 && !self.number_correct(x, y) {
                    return false;
                }
            }
        }
        true
    }

    fn grid_correct(&self) -> bool {
        self.grid_lit() && !self.grid_overlap() && self.grid_addsup()
    }

    // ---- Setting up a board: black squares, lights, numbers ----

    fn clean_board(&mut self, leave_blacks: bool) {
        for f in self.flags.iter_mut() {
            *f &= if leave_blacks { F_BLACK } else { 0 };
        }
        self.lights.fill(0);
        self.nlights = 0;
    }

    fn set_blacks(&mut self, params: &Params, rs: &mut RandomState) {
        let (w, h) = (self.w, self.h);
        let wodd = w % 2;
        let hodd = h % 2;

        let (degree, rotate): (usize, bool) = match params.symm {
            SYMM_NONE => (1, false),
            SYMM_ROT2 => (2, true),
            SYMM_REF2 => (2, false),
            SYMM_ROT4 => (4, true),
            SYMM_REF4 => (4, false),
            _ => panic!("Unknown symmetry type"),
        };
        assert!(!(params.symm == SYMM_ROT4 && h != w), "4-fold symmetry unavailable without square grid");

        // The part of the grid to fill at random; the rest copies it.
        let (rw, rh) = if degree == 4 {
            // (Rotation leaves out the middle square of an odd grid,
            // which is seen to below.)
            (w / 2 + if rotate { 0 } else { wodd }, h / 2 + hodd)
        } else if degree == 2 {
            (w, h / 2 + hodd)
        } else {
            (w, h)
        };

        self.clean_board(false);
        let nblack = (rw * rh * params.blackpc) / 100;
        for _ in 0..nblack {
            let i = loop {
                let x = rs.upto(rw as _) as i32;
                let y = rs.upto(rh as _) as i32;
                if self.flags[self.at(x, y)] & F_BLACK == 0 {
                    break self.at(x, y);
                }
            };
            self.flags[i] |= F_BLACK;
        }

        if params.symm == SYMM_NONE {
            return;
        }

        for x in 0..rw {
            for y in 0..rh {
                let from = self.flags[self.at(x, y)];
                let copies: [(i32, i32); 3] = if degree == 4 {
                    [
                        (w - 1 - if rotate { y } else { x }, if rotate { x } else { y }),
                        (if rotate { w - 1 - x } else { x }, h - 1 - y),
                        (if rotate { y } else { w - 1 - x }, h - 1 - if rotate { x } else { y }),
                    ]
                } else {
                    let to = (if rotate { w - 1 - x } else { x }, h - 1 - y);
                    [to, to, to]
                };
                for &(cx, cy) in &copies[..degree - 1] {
                    let i = self.at(cx, cy);
                    self.flags[i] = from;
                }
            }
        }
        // The middle square, which four-way rotation leaves out.
        if degree == 4 && rotate && wodd != 0 && rs.upto(100) as u32 <= params.blackpc as u32 {
            let i = self.at(w / 2 + wodd - 1, h / 2 + hodd - 1);
            self.flags[i] |= F_BLACK;
        }
    }

    /// The squares a light at (ox, oy) would light.
    fn list_lights(&self, ox: i32, oy: i32, origin: bool) -> Lit {
        let mut lld = Lit { ox, oy, minx: ox, maxx: ox, miny: oy, maxy: oy, include_origin: origin };
        let black = |x: i32, y: i32| self.flags[self.at(x, y)] & F_BLACK != 0;

        while lld.minx > 0 && !black(lld.minx - 1, oy) {
            lld.minx -= 1;
        }
        while lld.maxx < self.w - 1 && !black(lld.maxx + 1, oy) {
            lld.maxx += 1;
        }
        while lld.miny > 0 && !black(ox, lld.miny - 1) {
            lld.miny -= 1;
        }
        while lld.maxy < self.h - 1 && !black(ox, lld.maxy + 1) {
            lld.maxy += 1;
        }
        lld
    }

    /// Puts a light at a square or takes it away, keeping the counts of
    /// lights shining on each square.
    fn set_light(&mut self, ox: i32, oy: i32, on: bool) {
        let o = self.at(ox, oy);
        assert!(self.flags[o] & F_BLACK == 0);

        let diff;
        if !on && self.flags[o] & F_LIGHT != 0 {
            diff = -1;
            self.flags[o] &= !F_LIGHT;
            self.nlights -= 1;
        } else if on && self.flags[o] & F_LIGHT == 0 {
            diff = 1;
            self.flags[o] |= F_LIGHT;
            self.nlights += 1;
        } else {
            return;
        }

        for (lx, ly) in self.list_lights(ox, oy, true).squares() {
            let i = self.at(lx, ly);
            self.lights[i] += diff;
        }
    }

    /// Whether taking away a light at (x, y) would leave a square dark.
    fn check_dark(&self, x: i32, y: i32) -> bool {
        self.list_lights(x, y, true).squares().any(|(lx, ly)| self.lights[self.at(lx, ly)] == 1)
    }

    /// Makes a random position that is right (every square lit, no
    /// light lit by another) by putting a light everywhere and then
    /// taking lights away in a random order.
    fn place_lights(&mut self, rs: &mut RandomState) {
        let wh = (self.w * self.h) as usize;
        let mut numindices: Vec<i32> = (0..wh as i32).collect();
        rs.shuffle(&mut numindices);

        for x in 0..self.w {
            for y in 0..self.h {
                let i = self.at(x, y);
                self.flags[i] &= !F_MARK;
                if self.flags[i] & F_BLACK != 0 {
                    continue;
                }
                self.set_light(x, y, true);
            }
        }

        // How many lights have another shining on them. (The C looks
        // over the whole grid for one after each light it tries.)
        let mut overlaps =
            self.flags.iter().zip(&self.lights).filter(|&(&f, &l)| f & F_LIGHT != 0 && l > 1).count();

        for &index in &numindices {
            let (x, y) = (index % self.w, index / self.w);
            let i = self.at(x, y);
            if self.flags[i] & F_LIGHT == 0 || self.flags[i] & F_MARK != 0 {
                continue;
            }
            let lld = self.list_lights(x, y, false);

            // A light that lights no other has nothing to remove.
            if !lld.squares().any(|(lx, ly)| self.flags[self.at(lx, ly)] & F_LIGHT != 0) {
                continue;
            }

            // If the lights it lights can all go without leaving any
            // square dark, they go.
            let dark = lld
                .squares()
                .any(|(lx, ly)| self.flags[self.at(lx, ly)] & F_LIGHT != 0 && self.check_dark(lx, ly));
            if !dark {
                for (lx, ly) in lld.squares() {
                    let l = self.at(lx, ly);
                    if self.flags[l] & F_LIGHT == 0 {
                        continue;
                    }
                    overlaps -= (self.lights[l] > 1) as usize;
                    self.set_light(lx, ly, false);
                    // A light it shone on may have no other on it now.
                    for (qx, qy) in self.list_lights(lx, ly, false).squares() {
                        let q = self.at(qx, qy);
                        overlaps -= (self.flags[q] & F_LIGHT != 0 && self.lights[q] == 1) as usize;
                    }
                }
                self.flags[i] |= F_MARK;
            }

            if overlaps == 0 {
                debug_assert!(!self.grid_overlap());
                return;
            }
            debug_assert!(self.grid_lit());
        }
        assert!(!self.grid_overlap(), "place_lights failed to resolve overlapping lights!");
    }

    /// Gives every black square the number of lights beside it.
    fn place_numbers(&mut self) {
        for x in 0..self.w {
            for y in 0..self.h {
                let i = self.at(x, y);
                if self.flags[i] & F_BLACK == 0 {
                    continue;
                }
                self.lights[i] = self.lights_beside(x, y);
                self.flags[i] |= F_NUMBERED;
            }
        }
    }

    // ---- The solver ----

    /// An unlit square that only one square can still light gets its
    /// light there.
    fn try_solve_light(&mut self, ox: i32, oy: i32, flags: u32, lights: i32) -> bool {
        if lights > 0 || flags & F_BLACK != 0 {
            return false;
        }

        // The squares that could light this one are the ones it would
        // light, and itself.
        let mut only = None;
        let mut n = 0;
        for (lx, ly) in self.list_lights(ox, oy, true).squares() {
            let i = self.at(lx, ly);
            if self.flags[i] & F_IMPOSSIBLE != 0 || self.lights[i] > 0 {
                continue;
            }
            only = Some((lx, ly));
            n += 1;
        }
        if n == 1 {
            let (sx, sy) = only.unwrap();
            self.set_light(sx, sy, true);
            return true;
        }
        false
    }

    fn could_place_light_xy(&self, x: i32, y: i32) -> bool {
        let i = self.at(x, y);
        could_place_light(self.flags[i], self.lights[i])
    }

    /// A number whose lights are all placed rules out the other squares
    /// beside it; one with as many lights to place as squares left gets
    /// them all.
    fn try_solve_number(&mut self, nx: i32, ny: i32, nflags: u32, nlights: i32) -> bool {
        if nflags & F_NUMBERED == 0 {
            return false;
        }
        let mut nl = nlights;
        let mut s = self.surrounds(nx, ny);
        let mut ns = s.npoints as i32;

        // nl is the number of lights still to place and ns the number
        // of squares to place them in.
        for i in 0..s.npoints {
            let (x, y) = s.points[i];
            let at = self.at(x, y);
            let (flags, lights) = (self.flags[at], self.lights[at]);
            if flags & F_LIGHT != 0 {
                nl -= 1;
                ns -= 1;
                s.marked[i] = true;
            } else if !could_place_light(flags, lights) {
                ns -= 1;
                s.marked[i] = true;
            }
        }
        if ns == 0 {
            return false;
        }
        let mut ret = false;
        let n = self.at(nx, ny);
        if nl == 0 {
            self.flags[n] |= F_NUMBERUSED;
            for i in 0..s.npoints {
                if !s.marked[i] {
                    let at = self.at(s.points[i].0, s.points[i].1);
                    self.flags[at] |= F_IMPOSSIBLE;
                    ret = true;
                }
            }
        } else if nl == ns {
            self.flags[n] |= F_NUMBERUSED;
            for i in 0..s.npoints {
                if !s.marked[i] {
                    self.set_light(s.points[i].0, s.points[i].1, true);
                    ret = true;
                }
            }
        }
        ret
    }

    /// The squares where a light would rule out a light at (x, y): those
    /// that would light it, and those beside a number beside it that
    /// has only one light left to place. (A square can be listed twice.)
    fn rule_outs(&self, x: i32, y: i32, out: &mut Vec<(i32, i32)>) {
        out.clear();
        for (lx, ly) in self.list_lights(x, y, false).squares() {
            if self.could_place_light_xy(lx, ly) {
                out.push((lx, ly));
            }
        }

        for (cx, cy) in self.surrounds(x, y).iter() {
            if self.flags[self.at(cx, cy)] & F_NUMBERED == 0 {
                continue;
            }
            let ss = self.surrounds(cx, cy);
            let curr_lights = self.lights_beside(cx, cy);
            let tot_lights = self.lights[self.at(cx, cy)];
            // A light at (x, y) would fill this number, so no other
            // square beside it could have one.
            if curr_lights + 1 == tot_lights {
                for (lx, ly) in ss.iter() {
                    if (lx, ly) != (x, y) && self.could_place_light_xy(lx, ly) {
                        out.push((lx, ly));
                    }
                }
            }
        }
    }

    /// Given a set of squares one of which must hold a light, rules out
    /// any square where a light would leave none of them able to.
    ///
    /// The squares to try are those that rule out the member of the set
    /// that fewest squares rule out: a square that rules out the whole
    /// set must be among them.
    fn discount_set(&mut self, scratch: &mut SetScratch, bufs: &mut Bufs) -> bool {
        self.discount_find(scratch, bufs);
        for &(dx, dy) in bufs[2].iter() {
            let d = self.at(dx, dy);
            self.flags[d] |= F_IMPOSSIBLE;
        }
        !bufs[2].is_empty()
    }

    /// The squares that rule out a whole set, left in the third buffer.
    fn discount_find(&self, scratch: &mut SetScratch, bufs: &mut Bufs) {
        let [outer, inner, found] = bufs;
        found.clear();
        if scratch.is_empty() {
            return;
        }

        for entry in scratch.iter_mut() {
            self.rule_outs(entry.0, entry.1, outer);
            entry.2 += outer.len() as i32;
        }

        let mut best = None;
        let mut bestn = self.w + self.h;
        for (i, entry) in scratch.iter().enumerate() {
            if entry.2 < bestn {
                bestn = entry.2;
                best = Some(i);
            }
        }
        // (There always is one: a square has fewer than width plus
        // height squares to rule it out. The C takes that on trust.)
        let Some(best) = best else {
            return;
        };

        self.rule_outs(scratch[best].0, scratch[best].1, outer);
        for &(dx, dy) in outer.iter() {
            // (A square can be listed twice.)
            if found.contains(&(dx, dy)) {
                continue;
            }

            // Does a light at (dx, dy) rule out everything in the set?
            // The squares that would rule it out are the squares it
            // would rule out.
            for entry in scratch.iter_mut() {
                entry.2 = 0;
            }
            self.rule_outs(dx, dy, inner);
            for &(rx, ry) in inner.iter() {
                if let Some(entry) = scratch.iter_mut().find(|e| (e.0, e.1) == (rx, ry)) {
                    entry.2 = 1;
                }
            }
            if scratch.iter().any(|e| e.2 == 0) {
                continue;
            }
            found.push((dx, dy));
        }
    }

    /// The set from an unlit square: the squares that could light it.
    fn discount_unlit(&mut self, x: i32, y: i32, scratch: &mut SetScratch, bufs: &mut Bufs) -> bool {
        scratch.clear();
        for (lx, ly) in self.list_lights(x, y, true).squares() {
            if self.could_place_light_xy(lx, ly) {
                scratch.push((lx, ly, 0));
            }
        }
        self.discount_set(scratch, bufs)
    }

    /// The sets from a number: if it has n squares left for m lights,
    /// every n - m + 1 of them must hold a light between them.
    fn discount_clue(&mut self, x: i32, y: i32, scratch: &mut SetScratch, bufs: &mut Bufs) -> bool {
        let mut m = self.lights[self.at(x, y)];
        if m == 0 {
            return false;
        }

        let mut sempty = Surrounds::default();
        for (lx, ly) in self.surrounds(x, y).iter() {
            let i = self.at(lx, ly);
            if self.flags[i] & F_LIGHT != 0 {
                m -= 1;
            }
            if could_place_light(self.flags[i], self.lights[i]) {
                sempty.push(lx, ly);
            }
        }
        let n = sempty.npoints as i32;
        if n == 0 {
            return false; // The number is full already.
        }
        if m < 0 || m > n {
            return false; // It cannot be satisfied.
        }

        // Every choice of r squares from the n, in lexical order.
        let r = (n - m + 1) as usize;
        let n = n as usize;
        assert!(r <= n);
        let mut didsth = false;
        let mut a: [usize; 4] = [0, 1, 2, 3];
        loop {
            scratch.clear();
            for &k in &a[..r] {
                scratch.push((sempty.points[k].0, sempty.points[k].1, 0));
            }
            if self.discount_set(scratch, bufs) {
                didsth = true;
            }

            let Some(i) = (0..r).rev().find(|&i| a[i] != n - r + i) else {
                break;
            };
            a[i] += 1;
            for j in i + 1..r {
                a[j] = a[i] + j - i;
            }
        }
        didsth
    }

    fn solve_sub(&mut self, solve_flags: u32, depth: i32, maxdepth: &mut i32) -> i32 {
        if *maxdepth < depth {
            *maxdepth = depth;
        }
        let mut scratch = SetScratch::new();
        let mut bufs = Bufs::default();

        loop {
            if self.grid_overlap() {
                // Not from a puzzle with a solution, but it can be so
                // when solving from a player's wrong position.
                return 0;
            }

            if self.grid_correct() {
                return 1;
            }

            let mut ncanplace = 0;
            let mut didstuff = false;
            for x in 0..self.w {
                for y in 0..self.h {
                    let i = self.at(x, y);
                    let (flags, lights) = (self.flags[i], self.lights[i]);
                    ncanplace += could_place_light(flags, lights) as i32;

                    if self.try_solve_light(x, y, flags, lights) {
                        didstuff = true;
                    }
                    if self.try_solve_number(x, y, flags, lights) {
                        didstuff = true;
                    }
                }
            }
            if didstuff {
                continue;
            }
            if ncanplace == 0 {
                // Nowhere to put a light: there is no solution.
                return 0;
            }

            if solve_flags & F_SOLVE_DISCOUNTSETS != 0 {
                'reduction: for x in 0..self.w {
                    for y in 0..self.h {
                        let i = self.at(x, y);
                        let (flags, lights) = (self.flags[i], self.lights[i]);

                        if flags & F_BLACK == 0 && lights == 0 {
                            if self.discount_unlit(x, y, &mut scratch, &mut bufs) {
                                didstuff = true;
                                break 'reduction;
                            }
                        } else if flags & F_NUMBERED != 0 && self.discount_clue(x, y, &mut scratch, &mut bufs)
                        {
                            didstuff = true;
                            break 'reduction;
                        }
                    }
                }
            }
            if didstuff {
                continue;
            }

            // A guess is needed.
            return self.guess(solve_flags, depth, maxdepth);
        }
    }

    /// Tries the square that would light most both without a light and
    /// with one, when nothing else is left to try.
    fn guess(&mut self, solve_flags: u32, depth: i32, maxdepth: &mut i32) -> i32 {
        let maxrecurse = if solve_flags & F_SOLVE_ALLOWRECURSE != 0 { MAXRECURSE } else { 0 };
        if depth >= maxrecurse {
            return -1;
        }
        let (bestx, besty) = self.best_guess().expect("a square that could take a light");
        // Once with no light there, in this state, and once with a
        // light there, in a copy.
        let mut scopy = self.clone();
        let b = self.at(bestx, besty);
        self.flags[b] |= F_IMPOSSIBLE;
        let self_soluble = self.solve_sub(solve_flags, depth + 1, maxdepth);

        if solve_flags & F_SOLVE_FORCEUNIQUE == 0 && self_soluble > 0 {
            // Any solution will do, and here is one.
            return self_soluble;
        }

        scopy.set_light(bestx, besty, true);
        let copy_soluble = scopy.solve_sub(solve_flags, depth + 1, maxdepth);

        // If either branch ran out of depth when the solution has
        // to be the only one, there may be others not found.
        if solve_flags & F_SOLVE_FORCEUNIQUE != 0 && (copy_soluble < 0 || self_soluble < 0) {
            -1
        } else if copy_soluble <= 0 {
            self_soluble
        } else if self_soluble <= 0 {
            // Only the copy was solved: take its answer.
            self.lights.copy_from_slice(&scopy.lights);
            self.flags.copy_from_slice(&scopy.flags);
            copy_soluble
        } else {
            copy_soluble + self_soluble
        }
    }

    /// Of the squares that could take a light, the one that would light
    /// the most unlit squares: the first such, down each column in turn.
    fn best_guess(&self) -> Option<(i32, i32)> {
        let mut bestn = 0;
        let mut best = None;
        for x in 0..self.w {
            for y in 0..self.h {
                if !self.could_place_light_xy(x, y) {
                    continue;
                }
                let n = self
                    .list_lights(x, y, true)
                    .squares()
                    .filter(|&(lx, ly)| self.lights[self.at(lx, ly)] == 0)
                    .count();
                if n > bestn {
                    bestn = n;
                    best = Some((x, y));
                }
            }
        }
        best
    }

    /// Fills in the game as far as can be and returns the number of
    /// solutions found, or -1 if the search was cut short. If there is
    /// any, the state is left solved (as one of them).
    fn dosolve(&mut self, solve_flags: u32, maxdepth: &mut i32) -> i32 {
        for f in self.flags.iter_mut() {
            *f &= !F_NUMBERUSED;
        }
        self.solve_sub(solve_flags, 0, maxdepth)
    }

    fn strip_unused_nums(&mut self) -> i32 {
        let mut n = 0;
        for i in 0..self.flags.len() {
            if self.flags[i] & F_NUMBERED != 0 && self.flags[i] & F_NUMBERUSED == 0 {
                self.flags[i] &= !F_NUMBERED;
                self.lights[i] = 0;
                n += 1;
            }
        }
        n
    }

    fn unplace_lights(&mut self) {
        for x in 0..self.w {
            for y in 0..self.h {
                let i = self.at(x, y);
                if self.flags[i] & F_LIGHT != 0 {
                    self.set_light(x, y, false);
                }
                self.flags[i] &= !(F_IMPOSSIBLE | F_NUMBERUSED);
            }
        }
    }

    /// Whether the puzzle has exactly one solution that the solver for
    /// this difficulty finds.
    #[cfg(test)]
    fn puzzle_is_good(&mut self, difficulty: i32) -> bool {
        let mut mdepth = 0;
        let sflags = flags_from_difficulty(difficulty);

        self.unplace_lights();

        let nsol = self.dosolve(sflags, &mut mdepth);
        // An easy puzzle must not have needed a guess.
        if sflags & F_SOLVE_ALLOWRECURSE == 0 && mdepth > 0 {
            return false;
        }
        nsol == 1
    }

    /// The description of the board: a letter for a run of white squares
    /// (`a` for one, up to `z`), `B` for a black square and a digit for
    /// one with a number.
    fn encode(&self) -> String {
        let wh = self.flags.len();
        let mut ret = String::with_capacity(wh);
        let mut run = 0u8;
        for i in 0..wh {
            if self.flags[i] & F_BLACK != 0 {
                if run != 0 {
                    ret.push((b'a' - 1 + run) as char);
                    run = 0;
                }
                if self.flags[i] & F_NUMBERED != 0 {
                    ret.push((b'0' + self.lights[i] as u8) as char);
                } else {
                    ret.push('B');
                }
            } else {
                if run == 26 {
                    ret.push((b'a' - 1 + run) as char);
                    run = 0;
                }
                run += 1;
            }
        }
        if run != 0 {
            ret.push((b'a' - 1 + run) as char);
        }
        assert!(ret.len() <= wh);
        ret
    }
}

// ---- The solver again, looking only where something has changed ----

/// A set of squares, taken in the order the solver visits them: down
/// each column in turn.
#[derive(Clone)]
struct Marks {
    words: Vec<u64>,
}

impl Marks {
    fn new(n: usize) -> Marks {
        Marks { words: vec![0; n.div_ceil(64)] }
    }

    fn set(&mut self, o: usize) {
        self.words[o / 64] |= 1 << (o % 64);
    }

    fn clear(&mut self, o: usize) {
        self.words[o / 64] &= !(1 << (o % 64));
    }

    fn clear_all(&mut self) {
        self.words.fill(0);
    }

    /// The first member at or after `pos`.
    fn next_from(&self, pos: usize) -> Option<usize> {
        let mut w = pos / 64;
        let mut word = *self.words.get(w)? & (!0u64 << (pos % 64));
        loop {
            if word != 0 {
                return Some(w * 64 + word.trailing_zeros() as usize);
            }
            w += 1;
            word = *self.words.get(w)?;
        }
    }
}

/// The solver of `solve_sub`, doing the same things in the same order
/// and so reaching the same answer, but trying a rule only at squares
/// where something it looks at has changed since it last had nothing to
/// say there. The C tries every rule at every square on each pass over
/// the board, and makes a puzzle by solving many boards many times, so
/// on a large board nearly all its time goes on squares where nothing
/// has changed.
///
/// With `reasons` it also remembers what each thing it works out was
/// worked out from, so that when a number is taken away only what rested
/// on that number has to be worked out again: see `remove`. The C solves
/// the board from nothing for each number it tries to take away. The
/// answer is the same, because what the rules can work out from the
/// numbers of a puzzle that has a solution does not depend on the order
/// they are applied in. (From a position with no solution it can, which
/// is why guesses are followed in the C's order.)
///
/// A fact is a light at a square, a square that cannot hold a light, or
/// a number being there. Each fact that was worked out remembers which
/// facts it was worked out from. Taking a number away withdraws every
/// fact that rested on it, directly or through others, and then the
/// rules are tried again where they could bring one back.
struct Quick {
    st: State,
    /// Whether sets of squares are used (Tricky and above).
    discount: bool,
    /// Whether a guess is allowed when the rules run out (Hard).
    recurse: bool,
    sflags: u32,
    wh: usize,
    /// For each white square, the squares it shares a row or column
    /// with, itself among them.
    lit: Rc<[Lit]>,
    /// For each run of white squares along a row (named by its first
    /// square), how many of them could take a light; and for each run
    /// down a column.
    cand_h: Vec<i32>,
    cand_v: Vec<i32>,
    /// How many white squares are not lit, how many could take a light,
    /// how many numbers have the wrong count of lights beside them, and
    /// whether any light shines on another.
    unlit: i32,
    nplace: i32,
    nwrong: i32,
    overlap: bool,

    /// Whether changes mark the squares below.
    marking: bool,
    /// Squares where a simple rule may have something new to say, and
    /// squares where a set may.
    basic: Marks,
    sets: Marks,

    scratch: SetScratch,
    bufs: Bufs,

    reasons: bool,
    /// The light in each run, or -1.
    light_h: Vec<i32>,
    light_v: Vec<i32>,
    /// For each fact that has been worked out, a number that names that
    /// working out; 0 for one that is not known.
    stamp: Vec<u32>,
    next_stamp: u32,
    /// For each fact, the facts worked out from it, each with its stamp
    /// at the time (an entry whose stamp is no longer the fact's is out
    /// of date).
    deps: Vec<Vec<(u32, u32)>>,
    /// The length at which a list in `deps` next has its out of date
    /// entries cleared out.
    limit: Vec<u32>,
    touched: Vec<u32>,
    /// What has changed since the last number was taken away: each fact
    /// worked out (with 0) or withdrawn (with the stamp it had).
    journal: Vec<(u32, u32)>,
    prem: Vec<u32>,
    src: Vec<u32>,
    cone: Vec<(u32, u32)>,
    stack: Vec<u32>,
}

impl Quick {
    /// A solver for the numbers on a board, with nothing worked out.
    fn new(mut st: State, difficulty: i32, reasons: bool) -> Quick {
        st.unplace_lights();
        let wh = st.flags.len();
        let mut lit =
            vec![Lit { ox: 0, oy: 0, minx: 0, maxx: 0, miny: 0, maxy: 0, include_origin: true }; wh];
        for (i, l) in lit.iter_mut().enumerate() {
            if st.flags[i] & F_BLACK == 0 {
                *l = st.list_lights(i as i32 % st.w, i as i32 / st.w, true);
            }
        }
        let facts = if reasons { 3 * wh } else { 0 };
        let mut t = Quick {
            discount: difficulty >= 1,
            recurse: difficulty >= 2,
            sflags: flags_from_difficulty(difficulty),
            wh,
            lit: lit.into(),
            cand_h: vec![0; wh],
            cand_v: vec![0; wh],
            unlit: 0,
            nplace: 0,
            nwrong: 0,
            overlap: false,
            marking: true,
            basic: Marks::new(wh),
            sets: Marks::new(wh),
            scratch: SetScratch::new(),
            bufs: Bufs::default(),
            reasons,
            light_h: vec![-1; if reasons { wh } else { 0 }],
            light_v: vec![-1; if reasons { wh } else { 0 }],
            stamp: vec![0; facts],
            next_stamp: 0,
            deps: vec![Vec::new(); facts],
            limit: vec![32; facts],
            touched: Vec::new(),
            journal: Vec::new(),
            prem: Vec::new(),
            src: Vec::new(),
            cone: Vec::new(),
            stack: Vec::new(),
            st,
        };
        for i in 0..wh {
            if t.st.flags[i] & F_BLACK == 0 {
                t.count(i, 1);
                t.unlit += 1;
            } else if t.st.flags[i] & F_NUMBERED != 0 && t.st.lights[i] != 0 {
                t.nwrong += 1;
            }
            t.mark_basic(i);
            t.mark_sets(i);
        }
        t
    }

    /// A copy to follow a guess in, without the reasons.
    fn branch(&self) -> Quick {
        Quick {
            st: self.st.clone(),
            lit: self.lit.clone(),
            cand_h: self.cand_h.clone(),
            cand_v: self.cand_v.clone(),
            basic: self.basic.clone(),
            sets: self.sets.clone(),
            marking: true,
            scratch: SetScratch::new(),
            bufs: Bufs::default(),
            reasons: false,
            light_h: Vec::new(),
            light_v: Vec::new(),
            stamp: Vec::new(),
            next_stamp: 0,
            deps: Vec::new(),
            limit: Vec::new(),
            touched: Vec::new(),
            journal: Vec::new(),
            prem: Vec::new(),
            src: Vec::new(),
            cone: Vec::new(),
            stack: Vec::new(),
            ..*self
        }
    }

    /// Where a square comes in the solver's order, and back.
    fn order(&self, i: usize) -> usize {
        let (w, h) = (self.st.w as usize, self.st.h as usize);
        (i % w) * h + i / w
    }

    fn square(&self, o: usize) -> usize {
        let (w, h) = (self.st.w as usize, self.st.h as usize);
        (o % h) * w + o / h
    }

    fn xy(&self, i: usize) -> (i32, i32) {
        (i as i32 % self.st.w, i as i32 / self.st.w)
    }

    fn hseg(&self, i: usize) -> usize {
        (self.lit[i].oy * self.st.w + self.lit[i].minx) as usize
    }

    fn vseg(&self, i: usize) -> usize {
        (self.lit[i].miny * self.st.w + self.lit[i].ox) as usize
    }

    /// The squares in the row and column of a white square, with itself.
    fn range(&self, i: usize) -> impl Iterator<Item = usize> {
        let w = self.st.w;
        self.lit[i].squares().map(move |(x, y)| (y * w + x) as usize)
    }

    /// The squares beside one.
    fn beside(&self, i: usize) -> impl Iterator<Item = usize> {
        let (x, y) = self.xy(i);
        let (w, s) = (self.st.w, self.st.surrounds(x, y));
        (0..s.npoints).map(move |k| (s.points[k].1 * w + s.points[k].0) as usize)
    }

    fn placeable(&self, i: usize) -> bool {
        could_place_light(self.st.flags[i], self.st.lights[i])
    }

    fn numbered(&self, i: usize) -> bool {
        self.st.flags[i] & F_NUMBERED != 0
    }

    fn mark_basic(&mut self, i: usize) {
        let o = self.order(i);
        self.basic.set(o);
    }

    fn mark_sets(&mut self, i: usize) {
        if self.discount {
            let o = self.order(i);
            self.sets.set(o);
        }
    }

    /// Marks the places whose set of squares has `y` in it: the unlit
    /// squares it could light and the numbers beside it. With `basic`,
    /// for the simple rules as well, which look at the same squares.
    fn mark_around(&mut self, y: usize, basic: bool) {
        for s in self.range(y) {
            if self.st.lights[s] == 0 {
                self.mark_sets(s);
                if basic {
                    self.mark_basic(s);
                }
            }
        }
        for c in self.beside(y) {
            if self.numbered(c) {
                self.mark_sets(c);
                if basic {
                    self.mark_basic(c);
                }
            }
        }
    }

    /// Marks every place that could show `q` to be unable to hold a
    /// light, for when the reason it could not has gone: the numbers
    /// beside it, and any set whose squares a light at `q` could all
    /// rule out. Those are squares in its row or column, and squares
    /// that share a number with it.
    fn mark_rulers_out(&mut self, q: usize) {
        for c in self.beside(q) {
            if self.numbered(c) {
                self.mark_basic(c);
            }
        }
        if !self.discount {
            return;
        }
        for y in self.range(q) {
            self.mark_around(y, false);
        }
        for c in self.beside(q) {
            if self.numbered(c) {
                for y in self.beside(c) {
                    if self.st.flags[y] & F_BLACK == 0 {
                        self.mark_around(y, false);
                    }
                }
            }
        }
    }

    fn count(&mut self, i: usize, by: i32) {
        let (h, v) = (self.hseg(i), self.vseg(i));
        self.cand_h[h] += by;
        self.cand_v[v] += by;
        self.nplace += by;
    }

    fn light_on(&mut self, a: usize) {
        self.st.flags[a] |= F_LIGHT;
        self.st.nlights += 1;
        if self.reasons {
            let (h, v) = (self.hseg(a), self.vseg(a));
            self.light_h[h] = a as i32;
            self.light_v[v] = a as i32;
        }
        for q in self.range(a) {
            self.st.lights[q] += 1;
            if self.st.lights[q] == 1 {
                self.unlit -= 1;
                if self.st.flags[q] & F_IMPOSSIBLE == 0 {
                    self.count(q, -1);
                    if self.marking {
                        self.mark_around(q, true);
                    }
                }
            }
        }
        if self.st.lights[a] > 1 {
            self.overlap = true;
        }
        for c in self.beside(a) {
            if !self.numbered(c) {
                continue;
            }
            let (cx, cy) = self.xy(c);
            let now = self.st.lights_beside(cx, cy);
            self.nwrong += (now - 1 == self.st.lights[c]) as i32 - (now == self.st.lights[c]) as i32;
            if !self.marking {
                continue;
            }
            self.mark_basic(c);
            self.mark_sets(c);
            // With one light left to place, each square beside the
            // number now rules out the others.
            if self.discount && now + 1 == self.st.lights[c] {
                for y in self.beside(c) {
                    if self.placeable(y) {
                        self.mark_around(y, false);
                    }
                }
            }
        }
    }

    fn light_off(&mut self, a: usize) {
        debug_assert!(self.reasons && !self.overlap);
        self.st.flags[a] &= !F_LIGHT;
        self.st.nlights -= 1;
        let (h, v) = (self.hseg(a), self.vseg(a));
        self.light_h[h] = -1;
        self.light_v[v] = -1;
        for q in self.range(a) {
            self.st.lights[q] -= 1;
            if self.st.lights[q] == 0 {
                self.unlit += 1;
                let free = self.st.flags[q] & F_IMPOSSIBLE == 0;
                if free {
                    self.count(q, 1);
                }
                if self.marking {
                    // Being unlit, it has to be lit from somewhere, and
                    // being lit no longer keeps a light out of it.
                    self.mark_basic(q);
                    self.mark_sets(q);
                    if free {
                        self.mark_rulers_out(q);
                    }
                }
            }
        }
        for c in self.beside(a) {
            if self.numbered(c) {
                let (cx, cy) = self.xy(c);
                let now = self.st.lights_beside(cx, cy);
                self.nwrong += (now + 1 == self.st.lights[c]) as i32 - (now == self.st.lights[c]) as i32;
                if self.marking {
                    self.mark_basic(c);
                }
            }
        }
    }

    fn impossible_on(&mut self, q: usize) {
        self.st.flags[q] |= F_IMPOSSIBLE;
        if self.st.lights[q] == 0 {
            self.count(q, -1);
            if self.marking {
                self.mark_around(q, true);
            }
        }
    }

    fn impossible_off(&mut self, q: usize) {
        self.st.flags[q] &= !F_IMPOSSIBLE;
        if self.st.lights[q] == 0 {
            self.count(q, 1);
            if self.marking {
                self.mark_rulers_out(q);
            }
        }
    }

    fn apply(&mut self, fact: usize, on: bool) {
        match (fact < self.wh, on) {
            (true, true) => self.light_on(fact),
            (true, false) => self.light_off(fact),
            (false, true) => self.impossible_on(fact - self.wh),
            (false, false) => self.impossible_off(fact - self.wh),
        }
    }

    /// Takes up a fact worked out from the facts in `prem`.
    fn derive(&mut self, fact: usize) {
        if !self.reasons {
            return self.apply(fact, true);
        }
        if self.stamp[fact] != 0 {
            return;
        }
        self.next_stamp += 1;
        self.stamp[fact] = self.next_stamp;
        for &p in &self.prem {
            self.deps[p as usize].push((fact as u32, self.next_stamp));
            self.touched.push(p);
        }
        self.journal.push((fact as u32, 0));
        self.apply(fact, true);
    }

    /// The fact that keeps a light out of a white square that cannot
    /// take one: that it was ruled out, or the light that shines on it.
    fn witness(&self, q: usize) -> u32 {
        if self.st.flags[q] & F_IMPOSSIBLE != 0 {
            return (self.wh + q) as u32;
        }
        let l = self.light_h[self.hseg(q)];
        let l = if l >= 0 { l } else { self.light_v[self.vseg(q)] };
        debug_assert!(l >= 0);
        l as u32
    }

    /// The simple rules at one square, as `try_solve_light` and
    /// `try_solve_number`. Says whether there was anything to do.
    fn check_basic(&mut self, i: usize) -> bool {
        let flags = self.st.flags[i];
        if flags & F_BLACK == 0 {
            if self.st.lights[i] > 0 {
                return false;
            }
            let n =
                self.cand_h[self.hseg(i)] + self.cand_v[self.vseg(i)] - (flags & F_IMPOSSIBLE == 0) as i32;
            if n != 1 {
                return false;
            }
            self.prem.clear();
            let mut only = None;
            for q in self.range(i) {
                if self.placeable(q) {
                    only = Some(q);
                } else if self.reasons {
                    let w = self.witness(q);
                    self.prem.push(w);
                }
            }
            self.derive(only.expect("the one square that can light this one"));
            true
        } else if flags & F_NUMBERED != 0 {
            let mut nl = self.st.lights[i];
            let mut free = [0usize; 4];
            let mut nfree = 0;
            let mut others = [0usize; 4];
            let mut nothers = 0;
            self.prem.clear();
            self.prem.push((2 * self.wh + i) as u32);
            for q in self.beside(i) {
                let f = self.st.flags[q];
                if f & F_LIGHT != 0 {
                    nl -= 1;
                    self.prem.push(q as u32);
                } else if self.placeable(q) {
                    free[nfree] = q;
                    nfree += 1;
                } else if f & F_BLACK == 0 {
                    others[nothers] = q;
                    nothers += 1;
                }
            }
            if nfree == 0 {
                return false;
            }
            if nl == 0 {
                self.st.flags[i] |= F_NUMBERUSED;
                for &q in &free[..nfree] {
                    self.derive(self.wh + q);
                }
                true
            } else if nl == nfree as i32 {
                self.st.flags[i] |= F_NUMBERUSED;
                if self.reasons {
                    for &q in &others[..nothers] {
                        let w = self.witness(q);
                        self.prem.push(w);
                    }
                }
                for &q in &free[..nfree] {
                    self.derive(q);
                }
                true
            } else {
                false
            }
        } else {
            false
        }
    }

    /// The sets at one square, as `discount_unlit` and `discount_clue`.
    /// Says whether any square was ruled out.
    fn check_sets(&mut self, i: usize) -> bool {
        let flags = self.st.flags[i];
        let mut didsth = false;
        let mut scratch = core::mem::take(&mut self.scratch);
        let mut src = core::mem::take(&mut self.src);
        src.clear();
        if flags & F_BLACK == 0 {
            if self.st.lights[i] == 0 {
                scratch.clear();
                for q in self.range(i) {
                    if self.placeable(q) {
                        let (x, y) = self.xy(q);
                        scratch.push((x, y, 0));
                    } else if self.reasons {
                        src.push(self.witness(q));
                    }
                }
                didsth = self.discount_set(&mut scratch, &src);
            }
        } else if flags & F_NUMBERED != 0 && self.st.lights[i] != 0 {
            let mut m = self.st.lights[i];
            let mut sempty = Surrounds::default();
            src.push((2 * self.wh + i) as u32);
            for q in self.beside(i) {
                let f = self.st.flags[q];
                if f & F_LIGHT != 0 {
                    m -= 1;
                    src.push(q as u32);
                }
                if self.placeable(q) {
                    let (x, y) = self.xy(q);
                    sempty.push(x, y);
                } else if self.reasons && f & (F_BLACK | F_LIGHT) == 0 {
                    src.push(self.witness(q));
                }
            }
            let n = sempty.npoints as i32;
            if n != 0 && m >= 0 && m <= n {
                let r = (n - m + 1) as usize;
                let n = n as usize;
                let mut a: [usize; 4] = [0, 1, 2, 3];
                loop {
                    scratch.clear();
                    for &k in &a[..r] {
                        scratch.push((sempty.points[k].0, sempty.points[k].1, 0));
                    }
                    didsth |= self.discount_set(&mut scratch, &src);

                    let Some(i) = (0..r).rev().find(|&i| a[i] != n - r + i) else {
                        break;
                    };
                    a[i] += 1;
                    for j in i + 1..r {
                        a[j] = a[i] + j - i;
                    }
                }
            }
        }
        self.scratch = scratch;
        self.src = src;
        didsth
    }

    /// Rules out the squares that rule out a whole set. `src` is why one
    /// of the set has to hold a light.
    fn discount_set(&mut self, scratch: &mut SetScratch, src: &[u32]) -> bool {
        let mut bufs = core::mem::take(&mut self.bufs);
        self.st.discount_find(scratch, &mut bufs);
        for k in 0..bufs[2].len() {
            let (dx, dy) = bufs[2][k];
            let d = self.st.at(dx, dy);
            self.prem.clear();
            self.prem.extend_from_slice(src);
            for &(yx, yy, _) in scratch.iter().filter(|_| self.reasons) {
                let y = self.st.at(yx, yy);
                // Sharing a row or column needs no reason.
                if (yy == dy && self.hseg(y) == self.hseg(d)) || (yx == dx && self.vseg(y) == self.vseg(d)) {
                    continue;
                }
                // Otherwise it is by a number beside both that has one
                // light left to place.
                let mut found = false;
                for c in self.beside(d) {
                    let (cx, cy) = self.xy(c);
                    if !self.numbered(c)
                        || (cx - yx).abs() + (cy - yy).abs() != 1
                        || self.st.lights_beside(cx, cy) + 1 != self.st.lights[c]
                    {
                        continue;
                    }
                    self.prem.push((2 * self.wh + c) as u32);
                    for l in self.beside(c) {
                        if self.st.flags[l] & F_LIGHT != 0 {
                            self.prem.push(l as u32);
                        }
                    }
                    found = true;
                    break;
                }
                debug_assert!(found);
            }
            self.derive(self.wh + d);
        }
        let didsth = !bufs[2].is_empty();
        self.bufs = bufs;
        didsth
    }

    /// The loop of `solve_sub`, as far as a guess: 1 if the board is
    /// solved, 0 if it cannot be, and -1 if the rules have no more to
    /// say.
    fn run(&mut self) -> i32 {
        loop {
            if self.overlap {
                return 0;
            }
            if self.unlit == 0 && self.nwrong == 0 {
                return 1;
            }

            // One pass of the simple rules. A square marked while it is
            // under way is seen in this pass if it comes later in the
            // order, and in the next if not, as in the C.
            let mut didstuff = false;
            let mut pos = 0;
            while let Some(o) = self.basic.next_from(pos) {
                pos = o + 1;
                self.basic.clear(o);
                didstuff |= self.check_basic(self.square(o));
            }
            if didstuff {
                continue;
            }
            if self.nplace == 0 {
                return 0;
            }

            // The first set, in order, that rules a square out.
            let mut pos = 0;
            while let Some(o) = self.sets.next_from(pos) {
                pos = o + 1;
                if self.check_sets(self.square(o)) {
                    didstuff = true;
                    break;
                }
                self.sets.clear(o);
            }
            if !didstuff {
                return -1;
            }
        }
    }

    /// `solve_sub`: the number of solutions, or -1 if the search was
    /// cut short. Without reasons only.
    fn solve_sub(&mut self, depth: i32, maxdepth: &mut i32) -> i32 {
        if *maxdepth < depth {
            *maxdepth = depth;
        }
        match self.run() {
            -1 => self.guess(depth, maxdepth),
            n => n,
        }
    }

    /// The guess of `solve_sub`, as `State::guess`.
    fn guess(&mut self, depth: i32, maxdepth: &mut i32) -> i32 {
        debug_assert!(!self.reasons);
        let maxrecurse = if self.recurse { MAXRECURSE } else { 0 };
        if depth >= maxrecurse {
            return -1;
        }
        let (bestx, besty) = self.st.best_guess().expect("a square that could take a light");
        let b = self.st.at(bestx, besty);

        let mut copy = self.branch();
        self.impossible_on(b);
        let self_soluble = self.solve_sub(depth + 1, maxdepth);
        if self.sflags & F_SOLVE_FORCEUNIQUE == 0 && self_soluble > 0 {
            return self_soluble;
        }

        copy.light_on(b);
        let copy_soluble = copy.solve_sub(depth + 1, maxdepth);

        if self.sflags & F_SOLVE_FORCEUNIQUE != 0 && (copy_soluble < 0 || self_soluble < 0) {
            -1
        } else if copy_soluble <= 0 {
            self_soluble
        } else if self_soluble <= 0 {
            // Only the copy was solved: take its answer. (Only the
            // board, which is all that is looked at after this.)
            self.st.lights.copy_from_slice(&copy.st.lights);
            self.st.flags.copy_from_slice(&copy.st.flags);
            copy_soluble
        } else {
            copy_soluble + self_soluble
        }
    }

    /// Whether the puzzle has exactly one solution that the solver for
    /// this difficulty finds: the answer of `puzzle_is_good`. This
    /// leaves the board as far on as the rules get, with no guess made.
    fn good(&mut self) -> bool {
        match self.run() {
            1 => true,
            0 => false,
            _ => {
                let mut maxdepth = 0;
                self.recurse && self.branch().guess(0, &mut maxdepth) == 1
            }
        }
    }

    /// Clears out of date entries from the lists that have grown.
    fn tidy(&mut self) {
        let mut touched = core::mem::take(&mut self.touched);
        for p in touched.drain(..) {
            let p = p as usize;
            if self.deps[p].len() as u32 >= self.limit[p] {
                let stamp = &self.stamp;
                self.deps[p].retain(|&(f, s)| stamp[f as usize] == s);
                self.limit[p] = (2 * self.deps[p].len() as u32).max(32);
            }
        }
        self.touched = touched;
    }

    /// Takes the number at `i` away if the puzzle is still a good one
    /// without it, and says whether it did. This is for a board that
    /// `good` has been asked about, and that was.
    fn remove(&mut self, i: usize) -> bool {
        debug_assert!(self.reasons);
        let num = self.st.lights[i];
        let (x, y) = self.xy(i);
        let wrong = (self.st.lights_beside(x, y) != num) as i32;
        self.nwrong -= wrong;
        self.st.lights[i] = 0;
        self.st.flags[i] &= !F_NUMBERED;
        self.journal.clear();

        // Withdraw all that rested on the number.
        let mut cone = core::mem::take(&mut self.cone);
        cone.clear();
        self.stack.clear();
        self.stack.push((2 * self.wh + i) as u32);
        while let Some(p) = self.stack.pop() {
            for k in 0..self.deps[p as usize].len() {
                let (f, s) = self.deps[p as usize][k];
                if self.stamp[f as usize] == s {
                    self.stamp[f as usize] = 0;
                    cone.push((f, s));
                    self.stack.push(f);
                }
            }
        }
        for &(f, s) in &cone {
            self.journal.push((f, s));
            self.apply(f as usize, false);
        }
        self.cone = cone;

        let good = self.good();
        // With every square lit there is nothing left for a rule to say.
        self.basic.clear_all();
        self.sets.clear_all();

        if !good {
            // Put everything back as it was.
            self.marking = false;
            while let Some((f, s)) = self.journal.pop() {
                self.apply(f as usize, s != 0);
                self.stamp[f as usize] = s;
            }
            self.marking = true;
            self.st.lights[i] = num;
            self.st.flags[i] |= F_NUMBERED;
            self.nwrong += wrong;
        }
        self.journal.clear();
        self.tidy();
        good
    }

    /// Takes numbers away one at a time in the order given, leaving any
    /// the puzzle turns out to need.
    fn take(&mut self, numindices: &[i32]) {
        for &index in numindices {
            if self.numbered(index as usize) {
                self.remove(index as usize);
            }
        }
    }
}

const MAX_GRIDGEN_TRIES: i32 = 20;

pub struct Ui {
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    /// Whether a square that is both marked as not a light and lit, each
    /// of which says it is not one, still shows the mark.
    draw_blobs_when_lit: bool,
    /// Whether a new light is shown spreading along its row and column:
    /// only when the app has asked (`APP_EXTRAS_ON`).
    extras: bool,
}

const DF_BLACK: u32 = 1;
const DF_NUMBERED: u32 = 2;
const DF_LIT: u32 = 4;
const DF_LIGHT: u32 = 8;
const DF_OVERLAP: u32 = 16;
const DF_CURSOR: u32 = 32;
const DF_NUMBERWRONG: u32 = 64;
const DF_FLASH: u32 = 128;
const DF_IMPOSSIBLE: u32 = 256;

pub struct DrawState {
    tilesize: i32,
    crad: i32,
    w: i32,
    h: i32,
    flags: Vec<u32>,
    started: bool,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }

    fn square_at(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }
}

const FLASH_TIME: f32 = 0.30;

/// The time a new light takes to light each square further from it, and
/// the longest it is given to light its whole row and column (the app's
/// own; see `Ui::extras`).
const SPREAD_STEP: f32 = 0.045;
const SPREAD_LONGEST: f32 = 0.4;

/// The squares that have a light in `new` and had none in `old`.
fn new_lights(old: &State, new: &State) -> Vec<(i32, i32)> {
    let mut lights = Vec::new();
    for y in 0..new.h {
        for x in 0..new.w {
            let i = new.at(x, y);
            if new.flags[i] & F_LIGHT != 0 && old.flags[i] & F_LIGHT == 0 {
                lights.push((x, y));
            }
        }
    }
    lights
}

/// How many white squares lie beyond (x, y) in a direction, up to the
/// first black one or the edge.
fn corridor(state: &State, x: i32, y: i32, (dx, dy): (i32, i32)) -> i32 {
    let mut run = 0;
    let (mut px, mut py) = (x + dx, y + dy);
    while px >= 0 && py >= 0 && px < state.w && py < state.h && state.flags[state.at(px, py)] & F_BLACK == 0 {
        run += 1;
        px += dx;
        py += dy;
    }
    run
}

/// Which squares show as lit `t` seconds into the move from `old` to
/// `new`: those lit before, and those the new lights have reached.
fn spread(old: &State, new: &State, t: f32) -> Vec<bool> {
    let mut lit: Vec<bool> = old.lights.iter().map(|&n| n > 0).collect();
    let lights = new_lights(old, new);
    // Going by the longest corridor, so that the whole of it is lit just
    // as the time runs out however long it is.
    let longest = lights
        .iter()
        .flat_map(|&(x, y)| [(1, 0), (0, 1), (-1, 0), (0, -1)].map(|step| corridor(new, x, y, step)))
        .max()
        .unwrap_or(0);
    let step = SPREAD_STEP.min(SPREAD_LONGEST / longest.max(1) as f32);
    let reach = (t / step) as i32;
    for (x, y) in lights {
        lit[new.at(x, y)] = true;
        for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
            for k in 1..=corridor(new, x, y, (dx, dy)).min(reach) {
                lit[new.at(x + dx * k, y + dy * k)] = true;
            }
        }
    }
    lit
}

fn tile_flags(state: &State, ui: &Ui, x: i32, y: i32, flashing: bool) -> u32 {
    let i = state.at(x, y);
    let (flags, lights) = (state.flags[i], state.lights[i]);
    let mut ret = 0;

    if flashing {
        ret |= DF_FLASH;
    }
    if ui.cur_visible && x == ui.cur_x && y == ui.cur_y {
        ret |= DF_CURSOR;
    }

    if flags & F_BLACK != 0 {
        ret |= DF_BLACK;
        if flags & F_NUMBERED != 0 {
            if state.number_wrong(x, y) {
                ret |= DF_NUMBERWRONG;
            }
            ret |= DF_NUMBERED;
        }
    } else {
        if lights > 0 {
            ret |= DF_LIT;
        }
        if flags & F_LIGHT != 0 {
            ret |= DF_LIGHT;
            if lights > 1 {
                ret |= DF_OVERLAP;
            }
        }
        if flags & F_IMPOSSIBLE != 0 {
            ret |= DF_IMPOSSIBLE;
        }
    }
    ret
}

fn tile_redraw(dr: &mut Drawing, ds: &DrawState, ui: &Ui, state: &State, x: i32, y: i32) {
    let ds_flags = ds.flags[(y * ds.w + x) as usize];
    let (dx, dy) = (ds.coord(x), ds.coord(y));
    let ts = ds.tilesize;
    let lit = if ds_flags & DF_FLASH != 0 { COL_GRID } else { COL_LIT };

    if ds_flags & DF_BLACK != 0 {
        dr.rect(dx, dy, ts, ts, COL_BLACK);
        if ds_flags & DF_NUMBERED != 0 {
            let ccol = if ds_flags & DF_NUMBERWRONG != 0 { COL_ERROR } else { COL_LIGHT };
            // (The number never changes, so it has no part in deciding
            // whether to redraw.)
            dr.text(
                dx + ts / 2,
                dy + ts / 2,
                ffi::FONT_VARIABLE,
                ts * 3 / 5,
                ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                ccol,
                &format!("{}", state.lights[state.at(x, y)]),
            );
        }
    } else {
        dr.rect(dx, dy, ts, ts, if ds_flags & DF_LIT != 0 { lit } else { COL_BACKGROUND });
        dr.rect_outline(dx, dy, ts, ts, COL_GRID);
        if ds_flags & DF_LIGHT != 0 {
            let lcol = if ds_flags & DF_OVERLAP != 0 { COL_ERROR } else { COL_LIGHT };
            dr.circle(dx + ts / 2, dy + ts / 2, ds.crad, lcol, COL_BLACK);
        } else if ds_flags & DF_IMPOSSIBLE != 0 && (ds_flags & DF_LIT == 0 || ui.draw_blobs_when_lit) {
            let rlen = ts / 4;
            dr.rect(dx + ts / 2 - rlen / 2, dy + ts / 2 - rlen / 2, rlen, rlen, COL_BLACK);
        }
    }

    if ds_flags & DF_CURSOR != 0 {
        let coff = ts / 8;
        dr.rect_outline(dx + coff, dy + coff, ts - coff * 2, ts - coff * 2, COL_CURSOR);
    }

    dr.update(dx, dy, ts, ts);
}

pub struct Lightup;

impl Game for Lightup {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Light Up";
    const WINHELP_TOPIC: &'static CStr = c"games.lightup";
    const HTMLHELP_TOPIC: &'static CStr = c"lightup";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const HAS_PREFS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[0].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        let name = match p.difficulty {
            2 => "Hard",
            1 => "Tricky",
            _ => "Easy",
        };
        Some((format!("{}x{} {}", p.w, p.h, name), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;
        let eatnum = |p: &mut &[u8]| {
            let n = atoi(p);
            *p = &p[digits(p)..];
            n
        };

        params.w = eatnum(&mut p);
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.h = eatnum(&mut p);
        }
        if let Some(rest) = p.strip_prefix(b"b") {
            p = rest;
            params.blackpc = eatnum(&mut p);
        }
        if let Some(rest) = p.strip_prefix(b"s") {
            p = rest;
            params.symm = eatnum(&mut p);
        } else if params.symm == SYMM_ROT4 && params.w != params.h {
            // A bare size such as 18x10 must not be left with a symmetry
            // it cannot have.
            params.symm = SYMM_ROT2;
        }
        params.difficulty = 0;
        // (Old parameters said `r` for what is now the hardest.)
        if let Some(rest) = p.strip_prefix(b"r") {
            params.difficulty = 2;
            p = rest;
        }
        if let Some(rest) = p.strip_prefix(b"d") {
            p = rest;
            params.difficulty = eatnum(&mut p);
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        if full {
            format!("{}x{}b{}s{}d{}", params.w, params.h, params.blackpc, params.symm, params.difficulty)
        } else {
            format!("{}x{}", params.w, params.h)
        }
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::String {
                name: c"%age of black squares",
                kw: None,
                value: format!("{}", params.blackpc),
            },
            ConfigItem::Choices {
                name: c"Symmetry",
                kw: None,
                names: c":None:2-way mirror:2-way rotational:4-way mirror:4-way rotational",
                kws: None,
                selected: params.symm,
            },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Tricky:Hard",
                kws: None,
                selected: params.difficulty,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            blackpc: atoi(cfg.string(2)),
            symm: cfg.choice(3),
            difficulty: cfg.choice(4),
        }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must be at least 2");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if full {
            if params.blackpc < 5 || params.blackpc > 100 {
                return Some(c"Percentage of black squares must be between 5% and 100%");
            }
            if params.w != params.h && params.symm == SYMM_ROT4 {
                return Some(c"4-fold symmetry is only available with square grids");
            }
            if (params.symm == SYMM_ROT4 || params.symm == SYMM_REF4) && params.w < 3 && params.h < 3 {
                return Some(c"Width or height must be at least 3 for 4-way symmetry");
            }
            if params.symm < 0 || params.symm >= SYMM_MAX {
                return Some(c"Unknown symmetry type");
            }
            if params.difficulty < 0 || params.difficulty > DIFFCOUNT {
                return Some(c"Unknown difficulty level");
            }
        }
        None
    }

    /// Makes the hardest puzzle it can that has one solution and is
    /// solved at the difficulty asked for: every black square is given
    /// its number, and then numbers are taken away for as long as that
    /// stays so. A puzzle that turns out to be solved at an easier
    /// difficulty too is thrown away.
    fn new_desc(params_in: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let mut params = params_in.clone();
        let mut news = State::new(&params);
        let wh = (params.w * params.h) as usize;

        // The order in which to try taking numbers away. (Made once,
        // since each use is on a different layout.)
        let mut numindices: Vec<i32> = (0..wh as i32).collect();
        rs.shuffle(&mut numindices);

        'good: loop {
            for _ in 0..MAX_GRIDGEN_TRIES {
                news.set_blacks(&params, rs);

                news.place_lights(rs);
                news.place_numbers();
                // Solve it as the C does, which also says which numbers
                // the solver had a use for.
                let mut whole = Quick::new(news.clone(), params.difficulty, false);
                let mut maxdepth = 0;
                if whole.solve_sub(0, &mut maxdepth) != 1 {
                    continue;
                }

                // Without the numbers the solver had no use for, if
                // that is still a good puzzle.
                let mut copys = whole.st;
                copys.strip_unused_nums();
                let mut taker = Quick::new(copys, params.difficulty, true);
                if !taker.good() {
                    taker = Quick::new(news.clone(), params.difficulty, true);
                    let good = taker.good();
                    debug_assert!(good);
                }

                // Take numbers away one at a time, putting back any the
                // puzzle turns out to need.
                taker.take(&numindices);
                news = taker.st;
                // Is the hardest puzzle to be had from this grid hard
                // enough?
                if params.difficulty > 0 && Quick::new(news.clone(), params.difficulty - 1, false).good() {
                    continue;
                }

                break 'good;
            }
            // No good puzzle in that many grids: try with more black
            // squares.
            if params.blackpc < 90 {
                params.blackpc += 5;
            }
        }

        NewDesc { desc: news.encode(), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let wh = params.w * params.h;
        let mut d = 0;
        let mut i = 0;
        while i < wh {
            match desc.get(d).copied().unwrap_or(0) {
                b'0'..=b'4' | b'B' => {}
                // (And the count below adds one more.)
                c @ b'a'..=b'z' => i += (c - b'a') as i32,
                0 => return Some(c"Game description shorter than expected"),
                _ => return Some(c"Invalid character in game description"),
            }
            d += 1;
            i += 1;
        }
        if d < desc.len() || i > wh {
            return Some(c"Game description longer than expected");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let mut ret = State::new(params);
        let mut desc = desc.iter().copied();
        let mut run = 0;

        for i in 0..ret.flags.len() {
            let mut c = 0;
            if run == 0 {
                c = desc.next().unwrap_or(0);
                if c.is_ascii_lowercase() {
                    run = c - b'a' + 1;
                }
            }
            if run > 0 {
                run -= 1;
                continue;
            }
            match c {
                b'0'..=b'4' => {
                    ret.flags[i] |= F_NUMBERED | F_BLACK;
                    ret.lights[i] = (c - b'0') as i32;
                }
                b'B' => ret.flags[i] |= F_BLACK,
                _ => panic!("Malformed desc."),
            }
        }
        assert!(desc.next().is_none(), "Over-long desc.");

        ret
    }

    fn solve(orig: &State, curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        // (A puzzle with several solutions is no trouble here: one the
        // player typed in, presumably.)
        let sflags = F_SOLVE_ALLOWRECURSE | F_SOLVE_DISCOUNTSETS;

        // From where the player is, which for such a puzzle may lead to
        // another answer; failing that, from the start.
        let mut solved = curr.clone();
        if solved.dosolve(sflags, &mut 0) <= 0 {
            solved = orig.clone();
            if solved.dosolve(sflags, &mut 0) <= 0 {
                return Err(c"Unable to find a solution to this puzzle.");
            }
        }

        let mut mv = String::from("S");
        for x in 0..curr.w {
            for y in 0..curr.h {
                let i = curr.at(x, y);
                let (oldflags, solvedflags) = (curr.flags[i], solved.flags[i]);
                if oldflags & F_LIGHT != solvedflags & F_LIGHT {
                    mv.push_str(&format!(";L{x},{y}"));
                } else if oldflags & F_IMPOSSIBLE != solvedflags & F_IMPOSSIBLE {
                    mv.push_str(&format!(";I{x},{y}"));
                }
            }
        }
        Ok(mv)
    }

    /// `L` is a light (as `O` looks too much like the number nought),
    /// `x` a square marked as not one and `.` a square that is lit.
    fn text_format(state: &State) -> String {
        let (w, h) = (state.w, state.h);
        let mut ret = String::with_capacity(((2 * h + 1) * (2 * w + 2)) as usize);

        for y in 0..=h {
            for x in 0..=w {
                ret.push('+');
                if x < w {
                    ret.push('-');
                }
            }
            ret.push('\n');
            if y < h {
                for x in 0..=w {
                    ret.push('|');
                    if x < w {
                        let i = state.at(x, y);
                        let (flags, lights) = (state.flags[i], state.lights[i]);
                        ret.push(if flags & F_BLACK != 0 {
                            if flags & F_NUMBERED != 0 {
                                (b'0' + lights as u8) as char
                            } else {
                                '#'
                            }
                        } else if flags & F_LIGHT != 0 {
                            'L'
                        } else if flags & F_IMPOSSIBLE != 0 {
                            'x'
                        } else if lights > 0 {
                            '.'
                        } else {
                            ' '
                        });
                    }
                }
                ret.push('\n');
            }
        }
        ret
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Boolean {
            name: c"Draw non-light marks even when lit",
            kw: Some(c"show-lit-blobs"),
            value: ui.draw_blobs_when_lit,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.draw_blobs_when_lit = cfg.boolean(0);
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: these read environment variables.
        let (visible, blobs) = unsafe {
            (
                ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0,
                // The old way of setting the preference.
                ffi::getenv_bool(c"LIGHTUP_LIT_BLOBS".as_ptr(), -1),
            )
        };
        Ui { cur_x: 0, cur_y: 0, cur_visible: visible, draw_blobs_when_lit: blobs != 0, extras: false }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        if new.completed {
            ui.cur_visible = false;
        }
        new.completed && !new.used_solve && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        let flags = state.flags[state.at(ui.cur_x, ui.cur_y)];

        if !ui.cur_visible {
            return c"";
        }
        if button == ffi::CURSOR_SELECT {
            if flags & (F_BLACK | F_IMPOSSIBLE) != 0 {
                return c"";
            }
            if flags & F_LIGHT != 0 {
                return c"Clear";
            }
            return c"Light";
        }
        if button == ffi::CURSOR_SELECT2 {
            if flags & (F_BLACK | F_LIGHT) != 0 {
                return c"";
            }
            if flags & F_IMPOSSIBLE != 0 {
                return c"Clear";
            }
            return c"Mark";
        }
        c""
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        #[derive(PartialEq)]
        enum Action {
            None,
            FlipLight,
            FlipImpossible,
        }
        // The app asks for new lights to be shown spreading, which
        // nothing else sends: everywhere else they light at once, as in
        // the C.
        if button == ffi::APP_EXTRAS_ON || button == ffi::APP_EXTRAS_OFF {
            let extras = button == ffi::APP_EXTRAS_ON;
            if ui.extras == extras {
                return Move::NoEffect;
            }
            ui.extras = extras;
            return Move::UiUpdate;
        }
        let mut action = Action::None;
        let (mut cx, mut cy) = (-1, -1);
        let mut nullret = Move::NoEffect;

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            if ui.cur_visible {
                nullret = Move::UiUpdate;
            }
            ui.cur_visible = false;
            let ds = ds.expect("a click needs a drawstate");
            cx = ds.square_at(x);
            cy = ds.square_at(y);
            action = if button == ffi::LEFT_BUTTON { Action::FlipLight } else { Action::FlipImpossible };
        } else if button == ffi::CURSOR_SELECT
            || button == ffi::CURSOR_SELECT2
            || button == b'i' as i32
            || button == b'I' as i32
        {
            if ui.cur_visible {
                // Only with the cursor showing, or there is no telling
                // which square it would change.
                cx = ui.cur_x;
                cy = ui.cur_y;
                action =
                    if button == ffi::CURSOR_SELECT { Action::FlipLight } else { Action::FlipImpossible };
            }
            ui.cur_visible = true;
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            nullret = move_cursor(
                button,
                &mut ui.cur_x,
                &mut ui.cur_y,
                state.w,
                state.h,
                false,
                Some(&mut ui.cur_visible),
            );
        } else {
            return Move::Unused;
        }

        if action == Action::None {
            return nullret;
        }
        if cx < 0 || cy < 0 || cx >= state.w || cy >= state.h {
            return nullret;
        }
        let flags = state.flags[state.at(cx, cy)];
        if flags & F_BLACK != 0 {
            return nullret;
        }
        // (As the C is built for a touch screen, where there is only
        // one button to be had easily: it goes round from empty to a
        // light to a mark, and the other goes round the other way.)
        let marked = flags & (F_IMPOSSIBLE | F_LIGHT) != 0;
        let c = if (action == Action::FlipLight) == marked { 'I' } else { 'L' };
        Move::Make(format!("{c}{cx},{cy}"))
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let mut mv = mv;

        if mv.is_empty() {
            return None;
        }

        while let Some(&c) = mv.first() {
            if c == b'S' {
                ret.used_solve = true;
                mv = &mv[1..];
            } else if c == b'L' || c == b'I' {
                let (x, rest) = scan_int(&mv[1..])?;
                let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                if x < 0 || y < 0 || x >= ret.w || y >= ret.h {
                    return None;
                }

                let i = ret.at(x, y);
                let flags = ret.flags[i];
                if flags & F_BLACK != 0 {
                    return None;
                }

                // A square cannot be both a light and marked as not one.
                if c == b'L' {
                    ret.flags[i] &= !F_IMPOSSIBLE;
                    ret.set_light(x, y, flags & F_LIGHT == 0);
                } else {
                    ret.set_light(x, y, false);
                    ret.flags[i] ^= F_IMPOSSIBLE;
                }
                mv = rest;
            } else {
                return None;
            }

            if let Some(rest) = mv.strip_prefix(b";") {
                mv = rest;
            } else if !mv.is_empty() {
                return None;
            }
        }
        if ret.grid_correct() {
            ret.completed = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 2;
        (tilesize * params.w + 2 * border, tilesize * params.h + 2 * border)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
        ds.crad = 3 * (tilesize - 1) / 8;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let background = fe.default_colour();
        ret[COL_BACKGROUND as usize * 3..][..3].copy_from_slice(&background);

        for i in 0..3 {
            ret[COL_BLACK as usize * 3 + i] = 0.0;
            ret[COL_LIGHT as usize * 3 + i] = 1.0;
            ret[COL_CURSOR as usize * 3 + i] = background[i] / 2.0;
            ret[COL_GRID as usize * 3 + i] = background[i] / 1.5;
        }

        ret[COL_ERROR as usize * 3..][..3].copy_from_slice(&[1.0, 0.25, 0.25]);
        ret[COL_LIT as usize * 3..][..3].copy_from_slice(&[1.0, 1.0, 0.0]);

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            tilesize: 0,
            crad: 0,
            w: state.w,
            h: state.h,
            flags: vec![u32::MAX; (state.w * state.h) as usize],
            started: false,
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        old: Option<&State>,
        state: &State,
        dir: i32,
        ui: &Ui,
        anim_time: f32,
        flash_time: f32,
    ) {
        let flashing = flash_time != 0.0 && (flash_time * 3.0 / FLASH_TIME) as i32 != 1;

        if !ds.started {
            dr.rect_outline(
                ds.coord(0) - 1,
                ds.coord(0) - 1,
                ds.tilesize * ds.w + 2,
                ds.tilesize * ds.h + 2,
                COL_GRID,
            );

            dr.update(0, 0, ds.tilesize * ds.w + 2 * ds.border(), ds.tilesize * ds.h + 2 * ds.border());
            ds.started = true;
        }

        // The app's own: while a move that placed lights is being shown,
        // a square they light is lit only once the light has got to it.
        let spreading =
            old.filter(|_| ui.extras && dir > 0 && anim_time > 0.0).map(|old| spread(old, state, anim_time));

        for x in 0..ds.w {
            for y in 0..ds.h {
                let mut ds_flags = tile_flags(state, ui, x, y, flashing);
                let i = (y * ds.w + x) as usize;
                if spreading.as_ref().is_some_and(|lit| !lit[i]) {
                    ds_flags &= !DF_LIT;
                }
                if ds_flags != ds.flags[i] {
                    ds.flags[i] = ds_flags;
                    tile_redraw(dr, ds, ui, state, x, y);
                }
            }
        }
    }

    fn anim_length(old: &State, new: &State, dir: i32, ui: &mut Ui) -> f32 {
        if !ui.extras || dir <= 0 {
            return 0.0;
        }
        // As long as the light takes to get down its longest corridor.
        let mut longest = 0;
        for (x, y) in new_lights(old, new) {
            for step in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
                longest = longest.max(corridor(new, x, y, step));
            }
        }
        (longest as f32 * SPREAD_STEP).min(SPREAD_LONGEST)
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !old.used_solve && !new.used_solve {
            FLASH_TIME
        } else {
            0.0
        }
    }

    fn cursor_location(
        ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        ui.cur_visible.then(|| (ds.coord(ui.cur_x), ds.coord(ui.cur_y), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

crate::export_game!(lightup, Lightup);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): every bulb flares,
// and its light runs off down the corridors as far as the walls.

use crate::celebrate as party;

fn scene_length(_state: &State) -> f32 {
    3.4
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    if ts < 6.0 {
        return;
    }
    let centre = |x: i32, y: i32| (ds.coord(x) as f32 + ts / 2.0, ds.coord(y) as f32 + ts / 2.0);
    let flag = |x: i32, y: i32| state.flags[(y * state.w + x) as usize];
    for y in 0..state.h {
        for x in 0..state.w {
            if flag(x, y) & F_LIGHT == 0 {
                continue;
            }
            let seed = (y * state.w + x) as u32;
            let (cx, cy) = centre(x, y);
            // The bulbs come on in a ripple from the top left corner.
            let on = 0.05 * (x + y) as f32;
            let since = t - on;
            if since < 0.0 {
                continue;
            }
            // Light runs down each corridor: three beads, one after another.
            for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
                let mut run = 0;
                let (mut px, mut py) = (x + dx, y + dy);
                while px >= 0 && py >= 0 && px < state.w && py < state.h && flag(px, py) & F_BLACK == 0 {
                    run += 1;
                    px += dx;
                    py += dy;
                }
                if run == 0 {
                    continue;
                }
                let far = run as f32 * ts;
                for bead in 0..3 {
                    let s = (since - 0.25 * bead as f32) * ts * 7.0;
                    if s > 0.0 && s < far {
                        let r = (ts * 0.13 * (1.0 - 0.6 * s / far)).max(1.0);
                        let (bx, by) = (cx + dx as f32 * s, cy + dy as f32 * s);
                        dr.circle(bx as i32, by as i32, r as i32, party::WHITE, party::ORANGE);
                    }
                }
            }
            // The flare: rays that open and close, twice.
            let flare = party::phase(since % 1.3, 0.0, 0.7);
            party::glint(dr, cx, cy, ts * 0.85, flare, party::WHITE);
            party::burst(dr, cx, cy, ts * 0.9, party::phase(since, 0.0, 0.6), 8, seed, party::GOLD);
        }
    }
    dr.update(0, 0, state.w * ds.tilesize + 2 * ds.border(), state.h * ds.tilesize + 2 * ds.border());
}

pub static SCENE: party::Scene = crate::scene!(c"Light Up", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_lightup: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_lightup) }
    }

    const KEYS: &str = "iI";

    fn params(text: &str) -> Params {
        let mut p = Lightup::default_params();
        Lightup::decode_params(&mut p, text.as_bytes());
        p
    }

    /// The C's parameters for that text, handed to `f`.
    fn with_c_params<T>(text: &str, f: impl FnOnce(*mut ffi::game_params) -> T) -> T {
        unsafe {
            let g = &c().0;
            let p = g.default_params.unwrap()();
            let text = alloc::ffi::CString::new(text).unwrap();
            g.decode_params.unwrap()(p, text.as_ptr());
            let out = f(p);
            g.free_params.unwrap()(p);
            out
        }
    }

    /// A description as the C makes it.
    fn c_desc(text: &str, seed: &str) -> String {
        with_c_params(text, |p| unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let mut aux: *mut c_char = core::ptr::null_mut();
            let desc = c().0.new_desc.unwrap()(p, rs as *mut _, &mut aux, false);
            let out = CStr::from_ptr(desc).to_str().unwrap().into();
            free(desc as *mut c_void);
            cref_random_free(rs);
            out
        })
    }

    /// The same from the Rust.
    fn rust_desc(text: &str, seed: &str) -> String {
        let p = params(text);
        assert_eq!(Lightup::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Lightup::new_desc(&p, &mut rs, false);
        assert_eq!(Lightup::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        made.desc
    }

    /// What the C says of parameters.
    fn c_validate_params(text: &str, full: bool) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let err = c().0.validate_params.unwrap()(p, full);
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    /// What the C says of a description.
    fn c_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let err = c().0.validate_desc.unwrap()(p, desc.as_ptr());
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    /// Two sessions, C and Rust, on a description written by hand.
    fn sessions_with_desc(p: &str, desc: &str) -> (Session, Session) {
        let make = |game: &'static GameTable| {
            let mut s = Session::new(game, Some(p), "handwritten");
            let save = String::from_utf8(s.save()).unwrap();
            let mut edited = String::new();
            for line in save.lines() {
                if line.starts_with("DESC ") {
                    edited.push_str(&format!("DESC    :{}:{desc}\n", desc.len()));
                } else if !line.starts_with("AUXINFO ") {
                    edited.push_str(line);
                    edited.push('\n');
                }
            }
            s.load(edited.as_bytes()).unwrap();
            s
        };
        (make(c()), make(&lightup))
    }

    #[test]
    fn matches_c_on_presets() {
        for i in 0..PRESETS.len() {
            let p = Lightup::encode_params(&PRESETS[i], true);
            for seed in 0..3 {
                compare(c(), &lightup, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("2x2b20s0d0", 6),
            ("3x3b20s3d0", 6),
            ("5x5b30s4d1", 6),
            ("5x3b20s1d0", 6),
            ("4x9b25s2d1", 6),
            ("7x7b20s4d2", 6),
            ("8x8b20s4d0", 4),
            ("9x9b35s3d1", 4),
            ("12x8b10s0d2", 4),
            ("6x6b100s0d0", 3),
            ("15x15b20s2d1", 3),
            ("20x20b20s2d0", 2),
            ("18x10", 2),
            ("25x25b20s4d2", 1),
            ("30x30b20s2d1", 1),
            ("40x40b20s2d0", 1),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["2x2b20s0d0", "3x5b20s1d1", "5x3b40s2d0", "6x6b20s4d1", "9x4b15s0d2", "12x12b30s3d0"] {
            for seed in 0..3 {
                compare(c(), &lightup, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "7x7b20s4d0",
            "7",
            "7x9",
            "18x10",
            "1x5",
            "5x1",
            "0x0",
            "2x2",
            "2x2s3",
            "2x2s4",
            "2x3s3",
            "3x2s4",
            "5x5b4",
            "5x5b5",
            "5x5b100",
            "5x5b101",
            "5x7s4",
            "5x5s5",
            "5x5s-1",
            "5x5d2",
            "5x5d3",
            "5x5d-1",
            "5x5r",
            "5x5rd1",
            "5x5b",
            "-5x5",
            "5x-5",
            "x5",
            "100000x100000",
        ] {
            for full in [false, true] {
                let ours =
                    Lightup::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        for (p, desc) in [
            ("3x3", "i"),
            ("3x3", "d4d"),
            ("3x3", "h"),
            ("3x3", "j"),
            ("3x3", "ia"),
            ("3x3", "i0"),
            ("3x3", "d5d"),
            ("3x3", "dSd"),
            ("3x3", "dbd"),
            ("3x3", "BBBBBBBBB"),
            ("3x3", "BBBBBBBB"),
            ("3x3", "BBBBBBBBBB"),
            ("3x3", "012340123"),
            ("3x3", "hB"),
            ("3x3", "Bh"),
            ("3x3", "z"),
            ("3x3", ""),
            ("3x3", "d 4d"),
            ("6x6", "zj"),
            ("6x6", "zzz"),
            ("6x6", "z4i"),
        ] {
            let ours =
                Lightup::validate_desc(&params(p), desc.as_bytes()).map(|e| e.to_str().unwrap().into());
            assert_eq!(ours, c_validate_desc(p, desc.as_bytes()), "{p}:{desc}");
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        let cases = [
            // No black squares at all: two answers.
            ("2x2b20s0d0", "d"),
            ("3x3", "i"),
            // Nothing but black squares: finished before it starts.
            ("2x2b20s0d0", "BBBB"),
            ("3x3", "012340123"),
            // One answer.
            ("3x3", "d4d"),
            ("2x2b20s0d0", "1c"),
            ("2x2b20s0d0", "aBb"),
            ("4x3", "e4f"),
            ("3x3", "aBaBaBaBa"),
            // No answer: a corner has only two squares beside it.
            ("2x2b20s0d0", "4c"),
            ("3x3", "3h"),
            ("3x3", "aBa4aBc"),
            // Others.
            ("3x3", "d0d"),
            ("2x2b20s0d0", "a2b"),
            ("3x3", "0h"),
            ("3x3", "d1d"),
            ("3x3", "2g1"),
            ("3x3", "c3e"),
            ("4x3", "a1b2c0c"),
            ("4x3", "l"),
        ];
        for (p, desc) in cases {
            for script in 0..3 {
                let (mut theirs, mut ours) = sessions_with_desc(p, desc);
                theirs.solve();
                ours.solve();
                theirs.run(script, 150, KEYS);
                ours.run(script, 150, KEYS);
                theirs.solve();
                ours.solve();
                theirs.run(script + 10, 40, KEYS);
                ours.run(script + 10, 40, KEYS);
                assert_same(&format!("{p}:{desc} script {script}"), &theirs.transcript(), &ours.transcript());
                assert_eq!(theirs.status(), ours.status(), "{p}:{desc}");
            }
        }
    }

    #[test]
    fn a_new_light_is_shown_spreading_only_for_the_app() {
        // The app's own; the original has nothing like it.
        // . . # . .
        // . . . . .
        // # . . . .
        let state = game("5x3", "bBgBd");
        let after = played(&state, "L3,0");
        let mut ui = Lightup::new_ui(Some(&state));
        assert_eq!(Lightup::anim_length(&state, &after, 1, &mut ui), 0.0);
        assert!(matches!(
            Lightup::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_ON),
            Move::UiUpdate
        ));
        assert!(matches!(
            Lightup::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_ON),
            Move::NoEffect
        ));
        // The longest corridor from the light is two squares, downwards.
        let time = Lightup::anim_length(&state, &after, 1, &mut ui);
        assert_eq!(time, 2.0 * SPREAD_STEP);
        let lit = |t: f32| {
            let lit = spread(&state, &after, t);
            (0..15).filter(|&i| lit[i]).collect::<Vec<_>>()
        };
        assert_eq!(lit(0.0), [3]);
        assert_eq!(lit(1.5 * SPREAD_STEP), [3, 4, 8]);
        assert_eq!(lit(time), [3, 4, 8, 13]);
        // A second light leaves what the first lit as it is meanwhile.
        let both = played(&after, "L0,1");
        let lit = spread(&after, &both, 0.0);
        assert_eq!((0..15).filter(|&i| lit[i]).collect::<Vec<_>>(), [3, 4, 5, 8, 13]);
        // Taking a light away, and an undo, are shown at once.
        assert_eq!(Lightup::anim_length(&after, &state, 1, &mut ui), 0.0);
        assert_eq!(Lightup::anim_length(&after, &state, -1, &mut ui), 0.0);
        // A very long corridor is lit in a fixed time all the same.
        let long = game("30x1", "zd");
        let lit_long = played(&long, "L0,0");
        assert_eq!(Lightup::anim_length(&long, &lit_long, 1, &mut ui), SPREAD_LONGEST);
        assert!(spread(&long, &lit_long, SPREAD_LONGEST).iter().all(|&l| l));

        assert!(matches!(
            Lightup::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_OFF),
            Move::UiUpdate
        ));
        assert_eq!(Lightup::anim_length(&state, &after, 1, &mut ui), 0.0);
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Lightup::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Lightup::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Lightup::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// The number of solutions the solver finds at a difficulty (-1 if
    /// it gives up), and the grid it leaves.
    fn solved(p: &str, desc: &str, difficulty: i32) -> (i32, String) {
        let mut s = game(p, desc);
        let n = s.dosolve(flags_from_difficulty(difficulty), &mut 0);
        (n, Lightup::text_format(&s))
    }

    #[test]
    fn a_number_that_needs_every_square_gets_its_lights() {
        let (n, grid) = solved("3x3", "d4d", 0);
        assert_eq!(n, 1);
        assert_eq!(grid, "+-+-+-+\n|.|L|.|\n+-+-+-+\n|L|4|L|\n+-+-+-+\n|.|L|.|\n+-+-+-+\n");
    }

    #[test]
    fn a_full_number_rules_out_the_squares_beside_it() {
        // The nought leaves the corner as the only square that can light
        // the two beside it.
        let mut s = game("3x3", "a0g");
        assert!(s.try_solve_number(1, 0, s.flags[1], s.lights[1]));
        assert_ne!(s.flags[0] & F_IMPOSSIBLE, 0);
        assert_ne!(s.flags[2] & F_IMPOSSIBLE, 0);
        assert_ne!(s.flags[4] & F_IMPOSSIBLE, 0);
        assert_ne!(s.flags[1] & F_NUMBERUSED, 0);
        // And nothing more to say the second time.
        assert!(!s.try_solve_number(1, 0, s.flags[1], s.lights[1]));
    }

    #[test]
    fn a_square_only_one_square_can_light_gets_it() {
        // A corner walled in: only a light on it lights it.
        let mut s = game("3x3", "aBaBe");
        assert!(s.try_solve_light(0, 0, s.flags[0], s.lights[0]));
        assert_ne!(s.flags[0] & F_LIGHT, 0);
        assert_eq!(s.nlights, 1);
        assert!(!s.try_solve_light(0, 0, s.flags[0], s.lights[0]));
    }

    #[test]
    fn lights_shine_as_far_as_a_black_square() {
        let s = played(&game("5x3", "bBgBd"), "L3,0");
        assert_eq!(
            Lightup::text_format(&s),
            "+-+-+-+-+-+\n| | |#|L|.|\n+-+-+-+-+-+\n| | | |.| |\n+-+-+-+-+-+\n|#| | |.| |\n+-+-+-+-+-+\n"
        );
        // And go out again.
        let s = played(&s, "L3,0");
        assert!(s.lights.iter().all(|&l| l == 0));
        assert_eq!(s.nlights, 0);
    }

    #[test]
    fn solver_tells_one_answer_from_several_from_none() {
        assert_eq!(solved("3x3", "d4d", 0).0, 1);
        // An empty grid has two answers, which only guessing finds.
        assert_eq!(solved("2x2", "d", 0).0, -1);
        assert_eq!(solved("2x2", "d", 1).0, -1);
        assert_eq!(solved("2x2", "d", 2).0, 2);
        assert_eq!(solved("3x3", "d0d", 2).0, 2);
        // A corner has only two squares beside it.
        assert_eq!(solved("2x2", "4c", 2).0, 0);
        // (Without guessing it is only seen that nothing more follows.)
        assert_eq!(solved("3x3", "3h", 0).0, -1);
        assert_eq!(solved("3x3", "3h", 2).0, 0);
        assert_eq!(solved("2x2", "BBBB", 0).0, 1);
    }

    #[test]
    fn generated_puzzles_have_the_asked_difficulty() {
        for (p, difficulty) in [("7x7b20s4", 0), ("7x7b20s4", 1), ("7x7b20s4", 2), ("10x10b20s2", 2)] {
            for seed in 0..5 {
                let full = format!("{p}d{difficulty}");
                let desc = rust_desc(&full, &format!("level{seed}"));
                let state = game(&full, &desc);
                assert!(state.clone().puzzle_is_good(difficulty), "{full}:{desc}");
                if difficulty > 0 {
                    assert!(!state.clone().puzzle_is_good(difficulty - 1), "{full}:{desc}");
                }
                // Every number left is needed.
                for i in 0..state.flags.len() {
                    if state.flags[i] & F_NUMBERED != 0 {
                        let mut without = state.clone();
                        without.flags[i] &= !F_NUMBERED;
                        without.lights[i] = 0;
                        assert!(!without.puzzle_is_good(difficulty), "{full}:{desc} square {i}");
                    }
                }
            }
        }
    }

    /// The clue layout of a random board that is a good puzzle.
    fn random_good(p: &str, seed: &str) -> Option<(State, Vec<i32>)> {
        let params = params(p);
        let seed_c = alloc::ffi::CString::new(seed).unwrap();
        let rs = unsafe { cref_random_new(seed_c.as_ptr() as *const c_char, seed.len() as c_int) };
        let rsr = unsafe { &mut *rs };
        let mut st = State::new(&params);
        let mut order: Vec<i32> = (0..(params.w * params.h)).collect();
        rsr.shuffle(&mut order);
        let mut found = None;
        for _ in 0..20 {
            st.set_blacks(&params, rsr);
            st.place_lights(rsr);
            st.place_numbers();
            if st.puzzle_is_good(params.difficulty) {
                found = Some((st, order));
                break;
            }
        }
        unsafe { cref_random_free(rs) };
        found
    }

    /// Whether a grid with all its numbers is a good puzzle is the first
    /// thing asked of each one, and most are not.
    #[test]
    fn random_grids_are_judged_as_by_the_solver() {
        let (mut good, mut bad) = (0, 0);
        for p in ["4x4b20s0", "6x6b30s4", "7x9b25s1", "10x10b20s2", "10x10b40s3", "15x15b30s0", "25x25b45s4"]
        {
            for difficulty in 0..=2 {
                let full = format!("{p}d{difficulty}");
                let params = params(&full);
                let seed = alloc::ffi::CString::new(full.clone()).unwrap();
                let rs = unsafe { cref_random_new(seed.as_ptr() as *const c_char, full.len() as c_int) };
                let rsr = unsafe { &mut *rs };
                let mut st = State::new(&params);
                for n in 0..40 {
                    st.set_blacks(&params, rsr);
                    st.place_lights(rsr);
                    assert!(st.grid_lit() && !st.grid_overlap());
                    st.place_numbers();
                    let fast = Quick::new(st.clone(), difficulty, true).good();
                    let mut quick = Quick::new(st.clone(), difficulty, false);
                    let (mut qdepth, mut depth) = (0, 0);
                    let nsol = quick.solve_sub(0, &mut qdepth);
                    st.unplace_lights();
                    assert_eq!(
                        nsol,
                        st.dosolve(flags_from_difficulty(difficulty), &mut depth),
                        "{full} grid {n}"
                    );
                    assert_eq!(qdepth, depth, "{full} grid {n}");
                    assert_eq!(quick.st.flags, st.flags, "{full} grid {n}");
                    assert_eq!(quick.st.lights, st.lights, "{full} grid {n}");
                    assert_eq!(fast, nsol == 1, "{full} grid {n}");
                    if fast {
                        good += 1;
                    } else {
                        bad += 1;
                    }
                }
                unsafe { cref_random_free(rs) };
            }
        }
        assert!(good > 50 && bad > 50, "{good} {bad}");
    }

    /// As far as the rules alone get from the numbers on a board: which
    /// squares hold lights, and which could still take one.
    fn rules_alone(st: &State, difficulty: i32) -> (Vec<bool>, Vec<bool>) {
        let mut st = st.clone();
        st.unplace_lights();
        let mut maxdepth = 0;
        st.dosolve(flags_from_difficulty(difficulty) & !F_SOLVE_ALLOWRECURSE, &mut maxdepth);
        summary(&st)
    }

    fn summary(st: &State) -> (Vec<bool>, Vec<bool>) {
        let n = st.flags.len();
        (
            (0..n).map(|i| st.flags[i] & F_LIGHT != 0).collect(),
            (0..n).map(|i| could_place_light(st.flags[i], st.lights[i])).collect(),
        )
    }

    /// Taking each number away with the reasons kept gives the answer
    /// that solving afresh does, and leaves what solving afresh leaves.
    #[test]
    fn numbers_are_taken_away_as_by_solving_afresh() {
        let mut boards = 0;
        for (p, seeds) in [
            ("5x5b20s0", 12),
            ("7x7b20s4", 12),
            ("8x6b10s1", 8),
            ("9x9b35s2", 8),
            ("12x12b20s0", 6),
            ("14x14b15s2", 4),
            ("16x12b25s1", 4),
            ("20x20b20s4", 2),
        ] {
            for difficulty in 0..=2 {
                for seed in 0..seeds {
                    let full = format!("{p}d{difficulty}");
                    let Some((start, order)) = random_good(&full, &format!("take{seed}")) else {
                        continue;
                    };
                    boards += 1;
                    let mut plain = start.clone();
                    let mut taker = Quick::new(start.clone(), difficulty, true);
                    assert!(taker.good());
                    assert_eq!(
                        summary(&taker.st),
                        rules_alone(&plain, difficulty),
                        "{full} {seed} at the start"
                    );
                    for &index in &order {
                        let i = index as usize;
                        if plain.flags[i] & F_NUMBERED == 0 {
                            continue;
                        }
                        let mut without = plain.clone();
                        without.lights[i] = 0;
                        without.flags[i] &= !F_NUMBERED;
                        let good = without.clone().puzzle_is_good(difficulty);
                        assert_eq!(taker.remove(i), good, "{full} {seed} square {i}");
                        if good {
                            plain = without;
                        }
                        assert_eq!(taker.st.encode(), plain.encode(), "{full} {seed} square {i}");
                        assert_eq!(
                            summary(&taker.st),
                            rules_alone(&plain, difficulty),
                            "{full} {seed} after square {i}"
                        );
                    }
                    // And all in one go.
                    let mut all = Quick::new(start.clone(), difficulty, true);
                    assert!(all.good());
                    all.take(&order);
                    assert_eq!(all.st.encode(), plain.encode(), "{full} {seed}");
                }
            }
        }
        assert!(boards > 80, "{boards}");
    }

    #[test]
    fn black_squares_follow_the_symmetry() {
        for (p, w, h) in [("8x8b20s1", 8, 8), ("9x7b20s2", 9, 7), ("9x9b20s3", 9, 9), ("9x9b20s4", 9, 9)] {
            let p = params(p);
            for seed in 0..5 {
                let mut rs = RandomState::new(format!("symm{seed}").as_bytes());
                let mut s = State::new(&p);
                s.set_blacks(&p, &mut rs);
                let black = |x: i32, y: i32| s.flags[s.at(x, y)] & F_BLACK != 0;
                assert!(s.flags.iter().any(|&f| f & F_BLACK != 0));
                for y in 0..h {
                    for x in 0..w {
                        let b = black(x, y);
                        match p.symm {
                            SYMM_REF2 => assert_eq!(b, black(x, h - 1 - y)),
                            SYMM_ROT2 => assert_eq!(b, black(w - 1 - x, h - 1 - y)),
                            SYMM_REF4 => {
                                assert_eq!(b, black(w - 1 - x, y));
                                assert_eq!(b, black(x, h - 1 - y));
                            }
                            _ => assert_eq!(b, black(w - 1 - y, x)),
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn placed_lights_light_everything_and_not_each_other() {
        for (p, seeds) in [("7x7b20s0", 20), ("15x9b10s0", 10), ("30x30b25s0", 3), ("6x6b100s0", 1)] {
            let p = params(p);
            for seed in 0..seeds {
                let mut rs = RandomState::new(format!("lights{seed}").as_bytes());
                let mut s = State::new(&p);
                s.set_blacks(&p, &mut rs);
                s.place_lights(&mut rs);
                assert!(s.grid_lit() && !s.grid_overlap());
                s.place_numbers();
                assert!(s.grid_correct());
                assert_eq!(s.nlights as usize, s.flags.iter().filter(|&&f| f & F_LIGHT != 0).count());
            }
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h, blackpc, symm, difficulty) in
            [("7x7b20s4d0", 7, 7, 20, 4, 0), ("18x10b35s1d2", 18, 10, 35, 1, 2), ("5x6b5s0d1", 5, 6, 5, 0, 1)]
        {
            let p = params(text);
            assert_eq!(p, Params { w, h, blackpc, symm, difficulty });
            assert_eq!(Lightup::encode_params(&p, true), text);
            assert_eq!(Lightup::encode_params(&p, false), format!("{w}x{h}"));
        }
        // A size alone keeps the rest, but for a symmetry it cannot have.
        let mut p = Params { w: 9, h: 9, blackpc: 30, symm: SYMM_ROT4, difficulty: 2 };
        Lightup::decode_params(&mut p, b"18x10");
        assert_eq!(p, Params { w: 18, h: 10, blackpc: 30, symm: SYMM_ROT2, difficulty: 0 });
        // The old way of asking for the hardest.
        assert_eq!(params("7x7r").difficulty, 2);
        // A width alone leaves the height as it was.
        assert_eq!((params("9").w, params("9").h), (9, 7));
    }

    #[test]
    fn presets_are_valid() {
        let mut names = Vec::new();
        for i in 0.. {
            let Some((name, p)) = Lightup::fetch_preset(i) else {
                break;
            };
            assert_eq!(Lightup::validate_params(&p, true), None);
            names.push(name);
        }
        assert_eq!(names.len(), 9);
        assert_eq!(names[0], "7x7 Easy");
        assert_eq!(names[4], "10x10 Tricky");
        assert_eq!(names[8], "14x14 Hard");
        assert!(Lightup::fetch_preset(-1).is_none());
    }

    #[test]
    fn descriptions_are_read_as_written() {
        let s = game("4x3", "a1b2c0c");
        let kinds: Vec<u32> = s.flags.iter().map(|&f| f & (F_BLACK | F_NUMBERED)).collect();
        let (b, n) = (F_BLACK, F_BLACK | F_NUMBERED);
        assert_eq!(kinds, [0, n, 0, 0, n, 0, 0, 0, n, 0, 0, 0]);
        assert_eq!(s.lights, [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(game("2x2", "aBb").flags, [0, b, 0, 0]);
        // A run of more than 26 white squares takes two letters.
        let s = game("6x6", "zB3h");
        assert_eq!(s.flags.iter().position(|&f| f != 0), Some(26));
        assert_eq!(s.lights[27], 3);
    }

    #[test]
    fn long_runs_are_written_in_pieces() {
        for desc in ["zdBe", "zj", "zB3h", "Bz4h", "yBzb1b2a0"] {
            let wh = desc
                .bytes()
                .map(|c| if c.is_ascii_lowercase() { (c - b'a' + 1) as i32 } else { 1 })
                .sum::<i32>();
            let p = format!("{}x{}", wh / 6, 6);
            assert_eq!(game(&p, desc).encode(), desc);
        }
    }

    #[test]
    fn moves_place_lights_and_marks_and_finish_the_game() {
        let start = game("3x3", "d4d");
        let s = played(&start, "L1,0;L0,1;L2,1");
        assert!(!s.completed);
        assert_eq!(s.nlights, 3);
        let s = played(&s, "L1,2");
        assert!(s.completed && !s.used_solve);
        assert_eq!(Lightup::status(&s), 1);
        // A mark where a light was takes the light away.
        let t = played(&s, "I1,2");
        assert_eq!(t.flags[7], F_IMPOSSIBLE);
        assert_eq!(t.nlights, 3);
        // And a light where a mark was takes the mark away.
        let t = played(&t, "L1,2");
        assert_eq!(t.flags[7], F_LIGHT);
        // A mark goes on and comes off.
        let t = played(&start, "I0,0");
        assert_eq!(t.flags[0], F_IMPOSSIBLE);
        assert_eq!(played(&t, "I0,0").flags[0], 0);
    }

    #[test]
    fn solve_gives_the_whole_answer() {
        let start = game("3x3", "d4d");
        let wrong = played(&start, "L0,0;I1,0");
        let mv = Lightup::solve(&start, &wrong, None).unwrap();
        let s = played(&wrong, &mv);
        assert!(s.completed && s.used_solve);
        assert_eq!(s.nlights, 4);
        assert_eq!(
            Lightup::solve(&game("2x2", "4c"), &game("2x2", "4c"), None).unwrap_err(),
            c"Unable to find a solution to this puzzle."
        );
    }

    #[test]
    fn bad_moves_are_refused() {
        let s = game("3x3", "d4d");
        for mv in
            ["", "L", "L1", "L1,", "L3,0", "L0,3", "L-1,0", "L1,1", "I1,1", "X0,0", "L0,0,", "L0,0 ", "L0;0"]
        {
            assert!(Lightup::execute_move(&s, mv.as_bytes()).is_none(), "{mv:?}");
        }
        for mv in ["S", "S;L0,0", "L0,0;", "L 0, 0", "L+0,+0", "L00,000", "SL0,0", "I0,0;S"] {
            assert_eq!(
                Lightup::execute_move(&s, mv.as_bytes()).is_some(),
                c_accepts_move("3x3", "d4d", mv),
                "{mv:?}"
            );
        }
    }

    /// Whether the C takes a move on a new game.
    fn c_accepts_move(p: &str, desc: &str, mv: &str) -> bool {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mv = alloc::ffi::CString::new(mv).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let next = g.execute_move.unwrap()(state, mv.as_ptr());
            let ok = !next.is_null();
            if ok {
                g.free_game.unwrap()(next);
            }
            g.free_game.unwrap()(state);
            ok
        })
    }

    fn ui() -> Ui {
        Ui { cur_x: 0, cur_y: 0, cur_visible: false, draw_blobs_when_lit: true, extras: false }
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        DrawState {
            tilesize,
            crad: 3 * (tilesize - 1) / 8,
            w: state.w,
            h: state.h,
            flags: vec![u32::MAX; (state.w * state.h) as usize],
            started: false,
        }
    }

    #[test]
    fn clicks_go_round_empty_light_mark() {
        let mut s = game("3x3", "d4d");
        let ds = drawstate(&s, 32);
        let mut ui = ui();
        // The middle of the top left square.
        let (x, y) = (ds.coord(0) + 16, ds.coord(0) + 16);
        for expect in ["L0,0", "I0,0", "I0,0"] {
            let mv = Lightup::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON);
            assert_eq!(mv, Move::Make(expect.into()));
            s = played(&s, expect);
        }
        assert_eq!(s.flags[0], 0);
        // The other button goes round the other way.
        for expect in ["I0,0", "L0,0", "L0,0"] {
            let mv = Lightup::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::RIGHT_BUTTON);
            assert_eq!(mv, Move::Make(expect.into()));
            s = played(&s, expect);
        }
        assert_eq!(s.flags[0], 0);
        // Black squares and the border take no clicks.
        let mid = ds.coord(1) + 16;
        assert_eq!(
            Lightup::interpret_move(&s, &mut ui, Some(&ds), mid, mid, ffi::LEFT_BUTTON),
            Move::NoEffect
        );
        assert_eq!(Lightup::interpret_move(&s, &mut ui, Some(&ds), 2, 2, ffi::LEFT_BUTTON), Move::NoEffect);
        assert_eq!(
            Lightup::interpret_move(&s, &mut ui, Some(&ds), 5000, 20, ffi::LEFT_BUTTON),
            Move::NoEffect
        );
    }

    #[test]
    fn the_cursor_moves_and_acts() {
        let s = game("3x3", "d4d");
        let ds = drawstate(&s, 32);
        let mut ui = ui();
        // The first press only shows the cursor.
        assert_eq!(Lightup::interpret_move(&s, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT), Move::NoEffect);
        assert!(ui.cur_visible);
        assert_eq!(Lightup::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"Light");
        assert_eq!(Lightup::current_key_label(&ui, &s, ffi::CURSOR_SELECT2), c"Mark");
        assert_eq!(
            Lightup::interpret_move(&s, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT),
            Move::Make("L0,0".into())
        );
        assert_eq!(
            Lightup::interpret_move(&s, &mut ui, Some(&ds), 0, 0, b'i' as i32),
            Move::Make("I0,0".into())
        );
        let lit = played(&s, "L0,0");
        assert_eq!(Lightup::current_key_label(&ui, &lit, ffi::CURSOR_SELECT), c"Clear");
        assert_eq!(Lightup::current_key_label(&ui, &lit, ffi::CURSOR_SELECT2), c"");
        let marked = played(&s, "I0,0");
        assert_eq!(Lightup::current_key_label(&ui, &marked, ffi::CURSOR_SELECT), c"");
        assert_eq!(Lightup::current_key_label(&ui, &marked, ffi::CURSOR_SELECT2), c"Clear");

        assert_eq!(Lightup::interpret_move(&s, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(Lightup::interpret_move(&s, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 1));
        // On the black square there is nothing to do.
        assert_eq!(Lightup::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"");
        assert_eq!(Lightup::interpret_move(&s, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT), Move::NoEffect);
        assert_eq!(Lightup::cursor_location(&ui, &ds, &s, &params("3x3")), Some((48, 48, 32, 32)));
        // A click hides the cursor.
        assert_eq!(Lightup::interpret_move(&s, &mut ui, Some(&ds), 2, 2, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(!ui.cur_visible);
        assert_eq!(Lightup::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"");
        assert_eq!(Lightup::interpret_move(&s, &mut ui, Some(&ds), 0, 0, b'x' as i32), Move::Unused);
    }

    #[test]
    fn wrong_numbers_and_overlaps_are_flagged() {
        let s = played(&game("3x3", "d1d"), "L1,0;L0,1");
        let ui = ui();
        // Two lights beside a one.
        assert_ne!(tile_flags(&s, &ui, 1, 1, false) & DF_NUMBERWRONG, 0);
        assert_eq!(tile_flags(&played(&s, "L0,1"), &ui, 1, 1, false) & DF_NUMBERWRONG, 0);
        // A four with a square beside it marked cannot be met.
        let s = played(&game("3x3", "d4d"), "I1,0");
        assert_ne!(tile_flags(&s, &ui, 1, 1, false) & DF_NUMBERWRONG, 0);
        // Two lights in one row.
        let s = played(&game("3x3", "i"), "L0,0;L2,0");
        assert_eq!(tile_flags(&s, &ui, 0, 0, false), DF_LIT | DF_LIGHT | DF_OVERLAP);
        assert_eq!(tile_flags(&s, &ui, 1, 0, true), DF_LIT | DF_FLASH);
        assert_eq!(tile_flags(&s, &ui, 1, 1, false), 0);
    }

    #[test]
    fn config_round_trips() {
        let p = params("9x6b25s1d2");
        let items = Lightup::configure(&p);
        assert_eq!(items.len(), 5);
        match &items[2] {
            ConfigItem::String { value, .. } => assert_eq!(value, "25"),
            _ => panic!(),
        }
        match &items[3] {
            ConfigItem::Choices { selected, .. } => assert_eq!(*selected, 1),
            _ => panic!(),
        }
    }
}
