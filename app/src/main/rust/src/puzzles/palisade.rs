//! Palisade: divide the grid into regions of equal size, given how many
//! of some squares' edges are region boundaries.
//!
//! Ported from `palisade.c` in Simon Tatham's Portable Puzzle Collection.

use crate::divvy::divvy_rectangle;
use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;

const PREF_CURSOR_MODE: usize = 0;
const PREF_CLEAR_COMPLETE_REGIONS: usize = 1;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    /// The size of every region.
    k: i32,
}

/// A square with no clue.
const EMPTY: i8 = -1;

#[derive(Clone)]
pub struct State {
    params: Params,
    /// These never change, so every state of a game shares them.
    clues: Rc<Vec<i8>>,
    /// For each square, which of its edges are drawn in (the low four
    /// bits) and which are marked as certainly not edges (the high four).
    borders: Vec<u8>,
    completed: bool,
    cheated: bool,
}

const PRESETS: [Params; 4] = [
    Params { w: 5, h: 5, k: 5 },
    Params { w: 8, h: 6, k: 6 },
    Params { w: 10, h: 8, k: 8 },
    Params { w: 15, h: 12, k: 10 },
];

// The four edges of a square, in the order up, right, down, left.
const fn border(dir: usize) -> u8 {
    1 << dir
}
const BORDER_U: u8 = border(0);
const BORDER_R: u8 = border(1);
const BORDER_D: u8 = border(2);
const BORDER_L: u8 = border(3);
const BORDER_MASK: u8 = BORDER_U | BORDER_R | BORDER_D | BORDER_L;

/// The opposite direction.
const fn flip(dir: usize) -> usize {
    dir ^ 2
}

/// The flag for an edge marked as not there.
const fn disabled(border: u8) -> u8 {
    border << 4
}

const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [-1, 0, 1, 0];

fn bitcount(x: u8) -> i32 {
    (x & BORDER_MASK).count_ones() as i32
}

fn out_of_bounds(x: i32, y: i32, w: i32, h: i32) -> bool {
    x < 0 || x >= w || y < 0 || y >= h
}

// ----------------------------------------------------------------------
// The solver.

/// What is known so far: the edges that are certainly boundaries, in
/// `borders`, and the squares that are certainly in the same region, in
/// `dsf`. The rim of the grid is marked as boundary from the start, which
/// is what stops anything here from looking off the edge.
///
/// The C goes over the whole grid with each of its rules, again and again
/// until a round changes nothing. Most of that work finds nothing new, so
/// this keeps count of the changes made (`time`) and notes for each square
/// when it or a square beside it last changed (`stamp`), and each rule
/// passes over a square where nothing it looks at has changed since it
/// last looked. A rule looks no further than a square and those beside
/// it, and whether two squares are known to be together changes only when
/// one of their sets is joined to another, which counts as a change to
/// every square in both. So what is skipped would have done nothing, and
/// the deductions are the same ones in the same order.
struct Solver<'a> {
    w: i32,
    h: i32,
    k: i32,
    clues: &'a [i8],
    borders: &'a mut [u8],
    dsf: Dsf,
    /// How many changes have been made, plus one.
    time: u32,
    /// For each square, the time of the last change to it or to a square
    /// beside it.
    stamp: Vec<u32>,
    /// For each rule and square, the time that rule last looked at it.
    seen: [Vec<u32>; 4],
    /// The squares of each set, as a ring: the next one round from each.
    ring: Vec<u32>,
    /// For `not_too_small`: what it last found for each set, when it last
    /// ran, and which sets it has done again this time.
    outs: Vec<i32>,
    outs_time: u32,
    outs_done: Vec<u32>,
    outs_run: u32,
}

const RULE_EXHAUSTED: usize = 0;
const RULE_TOO_BIG: usize = 1;
const RULE_DANGLING: usize = 2;
const RULE_EQUIVALENT: usize = 3;

impl<'a> Solver<'a> {
    /// The neighbour of square `i` in direction `dir`. Only for use where
    /// there is known to be one.
    fn neighbour(&self, i: usize, dir: usize) -> usize {
        (i as i32 + DX[dir] + self.w * DY[dir]) as usize
    }

    fn new(params: &Params, clues: &'a [i8], borders: &'a mut [u8]) -> Self {
        let wh = (params.w * params.h) as usize;
        Solver {
            w: params.w,
            h: params.h,
            k: params.k,
            clues,
            borders,
            dsf: Dsf::new(wh),
            time: 1,
            stamp: vec![1; wh],
            seen: [vec![0; wh], vec![0; wh], vec![0; wh], vec![0; wh]],
            ring: (0..wh as u32).collect(),
            outs: vec![-1; wh],
            outs_time: 0,
            outs_done: vec![0; wh],
            outs_run: 0,
        }
    }

    /// Notes a change to square `i`.
    fn touch(&mut self, i: usize) {
        self.time += 1;
        let t = self.time;
        let w = self.w as usize;
        let x = i % w;
        self.stamp[i] = t;
        if x > 0 {
            self.stamp[i - 1] = t;
        }
        if x + 1 < w {
            self.stamp[i + 1] = t;
        }
        if i >= w {
            self.stamp[i - w] = t;
        }
        if i + w < self.stamp.len() {
            self.stamp[i + w] = t;
        }
    }

    /// Whether anything `rule` looks at from square `i` has changed since
    /// it last did; and notes that it is looking now.
    fn fresh(&mut self, rule: usize, i: usize) -> bool {
        let fresh = self.stamp[i] > self.seen[rule][i];
        self.seen[rule][i] = self.time;
        fresh
    }

    fn connect(&mut self, i: usize, j: usize) {
        if self.dsf.equivalent(i, j) {
            return;
        }
        self.dsf.merge(i, j);

        // Two rings cut and joined to each other make one.
        self.ring.swap(i, j);
        let mut m = i;
        loop {
            self.touch(m);
            m = self.ring[m] as usize;
            if m == i {
                break;
            }
        }
    }

    fn connected(&mut self, i: usize, j: usize) -> bool {
        self.dsf.equivalent(i, j)
    }

    fn disconnect(&mut self, i: usize, dir: usize) {
        let j = self.neighbour(i, dir);
        if self.borders[i] & border(dir) != 0 && self.borders[j] & border(flip(dir)) != 0 {
            return;
        }
        self.borders[i] |= border(dir);
        self.borders[j] |= border(flip(dir));
        self.touch(i);
        self.touch(j);
    }

    fn disconnected(&self, i: usize, dir: usize) -> bool {
        self.borders[i] & border(dir) != 0
    }

    /// Whether it is still open if there is a boundary on that side.
    fn maybe(&mut self, i: usize, dir: usize) -> bool {
        if self.disconnected(i, dir) {
            return false;
        }
        let j = self.neighbour(i, dir);
        !self.connected(i, j)
    }

    /// Two clues side by side whose squares, if in one region, would
    /// leave it too few open sides to reach its size, must be parted. So
    /// must two 3s, which together would be a region of two.
    fn connected_clues_versus_region_size(&mut self) {
        for i in 0..self.clues.len() {
            if self.clues[i] == EMPTY {
                continue;
            }
            for dir in 0..4 {
                if self.disconnected(i, dir) {
                    continue;
                }
                let j = self.neighbour(i, dir);
                if self.clues[j] == EMPTY {
                    continue;
                }
                let (ci, cj) = (self.clues[i] as i32, self.clues[j] as i32);
                if 8 - ci - cj > self.k || (ci == 3 && cj == 3 && self.k != 2) {
                    self.disconnect(i, dir);
                }
            }
        }
    }

    /// A clue with all its boundaries found has no more; one with all its
    /// open sides found has boundaries everywhere else.
    fn number_exhausted(&mut self) -> bool {
        let mut changed = false;

        for i in 0..self.clues.len() {
            if self.clues[i] == EMPTY || !self.fresh(RULE_EXHAUSTED, i) {
                continue;
            }
            let clue = self.clues[i] as i32;

            if bitcount(self.borders[i]) == clue {
                for dir in 0..4 {
                    if !self.maybe(i, dir) {
                        continue;
                    }
                    let j = self.neighbour(i, dir);
                    self.connect(i, j);
                    changed = true;
                }
                continue;
            }

            let mut off = 0;
            for dir in 0..4 {
                if !self.disconnected(i, dir) {
                    let j = self.neighbour(i, dir);
                    if self.connected(i, j) {
                        off += 1;
                    }
                }
            }

            if clue == 4 - off {
                for dir in 0..4 {
                    if !self.maybe(i, dir) {
                        continue;
                    }
                    self.disconnect(i, dir);
                    changed = true;
                }
            }
        }

        changed
    }

    /// Two sets of squares that would make a region too big if joined
    /// have a boundary between them.
    fn not_too_big(&mut self) -> bool {
        let mut changed = false;

        for i in 0..self.clues.len() {
            if !self.fresh(RULE_TOO_BIG, i) {
                continue;
            }
            let size = self.dsf.size(i);
            for dir in 0..4 {
                if !self.maybe(i, dir) {
                    continue;
                }
                let j = self.neighbour(i, dir);
                if size + self.dsf.size(j) <= self.k as usize {
                    continue;
                }
                self.disconnect(i, dir);
                changed = true;
            }
        }

        changed
    }

    /// A set of squares that is not yet a whole region, with only one
    /// other set to grow into, is joined to that one.
    fn not_too_small(&mut self) -> bool {
        let wh = self.clues.len();
        let mut changed = false;

        // For each set, by its canonical square, `outs` has -1 for no way
        // out, the set the one way out leads to, or -2 for more than one.
        // That can have changed since last time only for a set with a
        // square that has, so only those are worked out again.
        self.outs_run += 1;
        for i in 0..wh {
            if self.stamp[i] <= self.outs_time {
                continue;
            }
            let ci = self.dsf.canonify(i);
            if self.outs_done[ci] == self.outs_run {
                continue;
            }
            self.outs_done[ci] = self.outs_run;
            self.outs[ci] = -1;
            if self.dsf.size(ci) == self.k as usize {
                continue;
            }

            let mut m = ci;
            loop {
                for dir in 0..4 {
                    if !self.maybe(m, dir) {
                        continue;
                    }
                    let j = self.neighbour(m, dir);
                    let cj = self.dsf.canonify(j) as i32;
                    if self.outs[ci] == -1 {
                        self.outs[ci] = cj;
                    } else if self.outs[ci] != cj {
                        self.outs[ci] = -2;
                    }
                }
                m = self.ring[m] as usize;
                if m == ci {
                    break;
                }
            }
        }
        self.outs_time = self.time;

        for i in 0..wh {
            let j = self.outs[i];
            if j < 0 {
                continue;
            }
            // What was found for a set that has since been joined to
            // another is left behind at its old canonical square.
            if i != self.dsf.canonify(i) {
                continue;
            }
            self.connect(i, j as usize);
            changed = true;
        }

        changed
    }

    /// A boundary cannot stop in the middle of the grid: where four
    /// squares meet, if only one edge could be a boundary it is not one
    /// (which is recorded by marking it, wrongly but harmlessly, as one
    /// between squares known to be together), and if only two could be
    /// and one is, so is the other.
    fn no_dangling_edges(&mut self) -> bool {
        let mut changed = false;

        for r in 1..self.h {
            for c in 1..self.w {
                let i = (r * self.w + c) as usize;
                let j = i - self.w as usize - 1;
                // The four squares here are those two and one beside each.
                let fresh = self.stamp[i].max(self.stamp[j]) > self.seen[RULE_DANGLING][i];
                self.seen[RULE_DANGLING][i] = self.time;
                if !fresh {
                    continue;
                }
                let squares = [i, j, j, i];
                let mut noline = 0;
                let (mut e, mut de) = (usize::MAX, 0);
                let (mut f, mut df) = (usize::MAX, 0);

                for dir in 0..4 {
                    let other = self.neighbour(squares[dir], dir);
                    if !self.connected(squares[dir], other) {
                        df = dir;
                        f = squares[df];
                        if e != usize::MAX {
                            continue;
                        }
                        e = f;
                        de = df;
                    } else {
                        noline += 1;
                    }
                }

                if 4 - noline == 1 {
                    assert!(e != usize::MAX);
                    self.disconnect(e, de);
                    changed = true;
                    continue;
                }

                if 4 - noline != 2 {
                    continue;
                }

                assert!(e != usize::MAX);
                assert!(f != usize::MAX);

                if self.borders[e] & border(de) != 0 {
                    if self.borders[f] & border(df) == 0 {
                        self.disconnect(f, df);
                        changed = true;
                    }
                } else if self.borders[f] & border(df) != 0 {
                    self.disconnect(e, de);
                    changed = true;
                }
            }
        }

        changed
    }

    /// Two open sides of a clue that lead to squares already together
    /// are both boundaries or both not; and the clue may have room for
    /// only one of those.
    fn equivalent_edges(&mut self) -> bool {
        let mut changed = false;

        for i in 0..self.clues.len() {
            let clue = self.clues[i] as i32;
            let (mut n_on, mut n_off) = (0, 0);

            if !(1..=3).contains(&clue) || !self.fresh(RULE_EQUIVALENT, i) {
                continue;
            }

            if clue == 2 {
                for dirj in 0..4 {
                    if self.disconnected(i, dirj) {
                        n_on += 1;
                    } else {
                        let j = self.neighbour(i, dirj);
                        if self.connected(i, j) {
                            n_off += 1;
                        }
                    }
                }
            }

            for dirj in 0..4 {
                if !self.maybe(i, dirj) {
                    continue;
                }
                let j = self.neighbour(i, dirj);

                for dirk in dirj + 1..4 {
                    if !self.maybe(i, dirk) {
                        continue;
                    }
                    let k = self.neighbour(i, dirk);
                    if !self.connected(j, k) {
                        continue;
                    }

                    if n_on + 2 > clue {
                        self.connect(i, j);
                        self.connect(i, k);
                        changed = true;
                    } else if n_off + 2 > 4 - clue {
                        self.disconnect(i, dirj);
                        self.disconnect(i, dirk);
                        changed = true;
                    }
                }
            }
        }

        changed
    }
}

/// Joins the squares that the player's marks say are together: with
/// `black`, those with no boundary drawn between them, and otherwise
/// those with the edge between them marked as not a boundary.
fn build_dsf(w: i32, h: i32, borders: &[u8], dsf: &mut Dsf, black: bool) {
    let together = |b: u8, side: u8| if black { b & side == 0 } else { b & disabled(side) != 0 };

    for y in 0..h {
        for x in 0..w {
            let i = (y * w + x) as usize;
            if x + 1 < w && together(borders[i], BORDER_R) {
                dsf.merge(i, i + 1);
            }
            if y + 1 < h && together(borders[i], BORDER_D) {
                dsf.merge(i, i + w as usize);
            }
        }
    }
}

/// Whether the boundaries drawn divide the grid into regions of the right
/// size, with every clue satisfied and no boundary inside a region.
fn is_solved(params: &Params, clues: &[i8], borders: &[u8]) -> bool {
    let (w, h, k) = (params.w, params.h, params.k);
    let wh = (w * h) as usize;
    let mut dsf = Dsf::new(wh);

    build_dsf(w, h, borders, &mut dsf, true);

    // A grid in which every region has the right size...
    for i in 0..wh {
        if dsf.size(i) != k as usize {
            return false;
        }
        if clues[i] == EMPTY {
            continue;
        }
        if clues[i] as i32 != bitcount(borders[i]) {
            return false;
        }
    }

    // ...is solved if no boundary is drawn inside one.
    for y in 0..h {
        for x in 0..w {
            let i = (y * w + x) as usize;
            if x + 1 < w && borders[i] & BORDER_R != 0 && dsf.equivalent(i, i + 1) {
                return false;
            }
            if y + 1 < h && borders[i] & BORDER_D != 0 && dsf.equivalent(i, i + w as usize) {
                return false;
            }
        }
    }

    true
}

/// Tries to solve the puzzle by deduction, drawing the boundaries it
/// finds into `borders`, which must start with the rim. Returns whether
/// it finished.
fn solver(params: &Params, clues: &[i8], borders: &mut [u8]) -> bool {
    let mut ctx = Solver::new(params, clues, borders);

    ctx.connected_clues_versus_region_size(); // only needs doing once

    loop {
        let mut changed = false;
        changed |= ctx.number_exhausted();
        changed |= ctx.not_too_big();
        changed |= ctx.not_too_small();
        changed |= ctx.no_dangling_edges();
        changed |= ctx.equivalent_edges();
        if !changed {
            break;
        }
    }

    is_solved(params, clues, ctx.borders)
}

/// The rim of the grid, which is boundary whatever else is.
fn init_borders(w: i32, h: i32) -> Vec<u8> {
    let (wu, hu) = (w as usize, h as usize);
    let mut borders = vec![0u8; wu * hu];
    for c in 0..wu {
        borders[c] |= BORDER_U;
        borders[wu * hu - 1 - c] |= BORDER_D;
    }
    for r in 0..hu {
        borders[r * wu] |= BORDER_L;
        borders[wu * hu - 1 - r * wu] |= BORDER_R;
    }
    borders
}

/// The messages of `validate_desc` that quote the character at fault, one
/// for each character.
const fn quoting<const N: usize>(template: &[u8; N]) -> [[u8; N]; 256] {
    let mut out = [*template; 256];
    let mut c = 0;
    while c < 256 {
        out[c][N - 3] = c as u8;
        c += 1;
    }
    out
}
static TOO_LARGE: [[u8; 32]; 256] = quoting(b"Invalid (too large) number: '5'\0");
static BAD_CHARACTER: [[u8; 31]; 256] = quoting(b"Invalid character in data: '?'\0");

pub struct Ui {
    /// The keyboard cursor, in half squares: odd numbers are the middles
    /// of squares and even ones the lines between.
    x: i32,
    y: i32,
    show: bool,
    /// The cursor moves a whole square at a time, and edges are set with
    /// Shift or Ctrl and an arrow.
    legacy_cursor: bool,
    clear_complete_regions: bool,
}

pub struct DrawState {
    tilesize: i32,
    /// What is drawn of each square, as flags; `None` before the first
    /// drawing.
    grid: Option<Vec<i32>>,
}

impl DrawState {
    fn margin(&self) -> i32 {
        self.tilesize / 2
    }

    /// The thickness of a line.
    fn width(&self) -> i32 {
        line_width(self.tilesize)
    }

    /// From the corner of a square to the middle of its inside.
    fn center(&self) -> i32 {
        self.tilesize / 2 + self.width() / 2
    }
}

fn line_width(tilesize: i32) -> i32 {
    (3 * tilesize / 32).max(1)
}

const COL_BACKGROUND: i32 = 0;
const COL_FLASH: i32 = 1;
const COL_GRID: i32 = 2;
const COL_CLUE: i32 = COL_GRID;
const COL_LINE_YES: i32 = COL_GRID;
const COL_LINE_MAYBE: i32 = 3;
const COL_LINE_NO: i32 = 4;
const COL_ERROR: i32 = 5;
const NCOLOURS: usize = 6;

const DARKER: f32 = 0.9;
const FLASH_TIME: f32 = 0.7;

// What is drawn of a square, above its eight border flags.
const fn border_error(border: u8) -> i32 {
    (border as i32) << 8
}
const F_ERROR_CLUE: i32 = 1 << 12;
const F_FLASH: i32 = 1 << 13;
/// Nine bits for where in and around the square the cursor is.
const fn contains_cursor(bit: i32) -> i32 {
    bit << 14
}

fn draw_tile(dr: &mut Drawing, ds: &DrawState, r: i32, c: i32, flags: i32, clue: i8) {
    let ts = ds.tilesize;
    let w = ds.width();
    let x = ds.margin() + ts * c;
    let y = ds.margin() + ts * r;

    dr.clip(x, y, ts + w, ts + w);

    dr.rect(x + w, y + w, ts - w, ts - w, if flags & F_FLASH != 0 { COL_FLASH } else { COL_BACKGROUND });

    if clue != EMPTY {
        let text = [b'0'.wrapping_add(clue as u8)];
        dr.text(
            x + ds.center(),
            y + ds.center(),
            ffi::FONT_VARIABLE,
            ts / 2,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            if flags & F_ERROR_CLUE != 0 { COL_ERROR } else { COL_CLUE },
            core::str::from_utf8(&text).unwrap_or("?"),
        );
    }

    let colour = |side: u8| {
        if flags & border_error(side) != 0 {
            COL_ERROR
        } else if flags & side as i32 != 0 {
            COL_LINE_YES
        } else if flags & disabled(side) as i32 != 0 {
            COL_LINE_NO
        } else {
            COL_LINE_MAYBE
        }
    };
    dr.rect(x + w, y, ts - w, w, colour(BORDER_U));
    dr.rect(x + ts, y + w, w, ts - w, colour(BORDER_R));
    dr.rect(x + w, y + ts, ts - w, w, colour(BORDER_D));
    dr.rect(x, y + w, w, ts - w, colour(BORDER_L));

    dr.unclip();
    dr.update(x, y, ts + w, ts + w);
}

/// Where the cursor is drawn: its centre, its size, and whether as four
/// corners (the whole-square cursor) or as a box.
fn get_cursor_location(
    ds: &DrawState,
    cur_x: i32,
    cur_y: i32,
    legacy_cursor: bool,
) -> (i32, i32, i32, i32, bool) {
    let ts = ds.tilesize;
    let (off_x, off_y) = (cur_x % 2, cur_y % 2);
    let x = ds.margin() + ts * (cur_x / 2);
    let y = ds.margin() + ts * (cur_y / 2);

    let center_x = x + if off_x == 0 { ds.width() / 2 } else { ds.center() };
    let center_y = y + if off_y == 0 { ds.width() / 2 } else { ds.center() };

    // A corner, a line between two squares, or a square.
    let w = if off_x == 0 { ts / 3 } else { 2 * ts / 3 };
    let h = if off_y == 0 { ts / 3 } else { 2 * ts / 3 };

    (center_x, center_y, w, h, legacy_cursor && off_x != 0 && off_y != 0)
}

fn draw_cursor(dr: &mut Drawing, ds: &DrawState, cur_x: i32, cur_y: i32, legacy_cursor: bool) {
    let (center_x, center_y, w, h, corners) = get_cursor_location(ds, cur_x, cur_y, legacy_cursor);

    if corners {
        dr.rect_corners(center_x, center_y, ds.tilesize / 3, COL_GRID);
    } else {
        dr.rect_outline(center_x - w / 2, center_y - h / 2, w, h, COL_GRID);
    }
    dr.update(center_x - w / 2, center_y - h / 2, w, h);
}

/// The move that a click, or the like, on one side of a square makes.
/// `right` is the right button, or its equivalent. Returns the flags to
/// change on this side and on the other side of the edge: a left click
/// goes from unknown to boundary and back, a right click from unknown to
/// not a boundary and back, and either takes off what the other put on.
/// `None` if the square has both marks on that side, which only a move
/// written by hand could do.
fn edge_flags(borders: u8, dir: usize, right: bool) -> Option<(u8, u8)> {
    let on = borders & border(dir) != 0;
    let off = borders & disabled(border(dir)) != 0;
    let both = |d: usize| border(d) | disabled(border(d));

    match (on, off, right) {
        (false, false, false) | (true, false, true) => Some((border(dir), border(flip(dir)))),
        (false, false, true) | (false, true, false) => {
            Some((disabled(border(dir)), disabled(border(flip(dir)))))
        }
        (true, false, false) | (false, true, true) => Some((both(dir), both(flip(dir)))),
        (true, true, _) => None,
    }
}

pub struct Palisade;

impl Game for Palisade {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Palisade";
    const WINHELP_TOPIC: &'static CStr = c"games.palisade";
    const HTMLHELP_TOPIC: &'static CStr = c"palisade";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 48;
    const WANTS_STATUSBAR: bool = true;
    const HAS_PREFS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        PRESETS[0].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{} x {}, regions of size {}", p.w, p.h, p.k), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;
        params.w = atoi(p);
        params.h = params.w;
        params.k = params.w;
        p = &p[digits(p)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.h = atoi(p);
            p = &p[digits(p)..];
        }
        if let Some(rest) = p.strip_prefix(b"n") {
            params.k = atoi(rest);
        }
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        format!("{}x{}n{}", params.w, params.h, params.k)
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let item = |name, value: i32| ConfigItem::String { name, kw: None, value: format!("{value}") };
        vec![item(c"Width", params.w), item(c"Height", params.h), item(c"Region size", params.k)]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), k: atoi(cfg.string(2)) }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        let (w, h, k) = (params.w, params.h, params.k);

        if k < 1 {
            return Some(c"Region size must be at least one");
        }
        if w < 1 {
            return Some(c"Width must be at least one");
        }
        if h < 1 {
            return Some(c"Height must be at least one");
        }
        if w > i32::MAX / h {
            return Some(c"Width times height must not be unreasonably large");
        }
        let wh = w * h;
        if wh % k != 0 {
            return Some(c"Region size must divide grid area");
        }

        if !full {
            return None; // enough to play a game someone else made
        }

        if k == wh {
            return Some(c"Region size must be less than the grid area");
        }
        if k == 2 && w != 1 && h != 1 {
            return Some(c"Region size can't be two unless width or height is one");
        }

        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h, k) = (params.w, params.h, params.k);
        let wh = (w * h) as usize;

        let mut shuf: Vec<i32> = (0..wh as i32).collect();
        rs.shuffle(&mut shuf);

        let rim = init_borders(w, h);
        let mut numbers = vec![0i8; wh];
        let mut soln = vec![b'@'; wh];
        let mut scratch_borders = rim.clone();

        // Divide the grid at random until the division, with every clue
        // given, is one the solver can find.
        loop {
            soln.fill(b'@');
            let mut dsf = divvy_rectangle(w, h, k, rs);

            for r in 0..h {
                for c in 0..w {
                    let i = (r * w + c) as usize;
                    numbers[i] = 0;
                    for dir in 0..4 {
                        let (rr, cc) = (r + DY[dir], c + DX[dir]);
                        if out_of_bounds(cc, rr, w, h) || !dsf.equivalent(i, (rr * w + cc) as usize) {
                            numbers[i] += 1;
                            soln[i] |= border(dir);
                        }
                    }
                }
            }

            scratch_borders.copy_from_slice(&rim);
            if solver(params, &numbers, &mut scratch_borders) {
                break;
            }
        }

        // Then take away clues, in a random order, for as long as it can
        // still be solved.
        for &j in &shuf {
            let j = j as usize;
            let copy = numbers[j];

            scratch_borders.copy_from_slice(&rim);
            numbers[j] = EMPTY;
            if !solver(params, &numbers, &mut scratch_borders) {
                numbers[j] = copy;
            }
        }

        // The clues in reading order, with a letter for each run of
        // squares without one: `a` for one, `b` for two and so on.
        let mut desc = String::with_capacity(wh);
        let mut run = 0u32;
        for &number in &numbers {
            if number != EMPTY {
                if run > 0 {
                    while run > 26 {
                        desc.push('z');
                        run -= 26;
                    }
                    desc.push((b'a' - 1 + run as u8) as char);
                    run = 0;
                }
                desc.push((b'0' + number as u8) as char);
            } else {
                run += 1;
            }
        }

        let mut aux = String::with_capacity(wh + 1);
        aux.push('S');
        aux.extend(soln.iter().map(|&c| c as char));

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let wh = params.w * params.h;
        let mut squares = 0i32;

        for &c in desc {
            if c.is_ascii_lowercase() {
                squares += (c - b'a') as i32 + 1;
            } else if c.is_ascii_digit() {
                if c > b'4' {
                    return CStr::from_bytes_with_nul(&TOO_LARGE[c as usize]).ok();
                }
                squares += 1;
            } else if (0x20..0x7f).contains(&c) {
                return CStr::from_bytes_with_nul(&BAD_CHARACTER[c as usize]).ok();
            } else {
                return Some(c"Invalid (unprintable) character in data");
            }
        }

        if squares > wh {
            return Some(c"Data describes too many squares");
        }

        None
    }

    fn request_keys(params: &Params) -> (Vec<KeyLabel>, i32) {
        Self::request_keys_given(params, ffi::ANDROID_ARROWS_LEFT_RIGHT)
    }

    fn request_keys_given(_params: &Params, arrow_mode: i32) -> (Vec<KeyLabel>, i32) {
        if arrow_mode == ffi::ANDROID_ARROWS_ONLY {
            // With the whole-square cursor, a key for each side of it.
            let key = |button: u8, label: &str| KeyLabel {
                label: Some(String::from(label)),
                button: button as i32,
                needs_arrows: true,
            };
            (vec![key(b'H', "Left"), key(b'J', "Bottom"), key(b'K', "Top"), key(b'L', "Right")], arrow_mode)
        } else {
            (Vec::new(), ffi::ANDROID_ARROWS_LEFT_RIGHT)
        }
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w, params.h);
        let wh = (w * h) as usize;
        let mut clues = vec![EMPTY; wh];

        let mut i = 0usize;
        for &c in desc {
            if c.is_ascii_digit() {
                if let Some(clue) = clues.get_mut(i) {
                    *clue = (c - b'0') as i8;
                }
                i += 1;
            } else if c.is_ascii_alphabetic() {
                i = i.wrapping_add_signed(c as isize - b'a' as isize + 1);
            }
        }

        State {
            params: params.clone(),
            clues: Rc::new(clues),
            borders: init_borders(w, h),
            completed: params.k == w * h,
            cheated: false,
        }
    }

    fn solve(orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }

        let mut borders = init_borders(orig.params.w, orig.params.h);
        if solver(&orig.params, &orig.clues, &mut borders) {
            let mut mv = String::with_capacity(borders.len() + 1);
            mv.push('S');
            mv.extend(borders.iter().map(|&b| (b | b'@') as char));
            return Ok(mv);
        }

        Err(c"Sorry, I can't solve this puzzle")
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.params.w as usize, state.params.h as usize);
        let (cw, ch) = (4, 2);
        let gw = cw * w + 2;
        let gh = ch * h + 1;
        let len = gw * gh;
        let mut board = vec![b' '; len];

        for r in 0..h {
            for c in 0..w {
                let cell = r * ch * gw + cw * c;
                let center = cell + gw * ch / 2 + cw / 2;
                let i = r * w + c;
                let clue = state.clues[i];

                if clue != EMPTY {
                    board[center] = b'0'.wrapping_add(clue as u8);
                }

                board[cell] = b'+';

                if state.borders[i] & BORDER_U != 0 {
                    board[cell + 1..cell + cw].fill(b'-');
                } else if state.borders[i] & disabled(BORDER_U) != 0 {
                    board[cell + cw / 2] = b'x';
                }

                if state.borders[i] & BORDER_L != 0 {
                    board[cell + gw] = b'|';
                } else if state.borders[i] & disabled(BORDER_L) != 0 {
                    board[cell + gw] = b'x';
                }
            }

            for c in 0..ch {
                board[(r * ch + c) * gw + gw - 2] = if c != 0 { b'|' } else { b'+' };
                board[(r * ch + c) * gw + gw - 1] = b'\n';
            }
        }

        // The bottom line is a copy of the top.
        board.copy_within(0..gw, len - gw);

        board.into_iter().map(|c| c as char).collect()
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Choices {
                name: c"Cursor mode",
                kw: Some(c"cursor-mode"),
                names: c":Half-grid:Full-grid",
                kws: Some(c":half:full"),
                selected: ui.legacy_cursor as i32,
            },
            ConfigItem::Boolean {
                name: c"Automatically clear edges in completed regions",
                kw: Some(c"clear-complete-regions"),
                value: ui.clear_complete_regions,
            },
        ]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.legacy_cursor = cfg.choice(PREF_CURSOR_MODE) != 0;
        ui.clear_complete_regions = cfg.boolean(PREF_CLEAR_COMPLETE_REGIONS);
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            x: 1,
            y: 1,
            // SAFETY: reads an environment variable.
            show: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 },
            legacy_cursor: false,
            clear_complete_regions: false,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.show = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let (w, h) = (state.params.w, state.params.h);

        // The letter keys set the edge on one side of the cursor, as Ctrl
        // or Shift with an arrow do.
        let button = match u8::try_from(button) {
            Ok(b'h') => ffi::MOD_CTRL | ffi::CURSOR_LEFT,
            Ok(b'H') => ffi::MOD_SHFT | ffi::CURSOR_LEFT,
            Ok(b'j') => ffi::MOD_CTRL | ffi::CURSOR_DOWN,
            Ok(b'J') => ffi::MOD_SHFT | ffi::CURSOR_DOWN,
            Ok(b'k') => ffi::MOD_CTRL | ffi::CURSOR_UP,
            Ok(b'K') => ffi::MOD_SHFT | ffi::CURSOR_UP,
            Ok(b'l') => ffi::MOD_CTRL | ffi::CURSOR_RIGHT,
            Ok(b'L') => ffi::MOD_SHFT | ffi::CURSOR_RIGHT,
            _ => button,
        };

        let control = button & ffi::MOD_CTRL != 0;
        let shift = button & ffi::MOD_SHFT != 0;
        let button = button & !ffi::MOD_MASK;

        let make = |gx: i32, gy: i32, flag: u8, hx: i32, hy: i32, flipflag: u8| {
            Move::Make(format!("F{gx},{gy},{flag}F{hx},{hy},{flipflag}"))
        };

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let Some(ds) = ds else {
                return Move::Unused;
            };
            let ts = ds.tilesize;
            let (gx, gy) = ((x - ds.margin()) / ts, (y - ds.margin()) / ts);
            let (mut px, mut py) = ((x - ds.margin()) % ts, (y - ds.margin()) % ts);

            if out_of_bounds(gx, gy, w, h) {
                return Move::Unused;
            }

            // Which edge of the square is the click nearest?
            let mut possible = BORDER_MASK;
            possible &= !(if 2 * px < ts { BORDER_R } else { BORDER_L });
            possible &= !(if 2 * py < ts { BORDER_D } else { BORDER_U });
            px = px.min(ts - px);
            py = py.min(ts - py);
            possible &= !(if px < py { BORDER_U | BORDER_D } else { BORDER_L | BORDER_R });

            let Some(dir) = (0..4).find(|&dir| border(dir) == possible) else {
                return Move::Unused;
            };

            // The cursor goes there, even if nothing else comes of it.
            ui.x = (2 * gx + 1 + DX[dir]).max(1).min(2 * w - 1);
            ui.y = (2 * gy + 1 + DY[dir]).max(1).min(2 * h - 1);

            let (hx, hy) = (gx + DX[dir], gy + DY[dir]);
            if out_of_bounds(hx, hy, w, h) {
                return Move::Unused;
            }

            ui.show = false;

            let i = (gy * w + gx) as usize;
            return match edge_flags(state.borders[i], dir, button == ffi::RIGHT_BUTTON) {
                Some((flag, flipflag)) => make(gx, gy, flag, hx, hy, flipflag),
                None => Move::Unused,
            };
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            if ui.legacy_cursor && (control || shift) {
                let (cx, cy) = (ui.x / 2, ui.y / 2);
                let i = (cy * w + cx) as usize;
                ui.show = true;

                let (mut nx, mut ny) = (cx, cy);
                let _ = move_cursor(button, &mut nx, &mut ny, w, h, false, None);
                if out_of_bounds(nx, ny, w, h) {
                    return Move::Unused;
                }
                let Some(dir) = (0..4).find(|&dir| DX[dir] == nx - cx && DY[dir] == ny - cy) else {
                    return Move::Unused; // at the rim
                };

                let (flag, flipflag) = edge_flags(state.borders[i], dir, shift).unwrap_or((0, 0));
                let newflag = state.borders[i] ^ flag;
                if newflag & border(dir) != 0 && newflag & disabled(border(dir)) != 0 {
                    return Move::Unused;
                }
                return make(cx, cy, flag, nx, ny, flipflag);
            } else {
                let mut dx = match button {
                    ffi::CURSOR_LEFT => -1,
                    ffi::CURSOR_RIGHT => 1,
                    _ => 0,
                };
                let mut dy = match button {
                    ffi::CURSOR_DOWN => 1,
                    ffi::CURSOR_UP => -1,
                    _ => 0,
                };
                if ui.legacy_cursor {
                    // From the middle of one square to the next.
                    dx *= 2;
                    dy *= 2;
                    ui.x |= 1;
                    ui.y |= 1;
                }
                ui.show = true;
                ui.x = (ui.x + dx).max(1).min(2 * w - 1);
                ui.y = (ui.y + dy).max(1).min(2 * h - 1);
                return Move::UiUpdate;
            }
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            let (px, py) = (ui.x % 2, ui.y % 2);
            let (gx, gy) = (ui.x / 2, ui.y / 2);
            // The cursor is on the left edge or the top edge of that
            // square.
            let dir = if px == 0 { 3 } else { 0 };
            let (hx, hy) = (gx + DX[dir], gy + DY[dir]);
            let i = (gy * w + gx) as usize;

            if !ui.show {
                ui.show = true;
                return Move::UiUpdate;
            }

            if px == py {
                return Move::NoEffect; // on a corner or in a square
            }

            let (flag, flipflag) =
                edge_flags(state.borders[i], dir, button == ffi::CURSOR_SELECT2).unwrap_or((0, 0));
            let newflag = state.borders[i] ^ flag;
            if newflag & border(dir) != 0 && newflag & disabled(border(dir)) != 0 {
                return Move::Unused;
            }
            return make(gx, gy, flag, hx, hy, flipflag);
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (state.params.w, state.params.h);
        let wh = (w * h) as usize;
        let mut ret = state.clone();

        if let Some(solution) = mv.strip_prefix(b"S") {
            // A character for each square: its boundaries. Every other
            // edge is marked as not one.
            if solution.len() != wh {
                return None;
            }
            for (b, &c) in ret.borders.iter_mut().zip(solution) {
                *b = (c & BORDER_MASK) | disabled(!c & BORDER_MASK);
            }
            ret.cheated = true;
            ret.completed = true;
            return Some(ret);
        }

        // Any number of `F x,y,flags`, each of which flips those flags of
        // that square. An edge takes two, one for each side.
        let mut p = mv;
        while let Some((x, y, flag, rest)) = scan_flip(p) {
            if out_of_bounds(x, y, w, h) {
                break;
            }
            p = rest;

            for i in 0..4 {
                if flag & border(i) as i32 != 0 && out_of_bounds(x + DX[i], y + DY[i], w, h) {
                    return None; // the rim stays as it is
                }
            }

            ret.borders[(y * w + x) as usize] ^= flag as u8;
        }

        if !p.is_empty() {
            return None;
        }

        if !ret.completed {
            ret.completed = is_solved(&ret.params, &ret.clues, &ret.borders);
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let width = line_width(tilesize);
        let margin = tilesize / 2;
        (params.w * tilesize + width + 2 * margin, params.h * tilesize + width + 2 * margin)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight_raw(&mut ret, COL_BACKGROUND, -1, COL_FLASH);
        let background = [ret[0], ret[1], ret[2]];
        let mut set = |colour: i32, rgb: [f32; 3]| {
            let at = 3 * colour as usize;
            ret[at..at + 3].copy_from_slice(&rgb);
        };

        set(COL_GRID, [0.0, 0.0, 0.0]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        // An edge not yet decided is a dull yellow; one marked as not
        // there fades into the background.
        set(COL_LINE_MAYBE, [background[0] * DARKER, background[1] * DARKER, 0.0]);
        set(COL_LINE_NO, background.map(|c| c * DARKER));

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, _state: &State) -> DrawState {
        DrawState { tilesize: 0, grid: None }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        _old: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        _animtime: f32,
        flashtime: f32,
    ) {
        let (w, h, k) = (state.params.w, state.params.h, state.params.k as usize);
        let wh = (w * h) as usize;
        let flash = ((flashtime * 5.0 / FLASH_TIME) as i32) % 2;
        let ts = ds.tilesize;

        if ds.grid.is_none() {
            let bgw = w * ts + ds.width() + 2 * ds.margin();
            let bgh = h * ts + ds.width() + 2 * ds.margin();

            // The dots at the corners of the squares never change.
            for r in 0..=h {
                for c in 0..=w {
                    dr.rect(ds.margin() + ts * c, ds.margin() + ts * r, ds.width(), ds.width(), COL_GRID);
                }
            }
            dr.update(0, 0, bgw, bgh);

            ds.grid = Some(vec![!0; wh]);

            dr.status_bar(&format!("Region size: {}", state.params.k));
        }

        // The squares joined by having no boundary between them, and
        // those joined by edges marked as not boundaries.
        let mut black_border_dsf = Dsf::new(wh);
        let mut yellow_border_dsf = Dsf::new(wh);
        build_dsf(w, h, &state.borders, &mut black_border_dsf, true);
        build_dsf(w, h, &state.borders, &mut yellow_border_dsf, false);

        for r in 0..h {
            for c in 0..w {
                let i = (r * w + c) as usize;
                let clue = state.clues[i];
                let force_uncertain_edges_off = ui.clear_complete_regions && black_border_dsf.size(i) == k;

                let on = bitcount(state.borders[i]);
                let off = if force_uncertain_edges_off { 4 - on } else { bitcount(state.borders[i] >> 4) };

                let mut flags = state.borders[i] as i32;

                if flash != 0 {
                    flags |= F_FLASH;
                }

                if clue != EMPTY && (on > clue as i32 || clue as i32 > 4 - off) {
                    flags |= F_ERROR_CLUE;
                }

                if ui.show {
                    for u in 0..3 {
                        for v in 0..3 {
                            if ui.x == 2 * c + u && ui.y == 2 * r + v {
                                flags |= contains_cursor(1 << (3 * u + v));
                            }
                        }
                    }
                }

                // An edge is in error if it parts two sets joined by "not
                // a boundary" marks of which one is already too big; or
                // two regions of which one is closed off too small; or if
                // it is a boundary between squares that are marked as
                // together, or that are in one region no bigger than it
                // should be.
                for dir in 0..4 {
                    let (rr, cc) = (r + DY[dir], c + DX[dir]);
                    if out_of_bounds(cc, rr, w, h) {
                        continue;
                    }
                    let ii = (rr * w + cc) as usize;

                    let yellow_apart = yellow_border_dsf.canonify(i) != yellow_border_dsf.canonify(ii);
                    let black_apart = black_border_dsf.canonify(i) != black_border_dsf.canonify(ii);

                    if ((yellow_border_dsf.size(i) > k || yellow_border_dsf.size(ii) > k) && yellow_apart)
                        || ((black_border_dsf.size(i) < k || black_border_dsf.size(ii) < k) && black_apart)
                        || (state.borders[i] & border(dir) != 0
                            && (!yellow_apart || (black_border_dsf.size(i) <= k && !black_apart)))
                    {
                        flags |= border_error(border(dir));
                    }
                }

                if force_uncertain_edges_off {
                    flags |= (BORDER_MASK as i32) << 4;
                }

                let grid = ds.grid.as_mut().unwrap();
                if flags == grid[i] {
                    continue;
                }
                grid[i] = flags;
                draw_tile(dr, ds, r, c, flags, clue);
            }
        }

        if ui.show {
            draw_cursor(dr, ds, ui.x, ui.y, ui.legacy_cursor);
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if new.completed && !new.cheated && !old.completed {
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
        ui.show.then(|| {
            let (center_x, center_y, w, h, _) = get_cursor_location(ds, ui.x, ui.y, ui.legacy_cursor);
            (center_x - w / 2, center_y - h / 2, w, h)
        })
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

/// Reads one `F x,y,flags` from the front of a move.
fn scan_flip(p: &[u8]) -> Option<(i32, i32, i32, &[u8])> {
    let (x, p) = scan_int(p.strip_prefix(b"F")?)?;
    let (y, p) = scan_int(p.strip_prefix(b",")?)?;
    let (flag, p) = scan_int(p.strip_prefix(b",")?)?;
    Some((x, y, flag, p))
}

crate::export_game!(palisade, Palisade);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the fences go up.
// One region after another, from the top left, has its fence turn the
// victory colour, with a glint as it does.

use crate::celebrate as party;

/// For each square, the number of its region, counted in the order of
/// each region's first square; and how many regions there are.
fn scene_regions(state: &State) -> (Vec<i32>, i32) {
    let (w, h) = (state.params.w, state.params.h);
    let mut region = vec![-1; (w * h) as usize];
    let mut count = 0;
    for start in 0..(w * h) as usize {
        if region[start] >= 0 {
            continue;
        }
        region[start] = count;
        let mut todo = vec![start as i32];
        while let Some(i) = todo.pop() {
            let (x, y) = (i % w, i / w);
            for (dir, (dx, dy)) in [(0, -1), (1, 0), (0, 1), (-1, 0)].into_iter().enumerate() {
                let (nx, ny) = (x + dx, y + dy);
                if nx < 0 || ny < 0 || nx >= w || ny >= h || state.borders[i as usize] & border(dir) != 0 {
                    continue;
                }
                let j = (ny * w + nx) as usize;
                if region[j] < 0 {
                    region[j] = count;
                    todo.push(j as i32);
                }
            }
        }
        count += 1;
    }
    (region, count)
}

const SCENE_FENCING: f32 = 2.2;

fn scene_length(_state: &State) -> f32 {
    SCENE_FENCING + 0.8
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let (w, h) = (state.params.w, state.params.h);
    if ts < 6 {
        return;
    }
    let (region, count) = scene_regions(state);
    let line = ds.width();
    let turn = |r: i32| SCENE_FENCING * r as f32 / count.max(1) as f32;
    for i in 0..(w * h) as usize {
        if t < turn(region[i]) {
            continue;
        }
        let (x, y) = (ds.margin() + ts * (i as i32 % w), ds.margin() + ts * (i as i32 / w));
        let b = state.borders[i];
        // Each side with its corners, so that the fence joins up.
        if b & BORDER_U != 0 {
            dr.rect(x, y, ts + line, line, party::VICTORY);
        }
        if b & BORDER_D != 0 {
            dr.rect(x, y + ts, ts + line, line, party::VICTORY);
        }
        if b & BORDER_L != 0 {
            dr.rect(x, y, line, ts + line, party::VICTORY);
        }
        if b & BORDER_R != 0 {
            dr.rect(x + ts, y, line, ts + line, party::VICTORY);
        }
    }
    // A glint in the first square of each region as its fence goes up.
    let mut seen = -1;
    for i in 0..(w * h) as usize {
        if region[i] <= seen {
            continue;
        }
        seen = region[i];
        let (cx, cy) = (
            ds.margin() + ts * (i as i32 % w) + ds.center(),
            ds.margin() + ts * (i as i32 / w) + ds.center(),
        );
        let since = t - turn(region[i]);
        party::glint(dr, cx as f32, cy as f32, ts as f32 * 0.8, since / 0.6, party::GOLD);
        party::burst(dr, cx as f32, cy as f32, ts as f32 * 0.8, since / 0.7, 8, i as u32, party::GOLD);
    }
    dr.update(0, 0, w * ts + line + 2 * ds.margin(), h * ts + line + 2 * ds.margin());
}

pub static SCENE: party::Scene = crate::scene!(c"Palisade", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_palisade: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_palisade) }
    }

    const KEYS: &str = "hjklHJKL";

    fn params(text: &str) -> Params {
        let mut p = Palisade::default_params();
        Palisade::decode_params(&mut p, text.as_bytes());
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

    /// A description and its solution, as the C makes them.
    fn c_desc(text: &str, seed: &str) -> (String, String) {
        with_c_params(text, |p| unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let mut aux: *mut c_char = core::ptr::null_mut();
            let desc = c().0.new_desc.unwrap()(p, rs as *mut _, &mut aux, false);
            let out =
                (CStr::from_ptr(desc).to_str().unwrap().into(), CStr::from_ptr(aux).to_str().unwrap().into());
            free(desc as *mut c_void);
            free(aux as *mut c_void);
            cref_random_free(rs);
            out
        })
    }

    /// The same from the Rust.
    fn rust_desc(text: &str, seed: &str) -> (String, String) {
        let p = params(text);
        assert_eq!(Palisade::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Palisade::new_desc(&p, &mut rs, false);
        assert_eq!(Palisade::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
    }

    /// What the C says of a description.
    fn c_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let err = c().0.validate_desc.unwrap()(p, desc.as_ptr());
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    /// What the C says of parameters.
    fn c_validate_params(text: &str, full: bool) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let err = c().0.validate_params.unwrap()(p, full);
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    /// Two sessions, C and Rust, on a description written by hand.
    fn sessions_with_desc(p: &str, desc: &str) -> (Session, Session) {
        sessions_with(p, p, desc)
    }

    /// The same, for parameters that can be played but not generated:
    /// the sessions start with `start` and are then given `p`.
    fn sessions_with(start: &str, p: &str, desc: &str) -> (Session, Session) {
        let make = |game: &'static GameTable| {
            let mut s = Session::new(game, Some(start), "handwritten");
            let save = String::from_utf8(s.save()).unwrap();
            let mut edited = String::new();
            for line in save.lines() {
                if line.starts_with("DESC ") {
                    edited.push_str(&format!("DESC    :{}:{desc}\n", desc.len()));
                } else if line.starts_with("CPARAMS ") {
                    edited.push_str(&format!("CPARAMS :{}:{p}\n", p.len()));
                } else if !line.starts_with("AUXINFO ") {
                    edited.push_str(line);
                    edited.push('\n');
                }
            }
            s.load(edited.as_bytes()).unwrap();
            s
        };
        (make(c()), make(&palisade))
    }

    /// A game from the Rust generator, with its solution.
    fn game(text: &str, seed: &str) -> (State, String) {
        let (desc, aux) = rust_desc(text, seed);
        (Palisade::new_game(&params(text), desc.as_bytes()), aux)
    }

    fn played(state: &State, mv: &str) -> State {
        Palisade::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            _ => panic!("no move made"),
        }
    }

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [None, Some("8x6n6"), Some("10x8n8"), Some("15x12n10")] {
            for seed in 0..4 {
                compare(c(), &palisade, p, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes() {
        for p in [
            "1x6n2", "6x1n2", "6x1n3", "1x9n3", "4x4n1", "3x1n1", "6x6n4", "9x9n9", "6x4n3", "2x6n3",
            "2x6n4", "7x3n7", "4x4n8", "5x4n10", "3x3n3",
        ] {
            for seed in 0..3 {
                compare(c(), &palisade, Some(p), &format!("odd{seed}"), seed, 200, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for p in
            ["5x5n5", "8x6n6", "12x12n8", "9x9n3", "12x8n4", "10x9n5", "14x14n14", "20x15n10", "12x12n24"]
        {
            for seed in ["a", "b", "c"] {
                assert_eq!(rust_desc(p, seed), c_desc(p, seed), "{p} {seed}");
            }
        }
    }

    /// The solver here leaves out work the C does that finds nothing, so
    /// many small boards, where every clue taken away is a fresh run of
    /// it, to see that it never comes to a different answer.
    #[test]
    fn many_small_descriptions_match_c() {
        for p in ["6x6n4", "7x6n6", "8x8n8", "9x6n3", "5x5n5", "1x12n3", "6x5n10", "7x7n7"] {
            for seed in 0..12 {
                let seed = format!("many{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "5x5n5",
            "5x5n0",
            "0x5n5",
            "5x0n5",
            "5x5n4",
            "5x5n25",
            "4x4n2",
            "1x8n2",
            "8x1n2",
            "4x4n16",
            "1x1n1",
            "65536x65536n4",
            "5x5n-5",
            "-5x5n5",
            "6",
            "6x4",
            "6n3",
            "x4n2",
            "",
        ] {
            for full in [false, true] {
                let ours =
                    Palisade::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let descs: [&[u8]; 16] = [
            b"",
            b"y",
            b"z",
            b"2a2b2",
            b"0123401234012340123401234",
            b"01234012340123401234012340",
            b"5",
            b"a9",
            b"a6b",
            b"A",
            b"a!",
            b"3 3",
            b"a~",
            b"a\x7f",
            b"\x01",
            b"3\xe9",
        ];
        for desc in descs {
            let ours = Palisade::validate_desc(&params("5x5n5"), desc).map(|e| e.to_bytes().to_vec());
            let theirs = c_validate_desc("5x5n5", desc).map(String::into_bytes);
            assert_eq!(ours, theirs, "{desc:?}");
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        for (p, desc) in [
            // No clues at all, which the solver cannot do.
            ("4x4n4", "p"),
            ("4x4n4", ""),
            // Fewer squares than the grid has.
            ("4x4n4", "3a3"),
            // Clues that cannot be met.
            ("4x4n4", "4444444444444444"),
            ("3x3n3", "0d0"),
            // A grid in strips, which the solver finds from the clues.
            ("4x4n4", "3223b22b3223"),
            ("3x3n3", "323c323"),
            // Single squares, and one region of everything.
            ("3x3n1", "4a4c4a4"),
            ("1x6n2", "3a2a2a"),
        ] {
            for script in 0..3 {
                let (mut theirs, mut ours) = sessions_with_desc(p, desc);
                theirs.run(script, 200, KEYS);
                ours.run(script, 200, KEYS);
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
    fn matches_c_on_games_that_cannot_be_generated() {
        for (start, p, desc) in [
            // One region of everything, which is finished as it stands.
            ("3x3n3", "3x3n9", "2a2b0b2"),
            ("3x3n3", "3x3n9", ""),
            // Regions of two on a grid more than one square wide.
            ("4x4n4", "4x4n2", "3a3a3a3a3a3a3a3a"),
            ("4x4n4", "4x2n2", "33333333"),
        ] {
            for script in 0..3 {
                let (mut theirs, mut ours) = sessions_with(start, p, desc);
                theirs.run(script, 150, KEYS);
                ours.run(script, 150, KEYS);
                theirs.solve();
                ours.solve();
                theirs.run(script + 10, 30, KEYS);
                ours.run(script + 10, 30, KEYS);
                assert_same(&format!("{p}:{desc} script {script}"), &theirs.transcript(), &ours.transcript());
                assert_eq!(theirs.status(), ours.status(), "{p}:{desc}");
            }
        }
    }

    #[test]
    fn solving_without_the_stored_answer_matches_c() {
        for (p, seed) in [("5x5n5", "x"), ("8x6n6", "y"), ("10x8n8", "z"), ("1x8n2", "w"), ("6x6n4", "v")] {
            let (desc, _) = c_desc(p, seed);
            let (mut theirs, mut ours) = sessions_with_desc(p, &desc);
            theirs.run(3, 60, KEYS);
            ours.run(3, 60, KEYS);
            theirs.solve();
            ours.solve();
            assert_same(&format!("{p} {seed}"), &theirs.transcript(), &ours.transcript());
            assert_eq!((theirs.status(), ours.status()), (1, 1), "{p} {seed}");
        }
    }

    #[test]
    fn request_keys_matches_c() {
        for mode in
            [ffi::ANDROID_ARROWS_ONLY, ffi::ANDROID_ARROWS_LEFT_RIGHT, ffi::ANDROID_ARROWS_DIAGONALS, 0]
        {
            let theirs = with_c_params("5x5n5", |p| unsafe {
                let mut n: c_int = 0;
                let mut arrows: c_int = mode;
                let keys = c().0.request_keys.unwrap()(p, &mut n, &mut arrows);
                let mut out = Vec::new();
                for i in 0..n as usize {
                    let key = &*keys.add(i);
                    let label = (!key.label.is_null())
                        .then(|| CStr::from_ptr(key.label).to_str().unwrap().to_string());
                    out.push((label, key.button, key.needs_arrows != 0));
                    free(key.label as *mut c_void);
                }
                free(keys as *mut c_void);
                (out, arrows)
            });
            let (keys, arrows) = Palisade::request_keys_given(&params("5x5n5"), mode);
            let ours: Vec<_> = keys.into_iter().map(|k| (k.label, k.button, k.needs_arrows)).collect();
            assert_eq!((ours, arrows), theirs, "mode {mode}");
        }
    }

    // ---- The parts on their own ----

    #[test]
    fn params_round_trip() {
        for (text, w, h, k) in [("5x5n5", 5, 5, 5), ("15x12n10", 15, 12, 10), ("1x8n2", 1, 8, 2)] {
            let p = params(text);
            assert_eq!((p.w, p.h, p.k), (w, h, k));
            assert_eq!(Palisade::encode_params(&p, true), text);
            assert_eq!(Palisade::encode_params(&p, false), text);
        }
        // What is left out follows the width.
        let p = params("6");
        assert_eq!((p.w, p.h, p.k), (6, 6, 6));
        let p = params("6n4");
        assert_eq!((p.w, p.h, p.k), (6, 6, 4));
        let p = params("6x4");
        assert_eq!((p.w, p.h, p.k), (6, 4, 6));
    }

    #[test]
    fn presets_are_valid() {
        let mut n = 0;
        while let Some((name, p)) = Palisade::fetch_preset(n) {
            assert_eq!(Palisade::validate_params(&p, true), None, "{name}");
            assert_eq!(name, format!("{} x {}, regions of size {}", p.w, p.h, p.k));
            n += 1;
        }
        assert_eq!(n, 4);
        assert_eq!(Palisade::encode_params(&Palisade::default_params(), true), "5x5n5");
    }

    #[test]
    fn bad_params_are_refused() {
        let msg =
            |text: &str, full| Palisade::validate_params(&params(text), full).map(|e| e.to_str().unwrap());
        assert_eq!(msg("5x5n0", false), Some("Region size must be at least one"));
        assert_eq!(msg("0x5n5", false), Some("Width must be at least one"));
        assert_eq!(msg("5x0n5", false), Some("Height must be at least one"));
        assert_eq!(msg("5x5n4", false), Some("Region size must divide grid area"));
        assert_eq!(msg("65536x65536n4", false), Some("Width times height must not be unreasonably large"));
        // Playable if someone else made it, but not to be generated.
        assert_eq!(msg("5x5n25", false), None);
        assert_eq!(msg("5x5n25", true), Some("Region size must be less than the grid area"));
        assert_eq!(msg("4x4n2", false), None);
        assert_eq!(msg("4x4n2", true), Some("Region size can't be two unless width or height is one"));
        assert_eq!(msg("1x8n2", true), None);
        assert_eq!(msg("8x1n2", true), None);
    }

    #[test]
    fn bad_descriptions_are_refused() {
        let p = params("3x3n3");
        let msg = |desc: &[u8]| Palisade::validate_desc(&p, desc).map(|e| e.to_bytes().to_vec());
        assert_eq!(msg(b"323c323"), None);
        assert_eq!(msg(b"i"), None);
        assert_eq!(msg(b"j"), Some(b"Data describes too many squares".to_vec()));
        assert_eq!(msg(b"3233323231"), Some(b"Data describes too many squares".to_vec()));
        assert_eq!(msg(b"7"), Some(b"Invalid (too large) number: '7'".to_vec()));
        assert_eq!(msg(b"B"), Some(b"Invalid character in data: 'B'".to_vec()));
        assert_eq!(msg(b"\t"), Some(b"Invalid (unprintable) character in data".to_vec()));
    }

    #[test]
    fn generated_puzzles_are_solvable_and_the_answer_solves_them() {
        for p in ["5x5n5", "8x6n6", "6x6n4", "1x10n2", "9x6n3", "6x6n12"] {
            for seed in ["one", "two", "three"] {
                let (state, aux) = game(p, seed);
                let wh = (state.params.w * state.params.h) as usize;
                assert_eq!(aux.len(), wh + 1, "{p}");
                assert!(aux.starts_with('S'));

                // The solver gets there without the stored answer, and to
                // the same place.
                let found = Palisade::solve(&state, &state, None).unwrap();
                assert_eq!(found, aux, "{p} {seed}");

                let done = played(&state, &aux);
                assert!(done.completed && done.cheated);
                assert!(is_solved(&done.params, &done.clues, &done.borders));
                assert_eq!(Palisade::status(&done), 1);
                assert_eq!(Palisade::status(&state), 0);

                // Every region is of the right size, and every clue counts
                // its square's boundaries.
                let mut dsf = Dsf::new(wh);
                build_dsf(state.params.w, state.params.h, &done.borders, &mut dsf, true);
                for i in 0..wh {
                    assert_eq!(dsf.size(i) as i32, state.params.k, "{p} {seed}");
                    if state.clues[i] != EMPTY {
                        assert_eq!(bitcount(done.borders[i] & BORDER_MASK), state.clues[i] as i32);
                    }
                }
            }
        }
    }

    #[test]
    fn descriptions_run_the_blanks_together() {
        let (desc, _) = rust_desc("8x6n6", "blanks");
        let mut squares = 0;
        for c in desc.bytes() {
            squares += if c.is_ascii_digit() { 1 } else { (c - b'a') as i32 + 1 };
        }
        // Blanks at the very end are left off.
        assert!(squares <= 48 && squares > 48 - 26, "{desc}");
        assert!(desc.as_bytes().last().unwrap().is_ascii_digit(), "{desc}");
        // Some clue was taken away, or it would be no puzzle.
        assert!(desc.bytes().any(|c| c.is_ascii_lowercase()), "{desc}");
        // No two runs of blanks side by side unless the first is full.
        for pair in desc.as_bytes().windows(2) {
            if pair[0].is_ascii_lowercase() && pair[1].is_ascii_lowercase() {
                assert_eq!(pair[0], b'z', "{desc}");
            }
        }
    }

    #[test]
    fn a_new_game_has_only_its_rim() {
        let state = Palisade::new_game(&params("3x2n3"), b"3a2b2");
        assert_eq!(*state.clues, [3, EMPTY, 2, EMPTY, EMPTY, 2]);
        assert_eq!(
            state.borders,
            [
                BORDER_U | BORDER_L,
                BORDER_U,
                BORDER_U | BORDER_R,
                BORDER_D | BORDER_L,
                BORDER_D,
                BORDER_D | BORDER_R
            ]
        );
        assert!(!state.completed && !state.cheated);
        // One region of everything is done before it starts.
        assert!(Palisade::new_game(&params("3x2n6"), b"f").completed);
    }

    #[test]
    fn moves_flip_edges_and_finish_the_game() {
        // Three rows of three.
        let state = Palisade::new_game(&params("3x3n3"), b"323c323");
        let wall = |y: i32, s: &State| {
            let mut s = s.clone();
            for x in 0..3 {
                s = played(&s, &format!("F{x},{y},{BORDER_D}F{x},{},{BORDER_U}", y + 1));
            }
            s
        };
        let one = wall(0, &state);
        assert!(!one.completed);
        assert_eq!(one.borders[0], BORDER_U | BORDER_L | BORDER_D);
        assert_eq!(one.borders[3], BORDER_U | BORDER_L);
        let two = wall(1, &one);
        assert!(two.completed && !two.cheated);
        assert_eq!(Palisade::status(&two), 1);

        // Flipping an edge back leaves the game finished, as the C does.
        let undone = played(&two, &format!("F0,0,{BORDER_D}F0,1,{BORDER_U}"));
        assert!(undone.completed);
        assert_eq!(undone.borders[0], BORDER_U | BORDER_L);

        // Marks that an edge is not a boundary do not count as walls.
        let marked = played(&state, &format!("F0,0,{}F1,0,{}", disabled(BORDER_R), disabled(BORDER_L)));
        assert_eq!(marked.borders[0], BORDER_U | BORDER_L | disabled(BORDER_R));
        assert!(!marked.completed);
    }

    #[test]
    fn bad_moves_are_refused() {
        let state = Palisade::new_game(&params("3x3n3"), b"323c323");
        for mv in [
            "",
            "X",
            "F",
            "F1,1",
            "F1,1,",
            "F3,0,2",
            "F0,3,2",
            "F-1,0,2",
            // The rim is not to be flipped.
            "F0,0,1",
            "F0,0,8",
            "F2,2,2",
            "F2,2,4",
            // Rubbish after a good flip.
            "F1,1,1x",
            "F1,1,1F9,9,1",
            // Solutions of the wrong length.
            "S",
            "SAAAAAAAA",
            "SAAAAAAAAAA",
        ] {
            let got = Palisade::execute_move(&state, mv.as_bytes());
            if mv.is_empty() {
                // Nothing to do is not an error in the C either.
                assert!(got.is_some());
            } else {
                assert!(got.is_none(), "{mv:?} accepted");
            }
        }
        assert!(Palisade::execute_move(&state, b"F1,1,1").is_some());
    }

    #[test]
    fn a_solution_marks_every_other_edge_as_open() {
        let state = Palisade::new_game(&params("2x1n1"), b"44");
        let all = BORDER_MASK | b'@';
        let done = played(&state, &format!("S{}{}", all as char, all as char));
        assert_eq!(done.borders, [BORDER_MASK, BORDER_MASK]);
        let open = played(&state, &format!("S{}{}", (b'@' | 13) as char, (b'@' | 7) as char));
        assert_eq!(open.borders, [13 | disabled(2), 7 | disabled(8)]);
        assert!(open.cheated && open.completed);
    }

    #[test]
    fn edge_flags_cycle_through_the_three_states() {
        let (yes, no) = (BORDER_R, disabled(BORDER_R));
        let (back, back_no) = (BORDER_L, disabled(BORDER_L));
        // Left click: unknown to boundary, boundary to not one, and from
        // that back to unknown.
        assert_eq!(edge_flags(0, 1, false), Some((yes, back)));
        assert_eq!(edge_flags(yes, 1, false), Some((yes | no, back | back_no)));
        assert_eq!(edge_flags(no, 1, false), Some((no, back_no)));
        // Right click: the other way round.
        assert_eq!(edge_flags(0, 1, true), Some((no, back_no)));
        assert_eq!(edge_flags(no, 1, true), Some((yes | no, back | back_no)));
        assert_eq!(edge_flags(yes, 1, true), Some((yes, back)));
        // Both marks at once, which no click makes.
        assert_eq!(edge_flags(yes | no, 1, false), None);
        // The other sides of the square make no difference.
        assert_eq!(edge_flags(BORDER_U | disabled(BORDER_D), 1, false), Some((yes, back)));
    }

    #[test]
    fn clicks_pick_the_nearest_edge() {
        let state = Palisade::new_game(&params("3x3n3"), b"323c323");
        let mut ui = Palisade::new_ui(Some(&state));
        let ds = DrawState { tilesize: 48, grid: None };
        let m = ds.margin();
        let at = |tx: i32, ty: i32, fx: i32, fy: i32| (m + 48 * tx + fx, m + 48 * ty + fy);

        // Near the right side of the middle square.
        let (x, y) = at(1, 1, 44, 24);
        let mv = made(Palisade::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON));
        assert_eq!(mv, format!("F1,1,{BORDER_R}F2,1,{BORDER_L}"));
        assert_eq!((ui.x, ui.y, ui.show), (4, 3, false));

        // Near its top, with the other button.
        let (x, y) = at(1, 1, 24, 3);
        let mv = made(Palisade::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::RIGHT_BUTTON));
        assert_eq!(mv, format!("F1,1,{}F1,0,{}", disabled(BORDER_U), disabled(BORDER_D)));
        assert_eq!((ui.x, ui.y), (3, 2));

        // The rim does nothing, and nor does a click off the grid.
        let (x, y) = at(0, 0, 3, 24);
        assert!(matches!(
            Palisade::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON),
            Move::Unused
        ));
        let (x, y) = at(3, 1, 3, 24);
        assert!(matches!(
            Palisade::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON),
            Move::Unused
        ));
    }

    #[test]
    fn the_cursor_walks_edges_and_select_sets_them() {
        let state = Palisade::new_game(&params("3x3n3"), b"323c323");
        let mut ui = Palisade::new_ui(Some(&state));
        ui.show = false;
        ui.legacy_cursor = false;
        let key = |ui: &mut Ui, b: i32| Palisade::interpret_move(&state, ui, None, 0, 0, b);

        // The first press only shows the cursor, in the first square.
        assert!(matches!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert_eq!((ui.x, ui.y, ui.show), (1, 1, true));
        // In a square there is nothing to set.
        assert!(matches!(key(&mut ui, ffi::CURSOR_SELECT), Move::NoEffect));

        // One step right is the edge between the first two squares.
        assert!(matches!(key(&mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate));
        assert_eq!((ui.x, ui.y), (2, 1));
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT)), format!("F1,0,{BORDER_L}F0,0,{BORDER_R}"));
        assert_eq!(
            made(key(&mut ui, ffi::CURSOR_SELECT2)),
            format!("F1,0,{}F0,0,{}", disabled(BORDER_L), disabled(BORDER_R))
        );

        // Down to a corner, where there is nothing either, then to the
        // edge under the first square.
        assert!(matches!(key(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate));
        assert!(matches!(key(&mut ui, ffi::CURSOR_SELECT), Move::NoEffect));
        assert!(matches!(key(&mut ui, ffi::CURSOR_LEFT), Move::UiUpdate));
        assert_eq!((ui.x, ui.y), (1, 2));
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT)), format!("F0,1,{BORDER_U}F0,0,{BORDER_D}"));

        // It stops short of the rim.
        for _ in 0..10 {
            let _ = key(&mut ui, ffi::CURSOR_LEFT);
            let _ = key(&mut ui, ffi::CURSOR_UP);
        }
        assert_eq!((ui.x, ui.y), (1, 1));
        for _ in 0..10 {
            let _ = key(&mut ui, ffi::CURSOR_RIGHT);
            let _ = key(&mut ui, ffi::CURSOR_DOWN);
        }
        assert_eq!((ui.x, ui.y), (5, 5));
    }

    #[test]
    fn the_old_cursor_moves_by_squares_and_sets_sides() {
        let state = Palisade::new_game(&params("3x3n3"), b"323c323");
        let mut ui = Palisade::new_ui(Some(&state));
        ui.legacy_cursor = true;
        ui.x = 2;
        ui.y = 1;
        let key = |ui: &mut Ui, b: i32| Palisade::interpret_move(&state, ui, None, 0, 0, b);

        // From an edge it snaps to the middle of squares.
        assert!(matches!(key(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate));
        assert_eq!((ui.x, ui.y), (3, 3));

        // Control with an arrow walls that side, Shift opens it.
        assert_eq!(
            made(key(&mut ui, ffi::MOD_CTRL | ffi::CURSOR_RIGHT)),
            format!("F1,1,{BORDER_R}F2,1,{BORDER_L}")
        );
        assert_eq!(
            made(key(&mut ui, ffi::MOD_SHFT | ffi::CURSOR_UP)),
            format!("F1,1,{}F1,0,{}", disabled(BORDER_U), disabled(BORDER_D))
        );
        // The letters do the same.
        assert_eq!(made(key(&mut ui, b'l' as i32)), format!("F1,1,{BORDER_R}F2,1,{BORDER_L}"));
        assert_eq!(
            made(key(&mut ui, b'J' as i32)),
            format!("F1,1,{}F1,2,{}", disabled(BORDER_D), disabled(BORDER_U))
        );
        assert_eq!((ui.x, ui.y), (3, 3));

        // At the rim there is no side to set.
        ui.x = 1;
        assert!(matches!(key(&mut ui, b'h' as i32), Move::Unused));

        // Without the old cursor the letters only move.
        ui.legacy_cursor = false;
        ui.x = 3;
        assert!(matches!(key(&mut ui, b'l' as i32), Move::UiUpdate));
        assert_eq!((ui.x, ui.y), (4, 3));
    }

    #[test]
    fn prefs_round_trip() {
        let mut ui = Palisade::new_ui(None);
        let prefs = Palisade::get_prefs(&ui);
        assert_eq!(prefs.len(), 2);
        match &prefs[PREF_CURSOR_MODE] {
            ConfigItem::Choices { kw, selected, .. } => {
                assert_eq!(kw.unwrap().to_str().unwrap(), "cursor-mode");
                assert_eq!(*selected, 0);
            }
            _ => panic!("cursor mode should be a choice"),
        }
        match &prefs[PREF_CLEAR_COMPLETE_REGIONS] {
            ConfigItem::Boolean { kw, value, .. } => {
                assert_eq!(kw.unwrap().to_str().unwrap(), "clear-complete-regions");
                assert!(!*value);
            }
            _ => panic!("clearing should be a tick box"),
        }
        ui.legacy_cursor = true;
        ui.clear_complete_regions = true;
        match &Palisade::get_prefs(&ui)[PREF_CURSOR_MODE] {
            ConfigItem::Choices { selected, .. } => assert_eq!(*selected, 1),
            _ => unreachable!(),
        }
    }

    #[test]
    fn text_format_draws_the_grid() {
        let state = Palisade::new_game(&params("2x2n2"), b"3a2a");
        let state = played(&state, &format!("F0,0,{BORDER_D}F0,1,{BORDER_U}"));
        let state = played(&state, &format!("F0,0,{}F1,0,{}", disabled(BORDER_R), disabled(BORDER_L)));
        assert_eq!(
            Palisade::text_format(&state),
            "+---+---+\n\
             | 3 x   |\n\
             +---+   +\n\
             | 2     |\n\
             +---+---+\n"
        );
    }

    #[test]
    fn only_an_honest_finish_flashes() {
        let state = Palisade::new_game(&params("3x3n3"), b"323c323");
        let mut ui = Palisade::new_ui(None);
        let mut done = state.clone();
        done.completed = true;
        assert_eq!(Palisade::flash_length(&state, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Palisade::flash_length(&done, &done, 1, &mut ui), 0.0);
        let mut cheated = done.clone();
        cheated.cheated = true;
        assert_eq!(Palisade::flash_length(&state, &cheated, 1, &mut ui), 0.0);
        assert_eq!(Palisade::anim_length(&state, &done, 1, &mut ui), 0.0);
    }

    #[test]
    fn sizes_follow_the_tile() {
        let p = params("5x4n5");
        let (w, h) = Palisade::compute_size(&p, 48, None);
        let ds = DrawState { tilesize: 48, grid: None };
        assert_eq!(w, 5 * 48 + ds.width() + 2 * ds.margin());
        assert_eq!(h, 4 * 48 + ds.width() + 2 * ds.margin());
    }
}
