//! Unequal: a Latin square with greater-than signs between some of the
//! squares (or, in Adjacent mode, bars between every pair of neighbours
//! whose numbers differ by one).
//!
//! Ported from `unequal.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::latin::{
    latin_counts_ok, latin_generate, LatinSolver, LatinUser, Levels, DIFF_AMBIGUOUS, DIFF_IMPOSSIBLE,
    DIFF_UNFINISHED,
};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const DIFF_LATIN: i32 = 0;
const DIFF_EASY: i32 = 1;
const DIFF_SET: i32 = 2;
const DIFF_EXTREME: i32 = 3;
const DIFF_RECURSIVE: i32 = 4;
const DIFFCOUNT: i32 = 5;
const DIFF_NAMES: [&str; 5] = ["Trivial", "Easy", "Tricky", "Extreme", "Recursive"];
const DIFF_CHARS: &[u8; 5] = b"tekxr";

const LEVELS: Levels = Levels {
    simple: DIFF_LATIN,
    set_0: DIFF_SET,
    set_1: DIFF_EXTREME,
    forcing: DIFF_EXTREME,
    recursive: DIFF_RECURSIVE,
};

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_TEXT: i32 = 2;
const COL_GUESS: i32 = 3;
const COL_ERROR: i32 = 4;
const COL_PENCIL: i32 = 5;
const COL_HIGHLIGHT: i32 = 6;
const COL_LOWLIGHT: i32 = 7;
const COL_SPENT: i32 = COL_LOWLIGHT;
const NCOLOURS: usize = 8;

const PREF_PENCIL_KEEP_HIGHLIGHT: usize = 0;

const FLASH_TIME: f32 = 0.4;

const MODE_UNEQUAL: i32 = 0;
const MODE_ADJACENT: i32 = 1;

const F_IMMUTABLE: u32 = 1;
const F_ADJ_UP: u32 = 2;
const F_ADJ_RIGHT: u32 = 4;
const F_ADJ_DOWN: u32 = 8;
const F_ADJ_LEFT: u32 = 16;
const F_ERROR: u32 = 32;
const F_ERROR_UP: u32 = 64;
const F_ERROR_RIGHT: u32 = 128;
const F_ERROR_DOWN: u32 = 256;
const F_ERROR_LEFT: u32 = 512;
const F_SPENT_UP: u32 = 1024;
const F_SPENT_RIGHT: u32 = 2048;
const F_SPENT_DOWN: u32 = 4096;
const F_SPENT_LEFT: u32 = 8192;
const F_ERROR_MASK: u32 = F_ERROR | F_ERROR_UP | F_ERROR_RIGHT | F_ERROR_DOWN | F_ERROR_LEFT;
const F_SPENT_MASK: u32 = F_SPENT_UP | F_SPENT_RIGHT | F_SPENT_DOWN | F_SPENT_LEFT;

/// The spent flag for a sign, from the flag for the sign itself.
fn adj_to_spent(f: u32) -> u32 {
    f << 9
}

/// A neighbour: the flag for a sign pointing that way, the flag the
/// neighbour has for the sign pointing back, the flag for an error
/// that way, and the step.
struct Adj {
    f: u32,
    fo: u32,
    fe: u32,
    dx: i32,
    dy: i32,
}

const ADJTHAN: [Adj; 4] = [
    Adj { f: F_ADJ_UP, fo: F_ADJ_DOWN, fe: F_ERROR_UP, dx: 0, dy: -1 },
    Adj { f: F_ADJ_RIGHT, fo: F_ADJ_LEFT, fe: F_ERROR_RIGHT, dx: 1, dy: 0 },
    Adj { f: F_ADJ_DOWN, fo: F_ADJ_UP, fe: F_ERROR_DOWN, dx: 0, dy: 1 },
    Adj { f: F_ADJ_LEFT, fo: F_ADJ_RIGHT, fe: F_ERROR_LEFT, dx: -1, dy: 0 },
];

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    order: i32,
    diff: i32,
    mode: i32,
}

const fn preset(order: i32, diff: i32, mode: i32) -> Params {
    Params { order, diff, mode }
}

const PRESETS: [Params; 12] = [
    preset(4, DIFF_EASY, 0),
    preset(5, DIFF_EASY, 0),
    preset(5, DIFF_SET, 0),
    preset(5, DIFF_SET, 1),
    preset(5, DIFF_EXTREME, 0),
    preset(6, DIFF_EASY, 0),
    preset(6, DIFF_SET, 0),
    preset(6, DIFF_SET, 1),
    preset(6, DIFF_EXTREME, 0),
    preset(7, DIFF_SET, 0),
    preset(7, DIFF_SET, 1),
    preset(7, DIFF_EXTREME, 0),
];

pub struct State {
    order: i32,
    completed: bool,
    cheated: bool,
    mode: i32,
    /// The number in each square, row by row; 0 for none.
    nums: Vec<u8>,
    /// Pencil marks: whether `n + 1` is marked at `(x, y)` is at
    /// `(x * order + y) * order + n`. (Column by column, like the
    /// solver's cube, which is copied here for the hint move.)
    hints: Vec<u8>,
    flags: Vec<u32>,
}

/// A copy is not completed and not cheated, whatever the original is:
/// the C's `dup_game` leaves those out. So they are true only of the
/// very position that the finishing move, or Solve, led to; the midend
/// compares a copy of it with the next position, and the flash plays
/// again if that is complete too.
impl Clone for State {
    fn clone(&self) -> State {
        State {
            order: self.order,
            completed: false,
            cheated: false,
            mode: self.mode,
            nums: self.nums.clone(),
            hints: self.hints.clone(),
            flags: self.flags.clone(),
        }
    }
}

impl State {
    fn blank(order: i32, mode: i32) -> State {
        let o = order as usize;
        State {
            order,
            completed: false,
            cheated: false,
            mode,
            nums: vec![0; o * o],
            hints: vec![0; o * o * o],
            flags: vec![0; o * o],
        }
    }

    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.order + x) as usize
    }

    fn hint_at(&self, x: i32, y: i32, n: i32) -> usize {
        ((x * self.order + y) * self.order + n) as usize
    }
}

pub struct Ui {
    hx: i32,
    hy: i32,
    hshow: bool,
    hpencil: bool,
    /// Whether the highlight was put there with the keyboard.
    hcursor: bool,
    pencil_keep_highlight: bool,
}

pub struct DrawState {
    tilesize: i32,
    order: i32,
    started: bool,
    mode: i32,
    nums: Vec<u8>,
    hints: Vec<u8>,
    flags: Vec<u32>,
    hx: i32,
    hy: i32,
    hshow: bool,
    hpencil: bool,
    hflash: bool,
}

impl DrawState {
    fn gap(&self) -> i32 {
        self.tilesize / 2
    }

    fn square(&self) -> i32 {
        self.tilesize + self.gap()
    }

    fn border(&self) -> i32 {
        self.tilesize / 2
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.square() + self.border()
    }

    fn square_at(&self, x: i32) -> i32 {
        (x - self.border() + self.square()) / self.square() - 1
    }
}

/// The character for a number: digits from 1 up to order 9; above
/// that, digits from 0 and then letters.
fn n2c(n: u8, order: i32) -> u8 {
    if n == 0 {
        return b' ';
    }
    if order < 10 {
        if n < 10 {
            return b'0' + n;
        }
    } else {
        if n < 11 {
            return b'0' + n - 1;
        }
        let n = n - 11;
        if n <= 26 {
            return b'A' + n;
        }
    }
    b'?'
}

/// The number for a character or key, 0 for one that clears, -1 for
/// anything else.
fn c2n(c: i32, order: i32) -> i32 {
    if !(0..=0xff).contains(&c) {
        return -1;
    }
    let c = c as u8;
    if c == b' ' || c == 8 {
        return 0;
    }
    if order < 10 {
        if c.is_ascii_digit() {
            return (c - b'0') as i32;
        }
    } else {
        if c.is_ascii_digit() {
            return (c - b'0') as i32 + 1;
        }
        if c.is_ascii_uppercase() {
            return (c - b'A') as i32 + 11;
        }
        if c.is_ascii_lowercase() {
            return (c - b'a') as i32 + 11;
        }
    }
    -1
}

/// Whether the number at `(x, y)` of `grid` agrees with its neighbours
/// about the signs around it. With `me`, the ones it does not are
/// flagged.
fn check_num_adj(grid: &[u8], state: &mut State, x: i32, y: i32, me: bool) -> bool {
    let o = state.order;
    let here = state.at(x, y);
    let f = state.flags[here];
    let mut ret = true;

    for adj in &ADJTHAN {
        let (nx, ny) = (x + adj.dx, y + adj.dy);
        if nx < 0 || nx >= o || ny < 0 || ny >= o {
            continue;
        }

        let n = grid[here] as i32;
        let dn = grid[(ny * o + nx) as usize] as i32;
        assert!(n != 0);
        if dn == 0 {
            continue;
        }

        if state.mode == MODE_ADJACENT {
            let gd = (n - dn).abs();
            // A bar where the numbers are not one apart, or none
            // where they are.
            if (f & adj.f != 0) != (gd == 1) {
                if me {
                    state.flags[here] |= adj.fe;
                }
                ret = false;
            }
        } else if f & adj.f != 0 && n <= dn {
            if me {
                state.flags[here] |= adj.fe;
            }
            ret = false;
        }
    }
    ret
}

/// Whether the number at `(x, y)` is the only one of its kind in its
/// row and column.
fn check_num_error(grid: &[u8], state: &mut State, x: i32, y: i32, mark_errors: bool) -> bool {
    let o = state.order;
    let val = grid[(y * o + x) as usize];
    assert!(val != 0);

    let mut ret = true;
    for yy in 0..o {
        if yy != y && grid[(yy * o + x) as usize] == val {
            ret = false;
        }
    }
    for xx in 0..o {
        if xx != x && grid[(y * o + xx) as usize] == val {
            ret = false;
        }
    }

    if !ret && mark_errors {
        let here = state.at(x, y);
        state.flags[here] |= F_ERROR;
    }
    ret
}

/// Whether a grid is a finished solution of the puzzle in `state`: 1
/// if so. Otherwise 0 or -1, which mostly mean unfinished and wrong,
/// though (as in the C) it is the last square looked at that decides
/// between them. `grid` of `None` is the state's own numbers, and the
/// errors found are then flagged in the state.
fn check_complete(grid: Option<&[u8]>, state: &mut State) -> i32 {
    let o = state.order;
    let mark_errors = grid.is_none();
    let own;
    let grid = match grid {
        Some(grid) => grid,
        None => {
            own = state.nums.clone();
            &own[..]
        }
    };

    let mut ret = 1;
    for x in 0..o {
        for y in 0..o {
            let here = (y * o + x) as usize;
            if mark_errors {
                state.flags[here] &= !F_ERROR_MASK;
            }
            if grid[here] == 0 {
                ret = 0;
            } else {
                if !check_num_error(grid, state, x, y, mark_errors) {
                    ret = -1;
                }
                if !check_num_adj(grid, state, x, y, mark_errors) {
                    ret = -1;
                }
            }
        }
    }
    if ret == 1 && !latin_counts_ok(grid, o as usize) {
        ret = -1;
    }
    ret
}

// ---- Solver ----

/// A greater-than sign: the square at `g` is more than the one at `l`.
struct Link {
    gx: usize,
    gy: usize,
    lx: usize,
    ly: usize,
}

/// What the Latin square solver is told about this puzzle: the signs.
struct SolverCtx<'a> {
    order: i32,
    mode: i32,
    flags: &'a [u32],
    links: Vec<Link>,
}

impl SolverCtx<'_> {
    fn new(state: &State) -> SolverCtx<'_> {
        let o = state.order;
        let mut links = Vec::new();
        if state.mode != MODE_ADJACENT {
            for x in 0..o {
                for y in 0..o {
                    let f = state.flags[state.at(x, y)];
                    for adj in &ADJTHAN {
                        if f & adj.f != 0 {
                            links.push(Link {
                                gx: x as usize,
                                gy: y as usize,
                                lx: (x + adj.dx) as usize,
                                ly: (y + adj.dy) as usize,
                            });
                        }
                    }
                }
            }
        }
        SolverCtx { order: o, mode: state.mode, flags: &state.flags, links }
    }

    /// The least and greatest numbers (less one) that can still go at
    /// a square.
    fn nminmax(solver: &LatinSolver, x: usize, y: usize) -> (usize, usize) {
        let o = solver.o;
        let placed = solver.grid[y * o + x] as usize;
        if placed > 0 {
            return (placed - 1, placed - 1);
        }
        let base = solver.cubepos(x, y, 1);
        let (mut min, mut max) = (o, 0);
        for n in 0..o {
            if solver.possible(base + n) {
                max = max.max(n);
                min = min.min(n);
            }
        }
        (min, max)
    }

    /// A square that is greater than another cannot be as small as the
    /// least the other could be, and the other cannot be as large as
    /// the greatest this one could be.
    fn links(&self, solver: &mut LatinSolver) -> i32 {
        let o = solver.o;
        let mut nchanged = 0;

        for link in &self.links {
            let (_, gmax) = Self::nminmax(solver, link.gx, link.gy);
            let (lmin, _) = Self::nminmax(solver, link.lx, link.ly);
            let gbase = solver.cubepos(link.gx, link.gy, 1);
            let lbase = solver.cubepos(link.lx, link.ly, 1);

            for j in 0..o {
                if solver.possible(gbase + j) && j < lmin + 1 {
                    solver.rule_out(gbase + j);
                    nchanged += 1;
                }
                // (`j > gmax - 1`, where `gmax` may be 0.)
                if solver.possible(lbase + j) && j + 1 > gmax {
                    solver.rule_out(lbase + j);
                    nchanged += 1;
                }
            }
        }
        nchanged
    }

    /// Adjacent mode: next to a placed number, a bar leaves only the
    /// numbers one away from it and no bar rules those out.
    fn adjacent(&self, solver: &mut LatinSolver) -> i32 {
        let o = solver.o as i32;
        let mut nchanged = 0;

        for x in 0..o {
            for y in 0..o {
                let here = solver.grid[(y * o + x) as usize] as i32;
                if here == 0 {
                    continue;
                }
                for adj in &ADJTHAN {
                    let isadjacent = self.flags[(y * o + x) as usize] & adj.f != 0;
                    let (nx, ny) = (x + adj.dx, y + adj.dy);
                    if nx < 0 || ny < 0 || nx >= o || ny >= o {
                        continue;
                    }
                    let base = solver.cubepos(nx as usize, ny as usize, 1);
                    for n in 0..o {
                        let gd = (n + 1 - here).abs();
                        if isadjacent == (gd == 1) {
                            continue;
                        }
                        if solver.possible(base + n as usize) {
                            solver.rule_out(base + n as usize);
                            nchanged += 1;
                        }
                    }
                }
            }
        }
        nchanged
    }

    /// Adjacent mode: a number can go next to a square only if some
    /// number still possible in that square allows it.
    fn adjacent_set(&self, solver: &mut LatinSolver) -> i32 {
        let o = solver.o as i32;
        let mut nchanged = 0;
        let mut scratch = vec![false; o as usize];

        for x in 0..o {
            for y in 0..o {
                let here = solver.cubepos(x as usize, y as usize, 1);
                for adj in &ADJTHAN {
                    let isadjacent = self.flags[(y * o + x) as usize] & adj.f != 0;
                    let (nx, ny) = (x + adj.dx, y + adj.dy);
                    if nx < 0 || ny < 0 || nx >= o || ny >= o {
                        continue;
                    }

                    // What the neighbour could be, given what this
                    // square could be.
                    scratch.fill(false);
                    for n in 0..o {
                        if !solver.possible(here + n as usize) {
                            continue;
                        }
                        if isadjacent {
                            if n > 0 {
                                scratch[n as usize - 1] = true;
                            }
                            if n + 1 < o {
                                scratch[n as usize + 1] = true;
                            }
                        } else {
                            for nn in 0..o {
                                if (nn - n).abs() > 1 {
                                    scratch[nn as usize] = true;
                                }
                            }
                        }
                    }

                    let base = solver.cubepos(nx as usize, ny as usize, 1);
                    for n in 0..o as usize {
                        if !scratch[n] && solver.possible(base + n) {
                            solver.rule_out(base + n);
                            nchanged += 1;
                        }
                    }
                }
            }
        }
        nchanged
    }
}

impl LatinUser for SolverCtx<'_> {
    fn solve(&mut self, solver: &mut LatinSolver, level: i32) -> i32 {
        match (level, self.mode) {
            (DIFF_EASY, MODE_ADJACENT) => self.adjacent(solver),
            (DIFF_EASY, _) => self.links(solver),
            (DIFF_SET, MODE_ADJACENT) => self.adjacent_set(solver),
            _ => 0,
        }
    }

    fn valid(&mut self, solver: &LatinSolver) -> bool {
        let o = self.order;
        let grid = |x: i32, y: i32| solver.grid[(y * o + x) as usize] as i32;

        if self.mode == MODE_ADJACENT {
            // (The last row and column are not looked at from their
            // own side, as in the C; their neighbours look at them.)
            for x in 0..o - 1 {
                for y in 0..o - 1 {
                    let v = grid(x, y);
                    for adj in &ADJTHAN {
                        let should_be_adj = self.flags[(y * o + x) as usize] & adj.f != 0;
                        let (nx, ny) = (x + adj.dx, y + adj.dy);
                        if nx < 0 || ny < 0 || nx >= o || ny >= o {
                            continue;
                        }
                        let is_adj = (v - grid(nx, ny)).abs() == 1;
                        if is_adj != should_be_adj {
                            return false;
                        }
                    }
                }
            }
            true
        } else {
            self.links.iter().all(|link| {
                solver.grid[link.gy * o as usize + link.gx] > solver.grid[link.ly * o as usize + link.lx]
            })
        }
    }
}

/// Solves the state's own numbers as far as methods up to `maxdiff`
/// go, and leaves what could still go in each square as its pencil
/// marks. Returns -1 if there is no solution, 0 if it did not finish,
/// 1 if it did and 2 if there are several solutions.
fn solver_state(state: &mut State, maxdiff: i32) -> i32 {
    let (mut solver, ok) = LatinSolver::new_partial(&state.nums, state.order as usize);
    let diff = if ok {
        let mut ctx = SolverCtx::new(state);
        solver.solve(maxdiff, &LEVELS, &mut ctx)
    } else {
        DIFF_IMPOSSIBLE
    };
    if ok {
        state.nums.copy_from_slice(&solver.grid);
    }
    for (hint, &possible) in state.hints.iter_mut().zip(solver.candidates()) {
        *hint = possible as u8;
    }

    match diff {
        DIFF_IMPOSSIBLE => -1,
        DIFF_UNFINISHED => 0,
        DIFF_AMBIGUOUS => 2,
        _ => 1,
    }
}

/// The move that fills in a whole grid.
fn latin_desc(sq: &[u8], order: i32) -> String {
    let mut soln = String::with_capacity(sq.len() + 1);
    soln.push('S');
    soln.extend(sq.iter().map(|&n| n2c(n, order) as char));
    soln
}

// ---- Generator ----
//
// A clue is numbered five times its square, plus 0 to 3 for the sign on
// that side of it or 4 for the number in it.

/// Puts a clue into the puzzle from the solution, if it is not there
/// and can be. With `checkonly`, only says whether it could.
fn gg_place_clue(state: &mut State, ccode: i32, latin: &[u8], checkonly: bool) -> bool {
    let o = state.order;
    let (loc, which) = ((ccode / 5) as usize, (ccode % 5) as usize);
    let (x, y) = (loc as i32 % o, loc as i32 / o);
    assert!(loc < (o * o) as usize);

    if which == 4 {
        if state.nums[loc] != 0 {
            assert!(state.nums[loc] == latin[loc]);
            return false;
        }
        if !checkonly {
            state.nums[loc] = latin[loc];
        }
    } else {
        if state.mode == MODE_ADJACENT {
            return false;
        }
        let adj = &ADJTHAN[which];
        if state.flags[loc] & adj.f != 0 {
            return false;
        }
        let (lx, ly) = (x + adj.dx, y + adj.dy);
        if lx < 0 || ly < 0 || lx >= o || ly >= o {
            return false;
        }
        let lloc = (ly * o + lx) as usize;
        if latin[loc] <= latin[lloc] {
            return false;
        }
        if !checkonly {
            state.flags[loc] |= adj.f;
        }
    }
    true
}

/// Takes a clue out of the puzzle, if it is there.
fn gg_remove_clue(state: &mut State, ccode: i32) -> bool {
    let (loc, which) = ((ccode / 5) as usize, (ccode % 5) as usize);
    assert!(loc < (state.order * state.order) as usize);

    if which == 4 {
        if state.nums[loc] == 0 {
            return false;
        }
        state.nums[loc] = 0;
    } else {
        if state.mode == MODE_ADJACENT {
            return false;
        }
        if state.flags[loc] & ADJTHAN[which].f == 0 {
            return false;
        }
        state.flags[loc] &= !ADJTHAN[which].f;
    }
    true
}

/// The clue to add next: one for the square with the most numbers
/// still possible, and among those the fewest signs; the last such in
/// the list. Returns its place in `scratch`.
fn gg_best_clue(state: &mut State, scratch: &[i32], latin: &[u8]) -> usize {
    let o = state.order as usize;
    let mut maxposs = 0;
    let mut minclues = 5;
    let mut best = None;

    // What each square scores does not change as the list is gone
    // through, so it is worked out once a square.
    let mut scores: Vec<Option<(usize, usize)>> = vec![None; o * o];

    for i in (0..scratch.len()).rev() {
        if !gg_place_clue(state, scratch[i], latin, true) {
            continue;
        }
        let loc = (scratch[i] / 5) as usize;
        let (nposs, nclues) = *scores[loc].get_or_insert_with(|| {
            // (The pencil marks go column by column and this reads
            // them row by row, so these are the marks of the square
            // across the diagonal. It is what the C does.)
            let nposs = state.hints[loc * o..][..o].iter().filter(|&&h| h != 0).count();
            let nclues = ADJTHAN.iter().filter(|adj| state.flags[loc] & adj.f != 0).count();
            (nposs, nclues)
        });
        if nposs > maxposs || (nposs == maxposs && nclues < minclues) {
            best = Some(i);
            maxposs = nposs;
            minclues = nclues;
        }
    }
    best.expect("no clue left to add")
}

/// Adds clues to `new` until methods up to `difficulty` can solve it.
fn game_assemble(new: &mut State, scratch: &[i32], latin: &[u8], difficulty: i32) {
    let mut copy = new.clone();
    let difficulty = difficulty.min(DIFF_RECURSIVE - 1);

    while solver_state(&mut copy, difficulty) != 1 {
        let best = gg_best_clue(&mut copy, scratch, latin);
        gg_place_clue(new, scratch[best], latin, false);
        gg_place_clue(&mut copy, scratch[best], latin, false);
    }
}

/// Takes out each clue that the puzzle can be solved without.
fn game_strip(new: &mut State, scratch: &[i32], latin: &[u8], difficulty: i32) {
    let mut copy = State::blank(new.order, new.mode);

    for &ccode in scratch {
        if !gg_remove_clue(new, ccode) {
            continue;
        }
        copy.nums.copy_from_slice(&new.nums);
        copy.flags.copy_from_slice(&new.flags);
        if solver_state(&mut copy, difficulty) != 1 {
            let ret = gg_place_clue(new, ccode, latin, false);
            assert!(ret);
        }
    }
}

fn add_adjacent_flags(state: &mut State, latin: &[u8]) {
    let o = state.order;
    let one_apart = |a: usize, b: usize| (latin[a] as i32 - latin[b] as i32).abs() == 1;
    for y in 0..o {
        for x in 0..o {
            let here = (y * o + x) as usize;
            if x < o - 1 && one_apart(here, here + 1) {
                state.flags[here] |= F_ADJ_RIGHT;
                state.flags[here + 1] |= F_ADJ_LEFT;
            }
            if y < o - 1 && one_apart(here, here + o as usize) {
                state.flags[here] |= F_ADJ_DOWN;
                state.flags[here + o as usize] |= F_ADJ_UP;
            }
        }
    }
}

/// Reads a description, or says what is wrong with it.
fn load_game(params: &Params, desc: &[u8]) -> Result<State, &'static CStr> {
    let o = params.order;
    let area = (o * o) as usize;
    let mut state = State::blank(o, params.mode);
    let mut p = desc;
    let mut i = 0usize;

    while !p.is_empty() {
        // Letters skip squares.
        while let Some(&c) = p.first().filter(|c| c.is_ascii_lowercase()) {
            i += (c - b'a') as usize + 1;
            p = &p[1..];
        }
        if i >= area {
            return Err(c"Too much data to fit in grid");
        }
        if !p.first().is_some_and(|c| c.is_ascii_digit()) {
            return Err(c"Expecting number in game description");
        }
        let n = atoi(p);
        if n < 0 || n > o {
            return Err(c"Number out of range in game description");
        }
        state.nums[i] = n as u8;
        p = &p[digits(p)..];

        if state.nums[i] != 0 {
            state.flags[i] |= F_IMMUTABLE;
        }
        while let Some(&c) = p.first() {
            state.flags[i] |= match c {
                b'U' => F_ADJ_UP,
                b'R' => F_ADJ_RIGHT,
                b'D' => F_ADJ_DOWN,
                b'L' => F_ADJ_LEFT,
                _ => break,
            };
            p = &p[1..];
        }
        i += 1;
        if i < area && p.first() != Some(&b',') {
            return Err(c"Missing separator");
        }
        if p.first() == Some(&b',') {
            p = &p[1..];
        }
    }
    if i < area {
        return Err(c"Not enough data to fill grid");
    }

    for y in 0..o {
        for x in 0..o {
            for adj in &ADJTHAN {
                if state.flags[state.at(x, y)] & adj.f == 0 {
                    continue;
                }
                let (nx, ny) = (x + adj.dx, y + adj.dy);
                if nx < 0 || ny < 0 || nx >= o || ny >= o {
                    return Err(c"Flags go off grid");
                }
                // A bar is seen from both sides; a greater-than sign
                // cannot point both ways.
                let back = state.flags[state.at(nx, ny)] & adj.fo != 0;
                if back != (params.mode == MODE_ADJACENT) {
                    return Err(c"Flags contradicting each other");
                }
            }
        }
    }
    Ok(state)
}

pub struct Unequal;

impl Game for Unequal {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Unequal";
    const WINHELP_TOPIC: &'static CStr = c"games.unequal";
    const HTMLHELP_TOPIC: &'static CStr = c"unequal";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON | ffi::REQUIRE_NUMPAD;
    const HAS_PREFS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[0].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        let mode = if p.mode == MODE_ADJACENT { "Adjacent" } else { "Unequal" };
        Some((format!("{mode}: {}x{} {}", p.order, p.order, DIFF_NAMES[p.diff as usize]), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.order = atoi(string);
        let mut p = &string[digits(string)..];

        if let Some(rest) = p.strip_prefix(b"a") {
            p = rest;
            params.mode = MODE_ADJACENT;
        } else {
            params.mode = MODE_UNEQUAL;
        }

        if let Some(rest) = p.strip_prefix(b"d") {
            // A letter that is none of ours is a difficulty there is not.
            params.diff = DIFFCOUNT + 1;
            if let Some(&c) = rest.first() {
                if let Some(i) = DIFF_CHARS.iter().position(|&d| d == c) {
                    params.diff = i as i32;
                }
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}", params.order);
        if params.mode == MODE_ADJACENT {
            ret.push('a');
        }
        if full {
            ret.push('d');
            // (The C reads off the end of its table for a difficulty
            // there is not; here that is left as the bare `d`.)
            if let Some(&c) = usize::try_from(params.diff).ok().and_then(|d| DIFF_CHARS.get(d)) {
                ret.push(c as char);
            }
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Choices {
                name: c"Mode",
                kw: None,
                names: c":Unequal:Adjacent",
                kws: None,
                selected: params.mode,
            },
            ConfigItem::String { name: c"Size (s*s)", kw: None, value: format!("{}", params.order) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Trivial:Easy:Tricky:Extreme:Recursive",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { mode: cfg.choice(0), order: atoi(cfg.string(1)), diff: cfg.choice(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.order < 3 || params.order > 32 {
            return Some(c"Order must be between 3 and 32");
        }
        if params.diff >= DIFFCOUNT {
            return Some(c"Unknown difficulty rating");
        }
        if params.order < 5 && params.mode == MODE_ADJACENT && params.diff >= DIFF_SET {
            return Some(c"Order must be at least 5 for Adjacent puzzles of this difficulty.");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        const MAXTRIES: i32 = 50;

        let o = params.order;
        let o2 = o * o;
        let mut diff = params.diff;
        let mut ntries = 1;
        let mut state = State::blank(o, params.mode);

        // Every clue there could be: the numbers first, then the signs.
        let mut scratch: Vec<i32> = (0..o2 * 5).map(|i| (i % o2) * 5 + 4 - (i / o2)).collect();

        let sq = loop {
            let sq = latin_generate(o as usize, rs);

            // The numbers are tried, and later taken away, in a random
            // order of their own before the signs.
            let (numbers, signs) = scratch.split_at_mut(o2 as usize);
            rs.shuffle(numbers);
            rs.shuffle(signs);

            state.nums.fill(0);
            state.flags.fill(0);
            if state.mode == MODE_ADJACENT {
                // All adjacency flags are always present.
                add_adjacent_flags(&mut state, &sq);
            }

            game_assemble(&mut state, &scratch, &sq, diff);
            game_strip(&mut state, &scratch, &sq, diff);

            if diff > 0 {
                let mut copy = state.clone();
                let nsol = solver_state(&mut copy, diff - 1);
                if nsol > 0 {
                    // Too easy: try again, and after enough tries
                    // settle for what there is.
                    if ntries < MAXTRIES {
                        ntries += 1;
                        continue;
                    }
                    diff -= 1;
                }
            }
            break sq;
        };
        let _ = diff;

        let mut desc = String::new();
        for (&n, &f) in state.nums.iter().zip(&state.flags) {
            let _ = write!(desc, "{n}");
            for (flag, c) in [(F_ADJ_UP, 'U'), (F_ADJ_RIGHT, 'R'), (F_ADJ_DOWN, 'D'), (F_ADJ_LEFT, 'L')] {
                if f & flag != 0 {
                    desc.push(c);
                }
            }
            desc.push(',');
        }

        NewDesc { desc, aux: Some(latin_desc(&sq, o)) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        load_game(params, desc).err()
    }

    fn request_keys(params: &Params) -> (Vec<KeyLabel>, i32) {
        let order = params.order;
        let mut keys: Vec<KeyLabel> = (0..order)
            .map(|i| {
                let off = if i >= 10 {
                    b'a' as i32 - 10
                } else if order > 9 {
                    b'0' as i32
                } else {
                    b'1' as i32
                };
                KeyLabel { label: None, button: i + off, needs_arrows: false }
            })
            .collect();
        keys.push(KeyLabel { label: None, button: 8, needs_arrows: false });
        keys.push(KeyLabel { label: Some("Mark".into()), button: b'M' as i32, needs_arrows: false });
        keys.push(KeyLabel { label: Some("Mark/Hints".into()), button: b'H' as i32, needs_arrows: false });
        (keys, ffi::ANDROID_ARROWS_LEFT)
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        load_game(params, desc).expect("description was validated")
    }

    fn solve(orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }

        let mut solved = orig.clone();
        for (n, &f) in solved.nums.iter_mut().zip(&solved.flags) {
            if f & F_IMMUTABLE == 0 {
                *n = 0;
            }
        }
        if solver_state(&mut solved, DIFFCOUNT - 1) > 0 {
            Ok(latin_desc(&solved.nums, solved.order))
        } else {
            // (The C gives no reason, and the midend says this.)
            Err(c"Solve operation failed")
        }
    }

    fn text_format(state: &State) -> String {
        let o = state.order;
        let flag = |x: i32, y: i32, f: u32| state.flags[state.at(x, y)] & f != 0;
        let mut ret = String::with_capacity((o as usize * 2) * (o as usize * 2 - 1));

        for y in 0..o {
            for x in 0..o {
                let n = state.nums[state.at(x, y)];
                ret.push(if n > 0 { n2c(n, o) as char } else { '.' });

                if x < o - 1 {
                    ret.push(if state.mode == MODE_ADJACENT {
                        if flag(x, y, F_ADJ_RIGHT) {
                            '|'
                        } else {
                            ' '
                        }
                    } else if flag(x, y, F_ADJ_RIGHT) {
                        '>'
                    } else if flag(x + 1, y, F_ADJ_LEFT) {
                        '<'
                    } else {
                        ' '
                    });
                }
            }
            ret.push('\n');

            if y < o - 1 {
                for x in 0..o {
                    ret.push(if state.mode == MODE_ADJACENT {
                        if flag(x, y, F_ADJ_DOWN) {
                            '-'
                        } else {
                            ' '
                        }
                    } else if flag(x, y, F_ADJ_DOWN) {
                        'v'
                    } else if flag(x, y + 1, F_ADJ_UP) {
                        '^'
                    } else {
                        ' '
                    });
                    if x < o - 1 {
                        ret.push(' ');
                    }
                }
                ret.push('\n');
            }
        }
        ret
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Boolean {
            name: c"Keep cursor after changing numbers",
            kw: Some(c"pencil-keep-highlight"),
            value: ui.pencil_keep_highlight,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.pencil_keep_highlight = cfg.boolean(PREF_PENCIL_KEEP_HIGHLIGHT);
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: reads an environment variable.
        let cursor = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 };
        Ui { hx: 0, hy: 0, hpencil: false, hshow: cursor, hcursor: cursor, pencil_keep_highlight: true }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.hshow = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // A pencil highlight put there with the mouse goes when its
        // square has been filled in (by Undo, say): there is nothing to
        // pencil in any more.
        if ui.hshow && ui.hpencil && !ui.hcursor && new.nums[new.at(ui.hx, ui.hy)] != 0 {
            ui.hshow = false;
            ui.hpencil = false;
        }
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if ui.hshow && (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) {
            return if ui.hpencil { c"Ink" } else { c"Pencil" };
        }
        c""
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        ox: i32,
        oy: i32,
        button: i32,
    ) -> Move {
        let o = state.order;
        let shift_or_control = button & (ffi::MOD_SHFT | ffi::MOD_CTRL) != 0;
        let button = button & !ffi::MOD_MASK;
        let mouse_down = (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&button);
        let flags = |x: i32, y: i32| state.flags[state.at(x, y)];

        let on_grid = ds.filter(|ds| ds.tilesize > 0).and_then(|ds| {
            let (x, y) = (ds.square_at(ox), ds.square_at(oy));
            (x >= 0 && x < o && y >= 0 && y < o).then_some((ds, x, y))
        });

        if let Some((ds, x, y)) = on_grid.filter(|_| mouse_down) {
            let ts = ds.tilesize;
            let (below, right) = (oy - ds.coord(y) > ts, ox - ds.coord(x) > ts);

            if below && right {
                return Move::Unused;
            }

            // A click on a sign greys it out, or back.
            if below {
                return if flags(x, y) & F_ADJ_DOWN != 0 {
                    Move::Make(format!("F{x},{y},{F_SPENT_DOWN}"))
                } else if y + 1 < o && flags(x, y + 1) & F_ADJ_UP != 0 {
                    Move::Make(format!("F{x},{},{F_SPENT_UP}", y + 1))
                } else {
                    Move::Unused
                };
            }
            if right {
                return if flags(x, y) & F_ADJ_RIGHT != 0 {
                    Move::Make(format!("F{x},{y},{F_SPENT_RIGHT}"))
                } else if x + 1 < o && flags(x + 1, y) & F_ADJ_LEFT != 0 {
                    Move::Make(format!("F{},{y},{F_SPENT_LEFT}", x + 1))
                } else {
                    Move::Unused
                };
            }

            if button == ffi::LEFT_BUTTON {
                // Normal highlight; a second tap on the square turns
                // it to a pencil highlight and back.
                if flags(x, y) & F_IMMUTABLE != 0 {
                    ui.hshow = false;
                    ui.hpencil = false;
                } else if x == ui.hx && y == ui.hy && ui.hshow {
                    ui.hpencil = !ui.hpencil;
                } else {
                    ui.hx = x;
                    ui.hy = y;
                    ui.hshow = true;
                }
                ui.hcursor = false;
                return Move::UiUpdate;
            }
            if button == ffi::RIGHT_BUTTON {
                // Pencil highlight; available on empty squares only.
                if state.nums[state.at(x, y)] != 0 || (x == ui.hx && y == ui.hy && ui.hshow && ui.hpencil) {
                    ui.hshow = false;
                    ui.hpencil = false;
                } else {
                    ui.hx = x;
                    ui.hy = y;
                    ui.hpencil = true;
                    ui.hshow = true;
                }
                ui.hcursor = false;
                return Move::UiUpdate;
            }
        } else if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            ui.hshow = false;
            ui.hpencil = false;
            return Move::UiUpdate;
        }

        if button == b'H' as i32 {
            return Move::Make("H".into());
        }
        if button == b'M' as i32 {
            return Move::Make("M".into());
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            if shift_or_control {
                // Greys out the sign between the cursor's square and
                // the next one that way, or brings it back.
                let (mut nx, mut ny) = (ui.hx, ui.hy);
                move_cursor(button, &mut nx, &mut ny, o, o, false, None);
                ui.hshow = true;
                ui.hcursor = true;

                let Some(adj) = ADJTHAN.iter().find(|adj| nx == ui.hx + adj.dx && ny == ui.hy + adj.dy)
                else {
                    return Move::UiUpdate;
                };
                let ours = flags(ui.hx, ui.hy) & adj.f != 0;
                if !ours && flags(nx, ny) & adj.fo == 0 {
                    return Move::UiUpdate;
                }

                // A bar belongs to the square above or to the left of
                // it; a greater-than sign to the greater square.
                let own = if state.mode == MODE_ADJACENT { adj.dx >= 0 && adj.dy >= 0 } else { ours };
                return Move::Make(if own {
                    format!("F{},{},{}", ui.hx, ui.hy, adj_to_spent(adj.f))
                } else {
                    format!("F{nx},{ny},{}", adj_to_spent(adj.fo))
                });
            }
            ui.hcursor = true;
            return move_cursor(button, &mut ui.hx, &mut ui.hy, o, o, false, Some(&mut ui.hshow));
        }

        if ui.hshow && (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) {
            ui.hpencil = !ui.hpencil;
            ui.hcursor = true;
            return Move::UiUpdate;
        }

        let n = c2n(button, o);
        if ui.hshow && n >= 0 && n <= o {
            let here = state.at(ui.hx, ui.hy);

            // Can't change a number that was given, or make pencil
            // marks in a filled square.
            if state.flags[here] & F_IMMUTABLE != 0 {
                return Move::Unused;
            }
            if ui.hpencil && state.nums[here] > 0 {
                return Move::Unused;
            }

            // Nothing to do: the square is that already, with no
            // pencil marks to clear.
            if (!ui.hpencil || n == 0) && state.nums[here] as i32 == n {
                let anypencil = (0..o).any(|i| state.hints[state.hint_at(ui.hx, ui.hy, i)] != 0);
                if !anypencil {
                    // (But a highlight put there with the mouse goes
                    // as it would have.)
                    if !ui.hcursor && !ui.pencil_keep_highlight {
                        ui.hshow = false;
                        return Move::UiUpdate;
                    }
                    return Move::Unused;
                }
            }

            let c = if ui.hpencil && n > 0 { 'P' } else { 'R' };
            let mv = format!("{c}{},{},{n}", ui.hx, ui.hy);

            if !ui.hcursor && !ui.pencil_keep_highlight {
                ui.hshow = false;
            }
            return Move::Make(mv);
        }

        if button == b'h' as i32 {
            return Move::Make("H".into());
        }
        if button == b'm' as i32 {
            return Move::Make("M".into());
        }

        Move::Unused
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let o = from.order;

        // Three numbers with commas between; whatever comes after
        // them is not looked at.
        let three = |p: &[u8]| -> Option<(i32, i32, i32)> {
            let (x, p) = scan_int(p)?;
            let (y, p) = scan_int(p.strip_prefix(b",")?)?;
            let (n, _) = scan_int(p.strip_prefix(b",")?)?;
            (x >= 0 && x < o && y >= 0 && y < o).then_some((x, y, n))
        };

        let c = *mv.first()?;
        match c {
            b'P' | b'R' => {
                // A pencil mark to turn over, or a number to put (0
                // for none).
                let (x, y, n) = three(&mv[1..]).filter(|&(_, _, n)| n >= 0 && n <= o)?;
                let mut ret = from.clone();
                if c == b'P' && n > 0 {
                    let at = ret.hint_at(x, y, n - 1);
                    ret.hints[at] = (ret.hints[at] == 0) as u8;
                } else {
                    let here = ret.at(x, y);
                    ret.nums[here] = n as u8;
                    for i in 0..o {
                        let at = ret.hint_at(x, y, i);
                        ret.hints[at] = 0;
                    }
                    if check_complete(None, &mut ret) > 0 {
                        ret.completed = true;
                    }
                }
                Some(ret)
            }
            b'S' => {
                // The whole grid, a character for each square.
                let chars = &mv[1..];
                if chars.len() != (o * o) as usize {
                    return None;
                }
                let mut ret = from.clone();
                ret.cheated = true;
                for (num, &ch) in ret.nums.iter_mut().zip(chars) {
                    let n = c2n(ch as i32, o);
                    if n <= 0 || n > o {
                        return None;
                    }
                    *num = n as u8;
                }
                if check_complete(None, &mut ret) > 0 {
                    ret.completed = true;
                }
                Some(ret)
            }
            b'M' => {
                // Every pencil mark everywhere.
                let mut ret = from.clone();
                ret.hints.fill(1);
                Some(ret)
            }
            b'H' => {
                // What the easy methods find from here: numbers they
                // can place, and pencil marks for the rest.
                let mut ret = from.clone();
                solver_state(&mut ret, DIFF_EASY);
                check_complete(None, &mut ret);
                Some(ret)
            }
            b'F' => {
                // Greys out signs, or brings them back.
                let (x, y, n) = three(&mv[1..])?;
                if n < 0 || n as u32 & !F_SPENT_MASK != 0 {
                    return None;
                }
                let mut ret = from.clone();
                let here = ret.at(x, y);
                ret.flags[here] ^= n as u32;
                Some(ret)
            }
            _ => None,
        }
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let size = tilesize * params.order + (tilesize / 2) * (params.order - 1) + (tilesize / 2) * 2;
        (size, size)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight_raw(&mut ret, COL_BACKGROUND, COL_HIGHLIGHT, COL_LOWLIGHT);
        let bg = [ret[0], ret[1], ret[2]];
        let mut set = |colour: i32, rgb: [f32; 3]| ret[colour as usize * 3..][..3].copy_from_slice(&rgb);

        set(COL_TEXT, [0.0, 0.0, 0.0]);
        set(COL_GRID, [0.5, 0.5, 0.5]);
        set(COL_GUESS, [0.0, 0.6 * bg[1], 0.0]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_PENCIL, [0.5 * bg[0], 0.5 * bg[1], bg[2]]);

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let o = state.order as usize;
        DrawState {
            tilesize: 0,
            order: state.order,
            started: false,
            mode: state.mode,
            nums: vec![0; o * o],
            hints: vec![0; o * o * o],
            flags: vec![0; o * o],
            hx: 0,
            hy: 0,
            hshow: false,
            hpencil: false,
            hflash: false,
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        _old: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        _anim_time: f32,
        flash_time: f32,
    ) {
        let o = ds.order;
        let hflash =
            flash_time > 0.0 && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0);

        if !ds.started {
            let size = ds.tilesize * o + ds.gap() * (o - 1) + ds.border() * 2;
            dr.rect(0, 0, size, size, COL_BACKGROUND);
            dr.update(0, 0, size, size);
        }

        let hchanged = ds.hx != ui.hx || ds.hy != ui.hy || ds.hshow != ui.hshow || ds.hpencil != ui.hpencil;

        for x in 0..o {
            for y in 0..o {
                let here = state.at(x, y);
                let mut stale = !ds.started || hflash != ds.hflash;
                if hchanged && ((x == ui.hx && y == ui.hy) || (x == ds.hx && y == ds.hy)) {
                    stale = true;
                }

                if state.nums[here] != ds.nums[here] {
                    ds.nums[here] = state.nums[here];
                    stale = true;
                }
                if state.flags[here] != ds.flags[here] {
                    ds.flags[here] = state.flags[here];
                    stale = true;
                }
                if ds.nums[here] == 0 {
                    // We must redraw if the hints have changed.
                    let at = state.hint_at(x, y, 0);
                    let (new, drawn) =
                        (&state.hints[at..at + o as usize], &mut ds.hints[at..at + o as usize]);
                    if new != drawn {
                        drawn.copy_from_slice(new);
                        stale = true;
                    }
                }

                if stale {
                    draw_furniture(dr, ds, state, ui, x, y, hflash);
                    if ds.nums[here] > 0 {
                        draw_num(dr, ds, x, y);
                    } else {
                        draw_hints(dr, ds, x, y);
                    }
                }
            }
        }

        ds.hx = ui.hx;
        ds.hy = ui.hy;
        ds.hshow = ui.hshow;
        ds.hpencil = ui.hpencil;
        ds.started = true;
        ds.hflash = hflash;
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !old.cheated && !new.cheated {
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
        ui.hshow.then(|| (ds.coord(ui.hx), ds.coord(ui.hy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

/// An arrowhead from `(ox, oy)`: out along `(dx1, dy1)` to the point,
/// and back along `(dx2, dy2)`.
#[allow(clippy::too_many_arguments)]
fn draw_gt(dr: &mut Drawing, ox: i32, oy: i32, dx1: i32, dy1: i32, dx2: i32, dy2: i32, col: i32) {
    let (xdx, xdy) = if dx1 + dx2 != 0 { (0, 1) } else { (1, 0) };
    let coords = [
        ox + xdx,
        oy + xdy,
        ox + xdx + dx1,
        oy + xdy + dy1,
        ox + xdx + dx1 + dx2,
        oy + xdy + dy1 + dy2,
        ox - xdx + dx1 + dx2,
        oy - xdy + dy1 + dy2,
        ox - xdx + dx1,
        oy - xdy + dy1,
        ox - xdx,
        oy - xdy,
    ];
    dr.polygon(&coords, col, col);
}

/// The colour of the sign on one side of a square.
fn sign_colour(f: u32, error: u32, spent: u32, fg: i32) -> i32 {
    if f & error != 0 {
        COL_ERROR
    } else if f & spent != 0 {
        COL_SPENT
    } else {
        fg
    }
}

/// The greater-than signs that belong to a square.
fn draw_gts(dr: &mut Drawing, ds: &DrawState, ox: i32, oy: i32, f: u32, bg: i32, fg: i32) {
    let ts = ds.tilesize;
    let g = ds.gap();
    let (g2, g4) = ((g + 1) / 2, (g + 1) / 4);

    if f & F_ADJ_UP != 0 {
        dr.rect(ox, oy - g, ts, g, bg);
        draw_gt(dr, ox + g2, oy - g4, g2, -g2, g2, g2, sign_colour(f, F_ERROR_UP, F_SPENT_UP, fg));
        dr.update(ox, oy - g, ts, g);
    }
    if f & F_ADJ_RIGHT != 0 {
        dr.rect(ox + ts, oy, g, ts, bg);
        draw_gt(dr, ox + ts + g4, oy + g2, g2, g2, -g2, g2, sign_colour(f, F_ERROR_RIGHT, F_SPENT_RIGHT, fg));
        dr.update(ox + ts, oy, g, ts);
    }
    if f & F_ADJ_DOWN != 0 {
        dr.rect(ox, oy + ts, ts, g, bg);
        draw_gt(dr, ox + g2, oy + ts + g4, g2, g2, g2, -g2, sign_colour(f, F_ERROR_DOWN, F_SPENT_DOWN, fg));
        dr.update(ox, oy + ts, ts, g);
    }
    if f & F_ADJ_LEFT != 0 {
        dr.rect(ox - g, oy, g, ts, bg);
        draw_gt(dr, ox - g4, oy + g2, -g2, g2, g2, g2, sign_colour(f, F_ERROR_LEFT, F_SPENT_LEFT, fg));
        dr.update(ox - g, oy, g, ts);
    }
}

/// The bars to the right of and below a square, or the outline of one
/// where there should have been a bar.
fn draw_adjs(dr: &mut Drawing, ds: &DrawState, ox: i32, oy: i32, f: u32, bg: i32, fg: i32) {
    let ts = ds.tilesize;
    let g = ds.gap();
    let (g38, g4) = (3 * (g + 1) / 8, (g + 1) / 4);

    if f & (F_ADJ_RIGHT | F_ERROR_RIGHT) != 0 {
        if f & F_ADJ_RIGHT != 0 {
            dr.rect(ox + ts + g38, oy, g4, ts, sign_colour(f, F_ERROR_RIGHT, F_SPENT_RIGHT, fg));
        } else {
            dr.rect_outline(ox + ts + g38, oy, g4, ts, COL_ERROR);
        }
    } else {
        dr.rect(ox + ts + g38, oy, g4, ts, bg);
    }
    dr.update(ox + ts, oy, g, ts);

    if f & (F_ADJ_DOWN | F_ERROR_DOWN) != 0 {
        if f & F_ADJ_DOWN != 0 {
            dr.rect(ox, oy + ts + g38, ts, g4, sign_colour(f, F_ERROR_DOWN, F_SPENT_DOWN, fg));
        } else {
            dr.rect_outline(ox, oy + ts + g38, ts, g4, COL_ERROR);
        }
    } else {
        dr.rect(ox, oy + ts + g38, ts, g4, bg);
    }
    dr.update(ox, oy + ts, ts, g);
}

/// A square's background, highlight, outline and signs.
fn draw_furniture(dr: &mut Drawing, ds: &DrawState, state: &State, ui: &Ui, x: i32, y: i32, hflash: bool) {
    let ts = ds.tilesize;
    let (ox, oy) = (ds.coord(x), ds.coord(y));
    let f = state.flags[state.at(x, y)];
    let bg = if hflash { COL_HIGHLIGHT } else { COL_BACKGROUND };
    let hon = ui.hshow && x == ui.hx && y == ui.hy;

    // Clear square.
    dr.rect(ox, oy, ts, ts, if hon && !ui.hpencil { COL_HIGHLIGHT } else { bg });

    // Draw the highlight (pencil or full), if we're the highlight.
    if hon && ui.hpencil {
        dr.polygon(&[ox, oy, ox + ts / 2, oy, ox, oy + ts / 2], COL_HIGHLIGHT, COL_HIGHLIGHT);
    }

    // Draw the square outline (which is the cursor, if we're the cursor).
    dr.rect_outline(ox, oy, ts, ts, COL_GRID);
    dr.update(ox, oy, ts, ts);

    // Draw the adjacent clue signs.
    if ds.mode == MODE_ADJACENT {
        draw_adjs(dr, ds, ox, oy, f, COL_BACKGROUND, COL_GRID);
    } else {
        draw_gts(dr, ds, ox, oy, f, COL_BACKGROUND, COL_TEXT);
    }
}

fn draw_num(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32) {
    let ts = ds.tilesize;
    let (ox, oy) = (ds.coord(x), ds.coord(y));
    let here = (y * ds.order + x) as usize;
    let f = ds.flags[here];

    let mut buf = [0u8; 4];
    let text = (n2c(ds.nums[here], ds.order) as char).encode_utf8(&mut buf);
    dr.text(
        ox + ts / 2,
        oy + ts / 2,
        ffi::FONT_VARIABLE,
        3 * ts / 4,
        ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
        if f & F_IMMUTABLE != 0 {
            COL_TEXT
        } else if f & F_ERROR != 0 {
            COL_ERROR
        } else {
            COL_GUESS
        },
        text,
    );
    dr.held(ox + ts / 2, oy + ts / 2, ts * 9 / 20, COL_GUESS, text);
}

/// The pencil marks of a square, laid out in rows.
fn draw_hints(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32) {
    let ts = ds.tilesize;
    let o = ds.order;
    let (ox, oy) = (ds.coord(x), ds.coord(y));
    let base = ((x * o + y) * o) as usize;
    let marked = |i: i32| ds.hints[base + i as usize] != 0;

    let nhints = (0..o).filter(|&i| marked(i)).count() as i32;
    let mut hw = 1;
    while hw * hw < nhints {
        hw += 1;
    }
    let hw = hw.max(3);
    let hh = ((nhints + hw - 1) / hw).max(2);
    let hmax = hw.max(hh);
    let fontsz = ts / (hmax * (11 - hmax) / 8);

    for (j, i) in (0..o).filter(|&i| marked(i)).enumerate() {
        let (hx, hy) = (j as i32 % hw, j as i32 / hw);
        let mut buf = [0u8; 4];
        let text = (n2c(i as u8 + 1, o) as char).encode_utf8(&mut buf);
        dr.text(
            ox + (4 * hx + 3) * ts / (4 * hw + 2),
            oy + (4 * hy + 3) * ts / (4 * hh + 2),
            ffi::FONT_VARIABLE,
            fontsz,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            COL_PENCIL,
            text,
        );
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::phrase;
    let o = state.order;
    board.grid(o, o);
    let name = |n: i32| String::from(n2c(n as u8, o) as char);
    const SIDES: [&str; 4] = ["above", "right", "below", "left"];
    for y in 0..o {
        for x in 0..o {
            let here = state.at(x, y);
            let (n, f) = (state.nums[here] as i32, state.flags[here]);
            let given = f & F_IMMUTABLE != 0;
            let contents = match (n, given) {
                (0, _) => String::from("empty"),
                (_, true) => format!("given {}", name(n)),
                (_, false) => name(n),
            };
            let noted: Vec<String> =
                (1..=o).filter(|&k| state.hints[state.hint_at(x, y, k - 1)] != 0).map(name).collect();
            let noted = if n == 0 { noted } else { Vec::new() };
            let notes = if noted.is_empty() { String::new() } else { format!("notes {}", noted.join(", ")) };

            // The signs round the square, as they bear on it.
            let mut greater = Vec::new();
            let mut less = Vec::new();
            let mut wrong = f & F_ERROR != 0;
            for (adj, side) in ADJTHAN.iter().zip(SIDES) {
                let (nx, ny) = (x + adj.dx, y + adj.dy);
                if f & adj.f != 0 {
                    greater.push(side);
                    wrong |= f & adj.fe != 0;
                }
                if nx >= 0 && nx < o && ny >= 0 && ny < o {
                    let theirs = state.flags[state.at(nx, ny)];
                    if state.mode == MODE_UNEQUAL && theirs & adj.fo != 0 {
                        less.push(side);
                        wrong |= theirs & ADJTHAN.iter().find(|a| a.f == adj.fo).map_or(0, |a| a.fe) != 0;
                    }
                }
            }
            let mut clue = String::new();
            if state.mode == MODE_ADJACENT {
                if !greater.is_empty() {
                    clue = format!("next to the number {}", greater.join(" and "));
                }
            } else {
                if !greater.is_empty() {
                    clue = format!("greater than {}", greater.join(" and "));
                }
                if !less.is_empty() {
                    clue = phrase(&[&clue, &format!("less than {}", less.join(" and "))]);
                }
            }
            let selected = match (ui.hshow && ui.hx == x && ui.hy == y, ui.hpencil) {
                (false, _) => "",
                (true, false) => "selected",
                (true, true) => "selected for notes",
            };
            let text = phrase(&[&contents, &notes, &clue, selected, if wrong { "conflict" } else { "" }]);
            let item = board.square(y, x, (ds.coord(x), ds.coord(y)), ds.tilesize, text);
            if !given {
                crate::describe::number_moves(item, o, n != 0, !noted.is_empty(), |k| n2c(k as u8, o) as i32);
            }
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Unequal", State, DrawState, Ui, describe);

crate::export_game!(unequal, Unequal);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_unequal: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_unequal) }
    }

    const KEYS: &str = "0123456789\u{8}MmHhab ";

    fn params(text: &str) -> Params {
        let mut p = Unequal::default_params();
        Unequal::decode_params(&mut p, text.as_bytes());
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

    /// A description and its solution as the C makes them.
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
        assert_eq!(Unequal::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Unequal::new_desc(&p, &mut rs, false);
        assert_eq!(Unequal::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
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
        (make(c()), make(&unequal))
    }

    fn game_of(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Unequal::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Unequal::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Unequal::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("{mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            Move::Unused => panic!("unused"),
            Move::NoEffect => panic!("no effect"),
            Move::UiUpdate => panic!("only the display changed"),
        }
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        let o = state.order as usize;
        DrawState {
            tilesize,
            order: state.order,
            started: false,
            mode: state.mode,
            nums: vec![0; o * o],
            hints: vec![0; o * o * o],
            flags: vec![0; o * o],
            hx: 0,
            hy: 0,
            hshow: false,
            hpencil: false,
            hflash: false,
        }
    }

    fn ui() -> Ui {
        Ui { hx: 0, hy: 0, hshow: false, hpencil: false, hcursor: false, pencil_keep_highlight: true }
    }

    /// The pencil marks of a square, as the numbers marked.
    fn marks(state: &State, x: i32, y: i32) -> Vec<i32> {
        (0..state.order).filter(|&n| state.hints[state.hint_at(x, y, n)] != 0).map(|n| n + 1).collect()
    }

    /// A 3x3 puzzle with signs only:
    ///
    /// ```text
    ///   3 > 2 > 1
    ///   .   .   .
    ///   .   . < .
    /// ```
    ///
    /// The top row is forced; then the bottom right cannot be 1 (it is
    /// greater than something) nor 2 (its column would need 3 at the
    /// middle, and the middle row then has no place for... ) and so on:
    /// the solver's easy methods finish it.
    const SIGNS: &str = "0R,0R,0,0,0,0,0,0,0L,";

    /// The 3x3 square 123/231/312 in Adjacent mode: a bar between each
    /// pair of neighbours one apart, and one number given.
    const BARS: &str = "1RD,0RDL,0L,0URD,0UL,0D,0U,0R,0UL,";

    // ---- Against the C ----

    #[test]
    fn matches_c_on_presets() {
        let presets = [
            None,
            Some("5de"),
            Some("5dk"),
            Some("5adk"),
            Some("5dx"),
            Some("6de"),
            Some("6dk"),
            Some("6adk"),
            Some("6dx"),
            Some("7dk"),
            Some("7adk"),
            Some("7dx"),
        ];
        for p in presets {
            for seed in 0..3 {
                compare(c(), &unequal, p, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in [
            "3dt", "3de", "3dk", "3dx", "3dr", "3adt", "3ade", "4dt", "4dk", "4dx", "4dr", "4ade", "5dt",
            "5dr", "5adt", "5ade", "5adx", "5adr", "6adx", "6dr", "7adr", "8de", "8adk", "9dk", "10de",
            "10adk", "11dk", "12de",
        ] {
            for seed in 0..2 {
                // (Letters are numbers from order 10 up.)
                compare(
                    c(),
                    &unequal,
                    Some(p),
                    &format!("other{seed}"),
                    seed,
                    200,
                    "0123456789\u{8}MmHhabcAB ",
                );
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("3dt", 10),
            ("3de", 10),
            ("3dk", 10),
            ("3dx", 5),
            ("3dr", 10),
            ("3adt", 5),
            ("3ade", 10),
            ("4dt", 5),
            ("4de", 20),
            ("4dk", 10),
            ("4dx", 10),
            ("4dr", 10),
            ("4ade", 10),
            ("5de", 10),
            ("5dk", 10),
            ("5dx", 10),
            ("5dr", 10),
            ("5adk", 10),
            ("5adx", 10),
            ("5adr", 10),
            ("6dk", 6),
            ("6dx", 6),
            ("6dr", 6),
            ("6adk", 6),
            ("6adx", 6),
            ("7dk", 4),
            ("7dx", 4),
            ("7adx", 4),
            ("7dr", 3),
            ("8de", 3),
            ("8dk", 2),
            ("8adk", 2),
            ("9dx", 1),
            ("10dk", 1),
            ("10ade", 2),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "4de", "5", "3", "2", "32", "33", "0", "-4", "5dt", "5dk", "5dx", "5dr", "5dq", "5d", "3dr",
            "32dr", "x", "6x6", "5a", "5ade", "4adk", "4ade", "4adt", "4adx", "5adk", "3adr", "5adq", "5da",
            "5ad", "a", "5aa",
        ] {
            for full in [false, true] {
                let ours =
                    Unequal::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let descs: [&[u8]; 46] = [
            SIGNS.as_bytes(),
            BARS.as_bytes(),
            b"0,0,0,0,0,0,0,0,0,",
            b"0,0,0,0,0,0,0,0,0",
            b"0,0,0,0,0,0,0,0,",
            b"0,0,0,0,0,0,0,0",
            b"0,0,0,0,0,0,0,0,0,0,",
            b"0,0,0,0,0,0,0,0,0,,",
            b"0,0,0,0,0,0,0,0,0,a",
            b"",
            b"i",
            b"h0",
            b"h0,",
            b"h",
            b"a1,a2,a3,a1,0,",
            b"a1a2a3a1,0",
            b"a1,a2,a3,a1,",
            b"d1,c2",
            b"z",
            b"1,2,3,2,3,1,3,1,2,",
            b"1,1,1,1,1,1,1,1,1,",
            b"4,0,0,0,0,0,0,0,0,",
            b"3,0,0,0,0,0,0,0,03,",
            b"-1,0,0,0,0,0,0,0,0,",
            b"00000000001,0,0,0,0,0,0,0,0,",
            b"99999999999,0,0,0,0,0,0,0,0,",
            b"4294967297,0,0,0,0,0,0,0,0,",
            b"0 ,0,0,0,0,0,0,0,0,",
            b"0;0;0;0;0;0;0;0;0;",
            b"0R,0L,0,0,0,0,0,0,0,",
            b"0R,0,0,0,0,0,0,0,0,",
            b"0L,0,0,0,0,0,0,0,0,",
            b"0U,0,0,0,0,0,0,0,0,",
            b"0,0,0R,0,0,0,0,0,0,",
            b"0,0,0,0,0,0,0,0,0D,",
            b"0D,0,0,0U,0,0,0,0,0,",
            b"0D,0,0,0,0,0,0,0,0,",
            b"0RRRR,0,0,0,0,0,0,0,0,",
            b"0URDL,0,0,0,0,0,0,0,0,",
            b"0RD,0D,0,0R,0L,0,0,0,0,",
            b"0X,0,0,0,0,0,0,0,0,",
            b"0r,0,0,0,0,0,0,0,0,",
            b"R,0,0,0,0,0,0,0,0,",
            b"0R0,0,0,0,0,0,0,0,",
            b"0,0,0,0,0,0,0,0,0,U",
            b"1RD,0RDL,0L,0URD,0UL,0D,0U,0R,0U,",
        ];
        for p in ["3de", "3ade", "4de"] {
            for desc in descs {
                let ours = Unequal::validate_desc(&params(p), desc).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_desc(p, desc), "{p} {:?}", String::from_utf8_lossy(desc));
            }
        }
    }

    #[test]
    fn every_kind_of_description_error_is_reported() {
        let p = params("3de");
        let err = |desc: &str| Unequal::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(err(SIGNS), None);
        assert_eq!(err("0,0,0,0,0,0,0,0,0,0,"), Some("Too much data to fit in grid"));
        assert_eq!(err("0,0,0,0,0,0,0,0,"), Some("Not enough data to fill grid"));
        assert_eq!(err("0,0,0,,0,0,0,0,0,"), Some("Expecting number in game description"));
        assert_eq!(err("4,0,0,0,0,0,0,0,0,"), Some("Number out of range in game description"));
        assert_eq!(err("0 0,0,0,0,0,0,0,0,"), Some("Missing separator"));
        assert_eq!(err("0L,0,0,0,0,0,0,0,0,"), Some("Flags go off grid"));
        assert_eq!(err("0R,0L,0,0,0,0,0,0,0,"), Some("Flags contradicting each other"));
        // In Adjacent mode it is a bar seen from one side only that is wrong.
        let p = params("3ade");
        let err = |desc: &str| Unequal::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(err(BARS), None);
        assert_eq!(err("0R,0L,0,0,0,0,0,0,0,"), None);
        assert_eq!(err("0R,0,0,0,0,0,0,0,0,"), Some("Flags contradicting each other"));
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        for (p, desc) in [
            ("3de", SIGNS),
            ("3ade", BARS),
            // Nothing given: any Latin square will do.
            ("3de", "0,0,0,0,0,0,0,0,0,"),
            ("4dk", "0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,"),
            // The same number twice in a row: no solution.
            ("3de", "1,1,0,0,0,0,0,0,0,"),
            ("3de", "1,0,0,0,0,0,0,0,1,"),
            // Signs going round in a ring: no solution.
            ("3de", "0R,0D,0,0U,0L,0,0,0,0,"),
            // More signs than a line has numbers for.
            ("3de", "0R,0R,0D,0,0,0D,0,0,0,"),
            // Squares skipped with letters.
            ("3de", "a1,a2,a3,a1,0,"),
            ("3de", "h2"),
            // Adjacent with no bars at all, which no 3x3 square can do.
            ("3ade", "0,0,0,0,0,0,0,0,0,"),
            // Adjacent with every bar: none again.
            ("3ade", "0RD,0RDL,0DL,0URD,0URDL,0UDL,0UR,0URL,0UL,"),
            // A whole grid given, right and wrong.
            ("3de", "1,2,3,2,3,1,3,1,2,"),
            ("3de", "1,2,3,2,3,1,3,1,1,"),
            ("5dk", "0D,0,0,0L,0,0,0,0R,0,0D,0,0U,0,0,0,0,0R,0,0,0U,3,0,0L,0,0,"),
            ("5adk", "0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,"),
        ] {
            for script in 0..4 {
                let (mut a, mut b) = sessions_with_desc(p, desc);
                let what = format!("{p}:{desc} script {script}");
                assert_same(&what, &a.transcript(), &b.transcript());
                a.run(script, 150, KEYS);
                b.run(script, 150, KEYS);
                assert_same(&what, &a.transcript(), &b.transcript());
                a.solve();
                b.solve();
                a.run(script + 10, 40, KEYS);
                b.run(script + 10, 40, KEYS);
                assert_same(&what, &a.transcript(), &b.transcript());
                assert_eq!(a.status(), b.status(), "{what}");
            }
        }
    }

    /// The hint move is the solver let loose on whatever is on the
    /// board, mistakes and all, so here it is given some.
    #[test]
    fn hints_match_c_on_boards_with_mistakes() {
        let (r, d, l, u) = (ffi::CURSOR_RIGHT, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_UP);
        let k = |c: char| c as i32;
        let scripts: [&[i32]; 8] = [
            // Straight away.
            &[k('H')],
            // Two of the same in a row, then in a column.
            &[r, k('1'), r, k('1'), k('H'), k('M'), k('H')],
            &[r, k('2'), d, k('2'), k('H'), d, k('2'), k('H')],
            // A number against a sign.
            &[r, k('1'), k('H'), r, k('3'), k('H'), k('H')],
            // Hint, rub something out, hint again.
            &[k('H'), r, k('\u{8}'), k('H'), d, d, k('3'), k('H')],
            // A full wrong grid.
            &[
                r,
                k('1'),
                r,
                k('1'),
                r,
                k('1'),
                d,
                k('1'),
                l,
                k('1'),
                l,
                k('1'),
                d,
                k('1'),
                r,
                k('1'),
                r,
                k('1'),
                k('H'),
                u,
                k('2'),
                k('H'),
            ],
            // Pencil marks first.
            &[k('M'), k('H'), r, ffi::CURSOR_SELECT, k('2'), k('H')],
            &[r, r, r, d, d, k('1'), k('H'), k('h'), k('m')],
        ];
        for (p, desc) in [
            ("3de", SIGNS),
            ("3ade", BARS),
            ("3de", "0,0,0,0,0,0,0,0,0,"),
            ("3de", "1,1,0,0,0,0,0,0,0,"),
            ("3de", "0R,0D,0,0U,0L,0,0,0,0,"),
            ("4de", "0D,0,0,0L,0,0,0R,0,0,0D,0,0U,0,0,0,2,"),
            ("5ade", "0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,"),
        ] {
            for (i, script) in scripts.iter().enumerate() {
                let (mut a, mut b) = sessions_with_desc(p, desc);
                for &key in *script {
                    a.key(0, 0, key);
                    b.key(0, 0, key);
                }
                assert_same(&format!("{p}:{desc} script {i}"), &a.transcript(), &b.transcript());
            }
        }
    }

    // ---- Numbers and characters ----

    #[test]
    fn numbers_are_digits_then_letters() {
        // Up to order 9, the digits are themselves.
        assert_eq!((1..=9).map(|n| n2c(n, 9) as char).collect::<String>(), "123456789");
        assert_eq!(n2c(0, 9), b' ');
        assert_eq!(n2c(10, 9), b'?');
        // From order 10, they start at 0 so that ten of them have a key.
        assert_eq!((1..=12).map(|n| n2c(n, 12) as char).collect::<String>(), "0123456789AB");
        assert_eq!(n2c(32, 32), b'V');
        assert_eq!(n2c(0, 12), b' ');

        for order in [3, 9, 10, 17, 32] {
            for n in 1..=order {
                assert_eq!(c2n(n2c(n as u8, order) as i32, order), n, "{n} of {order}");
            }
        }
        // Either case of letter, and space or backspace to clear.
        assert_eq!(c2n('b' as i32, 12), 12);
        assert_eq!(c2n('B' as i32, 12), 12);
        assert_eq!(c2n(' ' as i32, 12), 0);
        assert_eq!(c2n(8, 5), 0);
        // No letters below order 10, and nothing else anywhere.
        assert_eq!(c2n('a' as i32, 9), -1);
        assert_eq!(c2n('-' as i32, 12), -1);
        assert_eq!(c2n(ffi::CURSOR_SELECT2, 12), -1);
        assert_eq!(c2n(-1, 12), -1);
    }

    #[test]
    fn keys_are_the_numbers_of_the_order() {
        let buttons = |p: &str| -> String {
            let (keys, arrows) = Unequal::request_keys(&params(p));
            assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT);
            keys.iter().map(|k| char::from_u32(k.button as u32).unwrap()).collect()
        };
        assert_eq!(buttons("5"), "12345\u{8}MH");
        assert_eq!(buttons("9"), "123456789\u{8}MH");
        assert_eq!(buttons("10"), "0123456789\u{8}MH");
        assert_eq!(buttons("13"), "0123456789abc\u{8}MH");

        // Each of them is the number it says.
        let (keys, _) = Unequal::request_keys(&params("13"));
        for (i, key) in keys[..13].iter().enumerate() {
            assert_eq!(c2n(key.button, 13), i as i32 + 1);
        }
        assert_eq!(keys[14].label.as_deref(), Some("Mark"));
        assert_eq!(keys[15].label.as_deref(), Some("Mark/Hints"));
    }

    #[test]
    fn parameters_read_back_as_written() {
        for text in ["4de", "5adk", "7dx", "32dr", "3dt", "10ade"] {
            assert_eq!(Unequal::encode_params(&params(text), true), text);
        }
        assert_eq!(Unequal::encode_params(&params("5adk"), false), "5a");
        assert_eq!(Unequal::encode_params(&params("6dx"), false), "6");
        // A difficulty that there is not is kept as one.
        assert_eq!(params("5dq").diff, DIFFCOUNT + 1);
        assert_eq!(params("5d").diff, DIFFCOUNT + 1);
        // No difficulty leaves the one there was.
        assert_eq!(params("7").diff, DIFF_EASY);
        assert_eq!(params("7a").mode, MODE_ADJACENT);

        let names: Vec<String> = (0..).map_while(Unequal::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(names.len(), 12);
        assert_eq!(names[0], "Unequal: 4x4 Easy");
        assert_eq!(names[3], "Adjacent: 5x5 Tricky");
        assert_eq!(names[11], "Unequal: 7x7 Extreme");
        assert!(Unequal::fetch_preset(12).is_none());
        assert!(Unequal::fetch_preset(-1).is_none());
    }

    // ---- Solver ----

    #[test]
    fn signs_rule_numbers_out() {
        // The easy method alone: a square greater than another cannot
        // be 1, and the other cannot be 3.
        let mut state = game_of("3de", "0R,0,0,0,0,0,0,0,0,");
        assert_eq!(solver_state(&mut state, DIFF_EASY), 0);
        assert_eq!(marks(&state, 0, 0), [2, 3]);
        assert_eq!(marks(&state, 1, 0), [1, 2]);
        assert_eq!(marks(&state, 2, 0), [1, 2, 3]);

        // A chain of three is forced, and the Latin square does the rest
        // of the top row's columns no good: nothing else is known.
        let mut state = game_of("3de", "0R,0R,0,0,0,0,0,0,0,");
        assert_eq!(solver_state(&mut state, DIFF_EASY), 0);
        assert_eq!(state.nums[..3], [3, 2, 1]);
        assert_eq!(marks(&state, 0, 1), [1, 2]);
        assert_eq!(marks(&state, 2, 2), [2, 3]);

        // Without the method that reads signs, they say nothing.
        let mut state = game_of("3de", "0R,0R,0,0,0,0,0,0,0,");
        assert_eq!(solver_state(&mut state, DIFF_LATIN), 0);
        assert_eq!(state.nums, [0; 9]);
        assert_eq!(marks(&state, 0, 0), [1, 2, 3]);
    }

    #[test]
    fn bars_rule_numbers_out() {
        // Next to the given 1 there is a bar each way: both are 2?
        // No: one of them. Each can only be 2, which a Latin square
        // cannot have, were they in a line; they are not.
        let mut state = game_of("3ade", BARS);
        assert_eq!(solver_state(&mut state, DIFF_EASY), 1);
        assert_eq!(state.nums, [1, 2, 3, 2, 3, 1, 3, 1, 2]);

        // With nothing given, the easy method has nothing to go on, but
        // the set method does: a square with no bar to its neighbour
        // cannot be 2 if the neighbour could only be 1 or 3, and so on.
        let blank = "0RD,0RDL,0L,0URD,0UL,0D,0U,0R,0UL,";
        let mut state = game_of("3ade", blank);
        assert_eq!(solver_state(&mut state, DIFF_EASY), 0);
        assert_eq!(state.nums, [0; 9]);
        assert_eq!(marks(&state, 1, 1), [1, 2, 3]);

        let mut state = game_of("3ade", blank);
        solver_state(&mut state, DIFF_SET);
        // The corner square at the bottom right has bars up and left
        // and so cannot be... (whatever is found, it is never more
        // than the easy method leaves).
        let mut easy = game_of("3ade", blank);
        solver_state(&mut easy, DIFF_EASY);
        assert!(state.hints.iter().zip(&easy.hints).all(|(set, easy)| set <= easy));
        assert!(state.hints != easy.hints);
    }

    #[test]
    fn solver_tells_solved_from_stuck_from_impossible_from_ambiguous() {
        let solve = |p: &str, desc: &str, diff: i32| solver_state(&mut game_of(p, desc), diff);

        assert_eq!(solve("3de", SIGNS, DIFF_EASY), 1);
        assert_eq!(solve("3de", SIGNS, DIFF_RECURSIVE), 1);
        // Nothing given: stuck without guessing, and with it, two answers.
        assert_eq!(solve("3de", "0,0,0,0,0,0,0,0,0,", DIFF_EXTREME), 0);
        assert_eq!(solve("3de", "0,0,0,0,0,0,0,0,0,", DIFF_RECURSIVE), 2);
        // Givens that clash.
        assert_eq!(solve("3de", "1,1,0,0,0,0,0,0,0,", DIFF_EASY), -1);
        // Signs in a ring.
        assert_eq!(solve("3de", "0R,0D,0,0U,0L,0,0,0,0,", DIFF_RECURSIVE), -1);
        // No bars anywhere in a 3x3 Adjacent puzzle.
        assert_eq!(solve("3ade", "0,0,0,0,0,0,0,0,0,", DIFF_RECURSIVE), -1);
    }

    #[test]
    fn clashing_numbers_leave_the_marks_as_far_as_they_were_worked_out() {
        // The solver places the first column's numbers, then the
        // second's, and stops at the 1 that cannot go there. Its
        // candidates up to then are what the hint shows.
        let mut state = game_of("3de", "1,1,0,0,0,0,0,0,0,");
        assert_eq!(solver_state(&mut state, DIFF_EASY), -1);
        assert_eq!(state.nums, [1, 1, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(marks(&state, 0, 0), [1]);
        assert_eq!(marks(&state, 1, 0), [2, 3]);
        assert_eq!(marks(&state, 0, 1), [2, 3]);
        assert_eq!(marks(&state, 1, 1), [1, 2, 3]);
    }

    #[test]
    fn solve_gives_the_whole_answer() {
        let state = game_of("3de", SIGNS);
        let answer = Unequal::solve(&state, &state, None).unwrap();
        assert_eq!(answer.len(), 10);
        let solved = played(&state, &answer);
        assert!(solved.completed && solved.cheated);
        assert_eq!(solved.nums[..3], [3, 2, 1]);

        // What has been filled in wrongly does not get in the way.
        let wrong = played(&played(&state, "R0,0,1"), "R1,1,1");
        assert_eq!(Unequal::solve(&state, &wrong, None).unwrap(), answer);

        // The generator's answer is used when there is one.
        assert_eq!(Unequal::solve(&state, &state, Some(b"S123231312")).unwrap(), "S123231312");

        // No answer, no move.
        let state = game_of("3de", "1,1,0,0,0,0,0,0,0,");
        assert!(Unequal::solve(&state, &state, None).is_err());
    }

    // ---- Generator ----

    /// Each clue of a description: the squares with numbers, and the
    /// signs (square and flag).
    fn clues_of(state: &State) -> (Vec<usize>, Vec<(usize, u32)>) {
        let numbers = (0..state.nums.len()).filter(|&i| state.nums[i] != 0).collect();
        let mut signs = Vec::new();
        for (i, &f) in state.flags.iter().enumerate() {
            for adj in &ADJTHAN {
                if f & adj.f != 0 {
                    signs.push((i, adj.f));
                }
            }
        }
        (numbers, signs)
    }

    #[test]
    fn generated_puzzles_have_one_answer_and_no_clue_to_spare() {
        for (p, seeds) in [
            ("4de", 6),
            ("5dk", 6),
            ("5dx", 4),
            ("5dr", 4),
            ("5ade", 4),
            ("6adk", 4),
            ("6adx", 3),
            ("7dk", 3),
            ("8de", 2),
            ("9dk", 1),
            ("10de", 1),
        ] {
            let par = params(p);
            for seed in 0..seeds {
                let (desc, aux) = rust_desc(p, &format!("gen{seed}"));
                let state = game_of(p, &desc);

                // The methods allowed reach the answer the generator gave.
                let mut solved = state.clone();
                assert_eq!(solver_state(&mut solved, par.diff), 1, "{p} {desc}");
                assert_eq!(latin_desc(&solved.nums, par.order), aux, "{p} {desc}");
                assert_eq!(check_complete(Some(&solved.nums.clone()), &mut solved), 1);

                // Without any one clue they do not. (Bars are not
                // clues: an Adjacent puzzle always has all of them.)
                let (numbers, signs) = clues_of(&state);
                for &i in &numbers {
                    let mut less = state.clone();
                    less.nums[i] = 0;
                    assert_ne!(solver_state(&mut less, par.diff), 1, "{p} {desc} without number {i}");
                }
                if par.mode == MODE_UNEQUAL {
                    for &(i, f) in &signs {
                        let mut less = state.clone();
                        less.flags[i] &= !f;
                        assert_ne!(solver_state(&mut less, par.diff), 1, "{p} {desc} without sign at {i}");
                    }
                }
            }
        }
    }

    #[test]
    fn large_grids_match_c() {
        // Past the size where set elimination goes over to matching.
        for p in ["11dk", "12adk"] {
            assert_eq!(rust_desc(p, "large"), c_desc(p, "large"), "{p}");
        }
    }

    #[test]
    fn large_grids_are_made_and_have_the_answer_given() {
        // Larger than the C can be waited for.
        for p in ["14dk", "16de", "16adk", "20ade"] {
            let par = params(p);
            let (desc, aux) = rust_desc(p, "larger");
            let state = game_of(p, &desc);
            let mut solved = state.clone();
            assert_eq!(solver_state(&mut solved, par.diff), 1, "{p} {desc}");
            assert_eq!(latin_desc(&solved.nums, par.order), aux, "{p} {desc}");
            assert_eq!(check_complete(Some(&solved.nums.clone()), &mut solved), 1);
        }
    }

    #[test]
    fn adjacent_puzzles_have_every_bar_and_only_those() {
        for seed in 0..5 {
            let (desc, aux) = rust_desc("6adk", &format!("bars{seed}"));
            let state = game_of("6adk", &desc);
            let answer: Vec<i32> = aux[1..].bytes().map(|c| c2n(c as i32, 6)).collect();
            for y in 0..6 {
                for x in 0..6 {
                    let f = state.flags[state.at(x, y)];
                    for adj in &ADJTHAN {
                        let (nx, ny) = (x + adj.dx, y + adj.dy);
                        if nx < 0 || ny < 0 || nx >= 6 || ny >= 6 {
                            assert_eq!(f & adj.f, 0);
                            continue;
                        }
                        let apart = (answer[(y * 6 + x) as usize] - answer[(ny * 6 + nx) as usize]).abs();
                        assert_eq!(f & adj.f != 0, apart == 1, "{desc} at {x},{y}");
                    }
                }
            }
        }
    }

    #[test]
    fn unequal_signs_agree_with_the_answer() {
        for seed in 0..5 {
            let (desc, aux) = rust_desc("7dk", &format!("signs{seed}"));
            let state = game_of("7dk", &desc);
            let answer: Vec<i32> = aux[1..].bytes().map(|c| c2n(c as i32, 7)).collect();
            let (numbers, signs) = clues_of(&state);
            assert!(!signs.is_empty());
            for i in numbers {
                assert_eq!(state.nums[i] as i32, answer[i]);
                assert!(state.flags[i] & F_IMMUTABLE != 0);
            }
            for (i, f) in signs {
                let adj = ADJTHAN.iter().find(|adj| adj.f == f).unwrap();
                let other = (i as i32 + adj.dx + adj.dy * 7) as usize;
                assert!(answer[i] > answer[other], "{desc} at {i}");
            }
        }
    }

    // ---- Play ----

    #[test]
    fn numbers_go_in_and_finish_the_puzzle() {
        let state = game_of("3de", SIGNS);
        let mut state = played(&state, "R0,0,3");
        assert_eq!(state.nums[0], 3);
        assert!(!state.completed);
        for (i, n) in [3, 2, 1, 1, 3, 2, 2, 1, 3].into_iter().enumerate() {
            state = played(&state, &format!("R{},{},{n}", i % 3, i / 3));
        }
        assert!(state.completed && !state.cheated);
        assert_eq!(Unequal::status(&state), 1);
        assert_eq!(Unequal::flash_length(&game_of("3de", SIGNS), &state, 1, &mut ui()), FLASH_TIME);

        // (As in the C, only the position the last number led to counts
        // as completed: a move from there starts again.)
        let after = played(&state, "R0,0,0");
        assert_eq!(after.nums[0], 0);
        assert!(!after.completed);
        assert_eq!(Unequal::flash_length(&state, &after, 1, &mut ui()), 0.0);
        let again = played(&after, "R0,0,3");
        assert!(again.completed);
        assert_eq!(Unequal::flash_length(&after, &again, 1, &mut ui()), FLASH_TIME);

        // Solve finishes it without the flash, and what is played on
        // from there is no longer cheated.
        let start = game_of("3de", SIGNS);
        let solved = played(&start, "S321132213");
        assert!(solved.completed && solved.cheated);
        assert_eq!(Unequal::flash_length(&start, &solved, 1, &mut ui()), 0.0);
        let on = played(&solved, "F0,0,2048");
        assert!(!on.completed && !on.cheated);
    }

    #[test]
    fn errors_are_flagged_on_the_squares_at_fault() {
        let state = game_of("3de", SIGNS);

        // Two the same in a row: both.
        let s = played(&played(&state, "R0,1,2"), "R2,1,2");
        assert!(s.flags[3] & F_ERROR != 0 && s.flags[5] & F_ERROR != 0);
        assert_eq!(s.flags[4] & F_ERROR_MASK, 0);
        // And in a column.
        let s = played(&played(&state, "R1,1,3"), "R1,2,3");
        assert!(s.flags[4] & F_ERROR != 0 && s.flags[7] & F_ERROR != 0);

        // A sign pointing the wrong way: on the square that has it.
        let s = played(&played(&state, "R0,0,1"), "R1,0,2");
        assert_eq!(s.flags[0] & F_ERROR_MASK, F_ERROR_RIGHT);
        assert_eq!(s.flags[1] & F_ERROR_MASK, 0);
        // Equal is wrong too (and a repeat besides).
        let s = played(&played(&state, "R0,0,2"), "R1,0,2");
        assert_eq!(s.flags[0] & F_ERROR_MASK, F_ERROR | F_ERROR_RIGHT);
        // Put right, the flags go.
        let s = played(&s, "R0,0,3");
        assert_eq!(s.flags[0] & F_ERROR_MASK, 0);

        // Adjacent: a bar between numbers that are not one apart, and
        // no bar between numbers that are.
        let state = game_of("3ade", BARS);
        let s = played(&state, "R1,0,3");
        assert_eq!(s.flags[0] & F_ERROR_MASK, F_ERROR_RIGHT);
        assert_eq!(s.flags[1] & F_ERROR_MASK, F_ERROR_LEFT);
        let s = played(&played(&state, "R1,1,3"), "R2,1,2");
        assert_eq!(s.flags[4] & F_ERROR_MASK, F_ERROR_RIGHT);
        assert_eq!(s.flags[5] & F_ERROR_MASK, F_ERROR_LEFT);
    }

    #[test]
    fn pencil_marks_turn_over_and_go_when_a_number_is_put() {
        let state = game_of("3de", SIGNS);
        let s = played(&played(&state, "P1,2,2"), "P1,2,3");
        assert_eq!(marks(&s, 1, 2), [2, 3]);
        let s = played(&s, "P1,2,2");
        assert_eq!(marks(&s, 1, 2), [3]);
        let s = played(&s, "R1,2,1");
        assert_eq!(marks(&s, 1, 2), [0i32; 0]);
        assert_eq!(s.nums[7], 1);

        // Mark fills in every mark everywhere.
        let s = played(&s, "M");
        assert_eq!(marks(&s, 0, 0), [1, 2, 3]);
        assert_eq!(marks(&s, 1, 2), [1, 2, 3]);
        assert!(s.hints.iter().all(|&h| h == 1));

        // The hint leaves only what the easy methods cannot rule out,
        // and places what they can.
        let s = played(&game_of("3de", "0R,0,0,0,0,0,0,0,0,"), "H");
        assert_eq!(marks(&s, 0, 0), [2, 3]);
        assert_eq!(marks(&s, 1, 0), [1, 2]);
        let s = played(&game_of("3de", SIGNS), "H");
        assert_eq!(s.nums[..3], [3, 2, 1]);
        assert!(!s.completed, "a hint does not finish the puzzle for you");
    }

    #[test]
    fn signs_are_greyed_out_and_back() {
        let state = game_of("3de", SIGNS);
        let s = played(&state, &format!("F0,0,{F_SPENT_RIGHT}"));
        assert_eq!(s.flags[0] & F_SPENT_MASK, F_SPENT_RIGHT);
        let s = played(&s, &format!("F0,0,{}", F_SPENT_RIGHT | F_SPENT_DOWN));
        assert_eq!(s.flags[0] & F_SPENT_MASK, F_SPENT_DOWN);
        assert_eq!(s.flags[0] & F_ADJ_RIGHT, F_ADJ_RIGHT);
    }

    #[test]
    fn moves_that_make_no_sense_are_refused() {
        let state = game_of("3de", SIGNS);
        for mv in [
            "",
            "R",
            "R0,0",
            "R3,0,1",
            "R0,3,1",
            "R-1,0,1",
            "R0,0,4",
            "R0,0,-1",
            "P0,0,4",
            "P0;0;1",
            "S",
            "S12323131",
            "S1232313123",
            "S123231310",
            "S123231314",
            "S12323131a",
            "F0,0,1",
            "F0,0,2",
            "F0,0,-1024",
            "F3,0,1024",
            "F0,0",
            "X",
            "r0,0,1",
        ] {
            assert!(Unequal::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // Whatever follows the numbers is not looked at.
        assert!(Unequal::execute_move(&state, b"R0,0,1junk").is_some());
        assert!(Unequal::execute_move(&state, b"Mjunk").is_some());
        // From order 10 a solution is written in digits from 0 and letters.
        let (desc, aux) = rust_desc("10de", "letters");
        let state = game_of("10de", &desc);
        assert!(aux.contains('0') && aux.contains('9') && !aux.contains('A'));
        assert!(played(&state, &aux).completed);
    }

    // ---- Mouse and keys ----

    #[test]
    fn a_tap_highlights_and_a_second_tap_pencils() {
        let state = game_of("3de", "0R,0,0,0,2,0,0,0,0,");
        let ds = drawstate(&state, 32);
        let mut ui = ui();
        let centre = |x: i32| ds.coord(x) + 16;
        let tap = |ui: &mut Ui, x: i32, y: i32, button: i32| {
            assert!(matches!(
                Unequal::interpret_move(&state, ui, Some(&ds), centre(x), centre(y), button),
                Move::UiUpdate
            ));
        };

        tap(&mut ui, 2, 1, ffi::LEFT_BUTTON);
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hpencil, ui.hcursor), (2, 1, true, false, false));
        tap(&mut ui, 2, 1, ffi::LEFT_BUTTON);
        assert_eq!((ui.hshow, ui.hpencil), (true, true));
        tap(&mut ui, 2, 1, ffi::LEFT_BUTTON);
        assert_eq!((ui.hshow, ui.hpencil), (true, false));
        // Another square: the highlight moves, and stays the kind it was.
        tap(&mut ui, 2, 1, ffi::LEFT_BUTTON);
        tap(&mut ui, 0, 2, ffi::LEFT_BUTTON);
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hpencil), (0, 2, true, true));
        // A given number cannot be highlighted.
        tap(&mut ui, 1, 1, ffi::LEFT_BUTTON);
        assert_eq!((ui.hshow, ui.hpencil), (false, false));

        // The right button pencils at once, and takes it away again.
        tap(&mut ui, 0, 0, ffi::RIGHT_BUTTON);
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hpencil), (0, 0, true, true));
        tap(&mut ui, 0, 0, ffi::RIGHT_BUTTON);
        assert_eq!((ui.hshow, ui.hpencil), (false, false));
        // Not on a square with a number in it.
        tap(&mut ui, 0, 0, ffi::RIGHT_BUTTON);
        tap(&mut ui, 1, 1, ffi::RIGHT_BUTTON);
        assert_eq!((ui.hshow, ui.hpencil), (false, false));

        // Outside the grid, the highlight goes.
        tap(&mut ui, 0, 0, ffi::LEFT_BUTTON);
        assert!(matches!(
            Unequal::interpret_move(&state, &mut ui, Some(&ds), 2, 2, ffi::LEFT_BUTTON),
            Move::UiUpdate
        ));
        assert!(!ui.hshow);
        // The middle button does nothing anywhere.
        assert!(matches!(
            Unequal::interpret_move(&state, &mut ui, Some(&ds), centre(0), centre(0), ffi::MIDDLE_BUTTON),
            Move::Unused
        ));
        assert!(matches!(
            Unequal::interpret_move(&state, &mut ui, Some(&ds), 2, 2, ffi::MIDDLE_BUTTON),
            Move::Unused
        ));
    }

    #[test]
    fn a_tap_on_a_sign_greys_it() {
        // 0 > 1 along the top; 3 above is less than 6 below it (the
        // sign belongs to the lower square, pointing up).
        let state = game_of("3de", "0R,0,0,0,0,0,0U,0,0L,");
        let ds = drawstate(&state, 32);
        let mut ui = ui();
        // The gap to the right of a square starts 33 pixels in.
        let gap = |x: i32| ds.coord(x) + 40;
        let centre = |x: i32| ds.coord(x) + 16;
        let mut click =
            |x: i32, y: i32| Unequal::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON);

        assert_eq!(made(click(gap(0), centre(0))), format!("F0,0,{F_SPENT_RIGHT}"));
        // The sign between (1,2) and (2,2) is the right-hand square's.
        assert_eq!(made(click(gap(1), centre(2))), format!("F2,2,{F_SPENT_LEFT}"));
        // The one between (0,1) and (0,2) is the lower square's.
        assert_eq!(made(click(centre(0), gap(1))), format!("F0,2,{F_SPENT_UP}"));
        // No sign there.
        assert!(matches!(click(gap(1), centre(0)), Move::Unused));
        assert!(matches!(click(centre(1), gap(0)), Move::Unused));
        // The corner between four squares is nothing.
        assert!(matches!(click(gap(0), gap(0)), Move::Unused));
        // The last pixel of the square is still the square.
        assert!(matches!(click(ds.coord(0) + 32, centre(0)), Move::UiUpdate));
        assert_eq!(made(click(ds.coord(0) + 33, centre(0))), format!("F0,0,{F_SPENT_RIGHT}"));

        // A sign pointing down, from the square above.
        let state = game_of("3de", "0D,0,0,0,0,0,0,0,0,");
        let mut ui = self::ui();
        assert_eq!(
            made(Unequal::interpret_move(&state, &mut ui, Some(&ds), centre(0), gap(0), ffi::RIGHT_BUTTON)),
            format!("F0,0,{F_SPENT_DOWN}")
        );
    }

    #[test]
    fn shifted_arrows_grey_the_sign_that_way() {
        let state = game_of("3de", "0R,0,0,0,0,0,0U,0,0L,");
        let mut ui = ui();
        let shift = ffi::MOD_SHFT;
        let key = |ui: &mut Ui, button: i32| Unequal::interpret_move(&state, ui, None, 0, 0, button);

        // From (0,0) rightwards: its own sign.
        assert_eq!(made(key(&mut ui, ffi::CURSOR_RIGHT | shift)), format!("F0,0,{F_SPENT_RIGHT}"));
        assert!(ui.hshow && ui.hcursor);
        assert_eq!((ui.hx, ui.hy), (0, 0), "the cursor stays where it was");
        // Down from there: no sign.
        assert!(matches!(key(&mut ui, ffi::CURSOR_DOWN | ffi::MOD_CTRL), Move::UiUpdate));
        // Off the edge: nothing.
        assert!(matches!(key(&mut ui, ffi::CURSOR_UP | shift), Move::UiUpdate));

        // From (0,1) downwards: the sign belongs to the square below.
        ui.hy = 1;
        assert_eq!(made(key(&mut ui, ffi::CURSOR_DOWN | shift)), format!("F0,2,{F_SPENT_UP}"));
        // From (1,0) leftwards: the sign of (0,0) again.
        (ui.hx, ui.hy) = (1, 0);
        assert_eq!(made(key(&mut ui, ffi::CURSOR_LEFT | shift)), format!("F0,0,{F_SPENT_RIGHT}"));

        // A bar belongs to the square above or to the left of it,
        // whichever side it is greyed from.
        let state = game_of("3ade", BARS);
        let key = |ui: &mut Ui, button: i32| Unequal::interpret_move(&state, ui, None, 0, 0, button);
        (ui.hx, ui.hy) = (1, 0);
        assert_eq!(made(key(&mut ui, ffi::CURSOR_LEFT | shift)), format!("F0,0,{F_SPENT_RIGHT}"));
        assert_eq!(made(key(&mut ui, ffi::CURSOR_RIGHT | shift)), format!("F1,0,{F_SPENT_RIGHT}"));
        assert_eq!(made(key(&mut ui, ffi::CURSOR_DOWN | shift)), format!("F1,0,{F_SPENT_DOWN}"));
        (ui.hx, ui.hy) = (1, 1);
        assert_eq!(made(key(&mut ui, ffi::CURSOR_UP | shift)), format!("F1,0,{F_SPENT_DOWN}"));
        // No bar below (1,1).
        assert!(matches!(key(&mut ui, ffi::CURSOR_DOWN | shift), Move::UiUpdate));
    }

    #[test]
    fn keys_put_numbers_and_marks() {
        let state = game_of("3de", "0R,0,0,0,2,0,0,0,0,");
        let mut ui = ui();
        let key =
            |ui: &mut Ui, state: &State, button: i32| Unequal::interpret_move(state, ui, None, 0, 0, button);

        // Nothing highlighted: numbers do nothing.
        assert!(matches!(key(&mut ui, &state, '1' as i32), Move::Unused));
        // An arrow shows the cursor and moves it.
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_RIGHT), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hcursor), (1, 0, true, true));
        // At the edge it stays.
        ui.hy = 0;
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_UP), Move::NoEffect));

        assert_eq!(made(key(&mut ui, &state, '3' as i32)), "R1,0,3");
        assert!(ui.hshow, "the keyboard cursor stays");
        // Too big for the grid.
        assert!(matches!(key(&mut ui, &state, '4' as i32), Move::Unused));
        // Clearing an empty square with no marks is nothing.
        assert!(matches!(key(&mut ui, &state, 8), Move::Unused));
        assert!(matches!(key(&mut ui, &state, '0' as i32), Move::Unused));
        // With marks it clears them.
        let marked = played(&state, "P1,0,2");
        assert_eq!(made(key(&mut ui, &marked, 8)), "R1,0,0");
        // The same number again is nothing.
        let filled = played(&state, "R1,0,3");
        assert!(matches!(key(&mut ui, &filled, '3' as i32), Move::Unused));
        assert_eq!(made(key(&mut ui, &filled, '1' as i32)), "R1,0,1");

        // Select turns the cursor to pencil and back.
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert!(ui.hpencil);
        assert_eq!(Unequal::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "Ink");
        assert_eq!(made(key(&mut ui, &state, '3' as i32)), "P1,0,3");
        // No pencil in a filled square.
        assert!(matches!(key(&mut ui, &filled, '2' as i32), Move::Unused));
        // Pencil and clear is a plain clear.
        assert_eq!(made(key(&mut ui, &marked, ' ' as i32)), "R1,0,0");
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_SELECT2), Move::UiUpdate));
        assert!(!ui.hpencil);
        assert_eq!(Unequal::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "Pencil");

        // A given number cannot be changed.
        (ui.hx, ui.hy) = (1, 1);
        assert!(matches!(key(&mut ui, &state, '1' as i32), Move::Unused));

        // Mark and hint, in either case, cursor or none.
        for (button, mv) in [('M', "M"), ('m', "M"), ('H', "H"), ('h', "H")] {
            assert_eq!(made(key(&mut ui, &state, button as i32)), mv);
        }
        ui.hshow = false;
        assert_eq!(made(key(&mut ui, &state, 'h' as i32)), "H");
        assert_eq!(Unequal::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "");
    }

    #[test]
    fn letters_are_numbers_from_order_ten() {
        let (desc, _) = rust_desc("12de", "letters");
        let state = game_of("12de", &desc);
        let (x, y) = (0..144).find(|&i| state.nums[i] == 0).map(|i| (i as i32 % 12, i as i32 / 12)).unwrap();
        let mut ui = Ui { hx: x, hy: y, hshow: true, hcursor: true, ..ui() };
        let key = |ui: &mut Ui, button: char| Unequal::interpret_move(&state, ui, None, 0, 0, button as i32);

        assert_eq!(made(key(&mut ui, '0')), format!("R{x},{y},1"));
        assert_eq!(made(key(&mut ui, '9')), format!("R{x},{y},10"));
        assert_eq!(made(key(&mut ui, 'a')), format!("R{x},{y},11"));
        assert_eq!(made(key(&mut ui, 'B')), format!("R{x},{y},12"));
        // Beyond the order, a letter is no number; h and m are then the
        // hint and the marks. Their capitals always are.
        assert!(matches!(key(&mut ui, 'c'), Move::Unused));
        assert_eq!(made(key(&mut ui, 'h')), "H");
        assert_eq!(made(key(&mut ui, 'm')), "M");
        assert_eq!(made(key(&mut ui, 'H')), "H");
    }

    #[test]
    fn the_highlight_can_go_after_each_number() {
        let state = game_of("3de", SIGNS);
        let ds = drawstate(&state, 32);
        let mut ui = Ui { pencil_keep_highlight: false, ..ui() };
        let at = ds.coord(1) + 16;

        // Put there with the mouse, it goes once a number is entered.
        Unequal::interpret_move(&state, &mut ui, Some(&ds), at, at, ffi::LEFT_BUTTON);
        assert_eq!(made(Unequal::interpret_move(&state, &mut ui, None, 0, 0, '2' as i32)), "R1,1,2");
        assert!(!ui.hshow);
        // Even when the number changes nothing.
        Unequal::interpret_move(&state, &mut ui, Some(&ds), at, at, ffi::LEFT_BUTTON);
        assert!(matches!(Unequal::interpret_move(&state, &mut ui, None, 0, 0, 8), Move::UiUpdate));
        assert!(!ui.hshow);
        // The keyboard cursor stays whatever the setting.
        Unequal::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_DOWN);
        assert_eq!((ui.hx, ui.hy), (1, 2));
        assert_eq!(made(Unequal::interpret_move(&state, &mut ui, None, 0, 0, '2' as i32)), "R1,2,2");
        assert!(ui.hshow);

        // The setting reads back.
        let prefs = Unequal::get_prefs(&ui);
        assert_eq!(prefs.len(), 1);
        assert!(matches!(&prefs[0], ConfigItem::Boolean { value: false, .. }));
    }

    #[test]
    fn a_pencil_highlight_goes_when_its_square_fills() {
        let state = game_of("3de", SIGNS);
        let filled = played(&state, "R1,1,2");

        let mut ui = Ui { hx: 1, hy: 1, hshow: true, hpencil: true, ..ui() };
        Unequal::changed_state(&mut ui, Some(&state), &filled);
        assert_eq!((ui.hshow, ui.hpencil), (false, false));
        // Not the keyboard cursor, nor a plain highlight.
        let mut ui = Ui { hx: 1, hy: 1, hshow: true, hpencil: true, hcursor: true, ..self::ui() };
        Unequal::changed_state(&mut ui, Some(&state), &filled);
        assert!(ui.hshow && ui.hpencil);
        let mut ui = Ui { hx: 1, hy: 1, hshow: true, ..self::ui() };
        Unequal::changed_state(&mut ui, Some(&state), &filled);
        assert!(ui.hshow);
    }

    // ---- Appearance ----

    #[test]
    fn text_shows_the_numbers_and_signs() {
        let state = played(&game_of("3de", "0R,0,0,0D,2,0,0,0U,0L,"), "R0,0,3");
        assert_eq!(Unequal::text_format(&state), "3>. .\n     \n. 2 .\nv ^  \n. .<.\n");

        let state = game_of("3ade", BARS);
        assert_eq!(Unequal::text_format(&state), "1|.|.\n- -  \n.|. .\n-   -\n. .|.\n");

        // Letters from order 10.
        let (desc, aux) = rust_desc("10de", "text");
        let solved = played(&game_of("10de", &desc), &aux);
        let text = Unequal::text_format(&solved);
        assert_eq!(text.lines().count(), 19);
        assert!(text.lines().all(|l| l.len() == 19));
        assert!(text.contains('0') && text.contains('9') && !text.contains('.'));
    }

    #[test]
    fn the_board_is_squares_with_half_a_square_between() {
        assert_eq!(
            Unequal::compute_size(&params("4"), 32, None),
            (32 * 4 + 16 * 3 + 32, 32 * 4 + 16 * 3 + 32)
        );
        assert_eq!(Unequal::compute_size(&params("7"), 15, None), (15 * 7 + 7 * 6 + 14, 15 * 7 + 7 * 6 + 14));

        let state = game_of("3de", SIGNS);
        let ds = drawstate(&state, 32);
        assert_eq!((ds.coord(0), ds.coord(1), ds.coord(2)), (16, 64, 112));
        // A square owns the gap to its right and below.
        assert_eq!((ds.square_at(15), ds.square_at(16), ds.square_at(63), ds.square_at(64)), (-1, 0, 0, 1));
        assert_eq!(ds.square_at(0), -1);

        let ui = Ui { hx: 2, hy: 1, hshow: true, ..ui() };
        assert_eq!(Unequal::cursor_location(&ui, &ds, &state, &params("3de")), Some((112, 64, 32, 32)));
        let ui = self::ui();
        assert_eq!(Unequal::cursor_location(&ui, &ds, &state, &params("3de")), None);
    }
}
