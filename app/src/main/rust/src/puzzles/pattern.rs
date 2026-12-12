//! Pattern (nonograms): colour each square black or white so that the
//! runs of black in every row and column have the lengths given beside it.
//!
//! Ported from `pattern.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
}

const PRESETS: [Params; 5] = [
    Params { w: 10, h: 10 },
    Params { w: 15, h: 15 },
    Params { w: 20, h: 20 },
    Params { w: 25, h: 25 },
    Params { w: 30, h: 30 },
];

// What a square of the board holds.
const GRID_UNKNOWN: u8 = 2;
const GRID_FULL: u8 = 1;
const GRID_EMPTY: u8 = 0;

// What the solver knows of a square. (The numbers differ from the ones
// above, as they do in the C.)
const UNKNOWN: u8 = 0;
const BLOCK: u8 = 1;
const DOT: u8 = 2;
const STILL_UNKNOWN: u8 = 3;

const FLASH_TIME: f32 = 0.13;

const COL_BACKGROUND: i32 = 0;
const COL_EMPTY: i32 = 1;
const COL_FULL: i32 = 2;
const COL_TEXT: i32 = 3;
const COL_UNKNOWN: i32 = 4;
const COL_GRID: i32 = 5;
const COL_CURSOR: i32 = 6;
const COL_ERROR: i32 = 7;
const COL_CURSOR_GUIDE: i32 = 8;
const NCOLOURS: usize = 9;

/// The clues of every column, left to right, and then of every row.
#[derive(Debug, PartialEq)]
struct Clues {
    /// Where each line's clues begin in `data`, and where the last end.
    start: Vec<usize>,
    data: Vec<i32>,
}

impl Clues {
    fn new() -> Clues {
        Clues { start: vec![0], data: Vec::new() }
    }

    fn line(&self, i: usize) -> &[i32] {
        &self.data[self.start[i]..self.start[i + 1]]
    }

    fn end_line(&mut self) {
        self.start.push(self.data.len());
    }

    /// The clues that describe a finished picture.
    fn of_grid(grid: &[u8], w: usize, h: usize) -> Clues {
        let mut clues = Clues::new();
        for i in 0..w {
            runs(&mut clues.data, grid, i, h, w);
            clues.end_line();
        }
        for i in 0..h {
            runs(&mut clues.data, grid, i * w, w, 1);
            clues.end_line();
        }
        clues
    }
}

/// Appends the lengths of the runs of black in one line to `out`, and says
/// whether the line is finished: no square of it still unknown.
fn runs(out: &mut Vec<i32>, grid: &[u8], start: usize, len: usize, step: usize) -> bool {
    let mut run = 0;
    let mut finished = true;
    for i in 0..len {
        match grid[start + i * step] {
            GRID_FULL => run += 1,
            other => {
                if run > 0 {
                    out.push(run);
                    run = 0;
                }
                finished &= other != GRID_UNKNOWN;
            }
        }
    }
    if run > 0 {
        out.push(run);
    }
    finished
}

/// The parts of a game that play does not change.
struct Common {
    w: usize,
    h: usize,
    clues: Clues,
    /// Squares given in the description, which stay as they are.
    immutable: Vec<bool>,
    /// Whether the clues need the smaller of the two sizes of number.
    small_font: bool,
}

#[derive(Clone)]
pub struct State {
    common: Rc<Common>,
    grid: Vec<u8>,
    completed: bool,
    cheated: bool,
}

pub struct Ui {
    dragging: bool,
    drag_start_x: i32,
    drag_start_y: i32,
    drag_end_x: i32,
    drag_end_y: i32,
    /// The drag and release events that belong to the button held.
    drag: i32,
    release: i32,
    /// What the squares dragged over will become.
    state: u8,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
}

pub struct DrawState {
    started: bool,
    w: i32,
    h: i32,
    tilesize: i32,
    /// What is drawn in each square, and in what colour each line's clues.
    visible: Vec<u8>,
    numcolours: Vec<u8>,
    cur_x: i32,
    cur_y: i32,
}

/// The squares of clue space beside a grid `d` squares long.
fn tlborder(d: i32) -> i32 {
    d / 5 + 2
}

fn border(ts: i32) -> i32 {
    3 * ts / 4
}

fn gutter(ts: i32) -> i32 {
    ts / 2
}

fn from_coord(ts: i32, d: i32, x: i32) -> i32 {
    (x - (border(ts) + gutter(ts) + ts * (tlborder(d) - 1))) / ts - 1
}

fn to_coord(ts: i32, d: i32, x: i32) -> i32 {
    border(ts) + gutter(ts) + ts * (tlborder(d) + x)
}

fn size(ts: i32, d: i32) -> i32 {
    2 * border(ts) + gutter(ts) + ts * (tlborder(d) + d)
}

// ----------------------------------------------------------------------
// Making a picture.

/// A random picture, half black: noise, smoothed once, cut at its median.
fn generate(rs: &mut RandomState, w: usize, h: usize, grid: &mut [u8]) {
    // Single precision throughout, as in the C: the picture depends on
    // exactly how these sums round.
    let noise: Vec<f32> = (0..w * h).map(|_| rs.upto(100_000_000) as f32 / 100_000_000.0f32).collect();

    let mut smooth = vec![0.0f32; w * h];
    for i in 0..h as isize {
        for j in 0..w as isize {
            // The average of the surrounding squares.
            let mut n = 0;
            let mut sx = 0.0f32;
            for p in -1..=1isize {
                for q in -1..=1isize {
                    if i + p < 0 || i + p >= h as isize || j + q < 0 || j + q >= w as isize {
                        continue;
                    }
                    if (h == 2 && p != 0) || (w == 2 && q != 0) {
                        continue;
                    }
                    n += 1;
                    sx += noise[(i + p) as usize * w + (j + q) as usize];
                }
            }
            smooth[i as usize * w + j as usize] = sx / n as f32;
        }
    }

    let mut sorted = smooth.clone();
    sorted.sort_unstable_by(|a, b| a.partial_cmp(b).unwrap());

    // A threshold that makes half the squares black. With an odd number
    // of squares, just under or just over half, at random.
    let mut index = w * h / 2;
    if w & h & 1 != 0 {
        index += rs.upto(2) as usize;
    }
    let threshold = if index < w * h { sorted[index] } else { sorted[w * h - 1] + 1.0 };

    for (square, &value) in grid.iter_mut().zip(&smooth) {
        *square = if value >= threshold { GRID_FULL } else { GRID_EMPTY };
    }
}

// ----------------------------------------------------------------------
// The solver.

/// Works on one row or column at a time: finds what every arrangement of
/// the runs that fits what is known has in common.
///
/// The search is the C's `do_recurse`, with the same shortcut: for each
/// run it remembers a span of starting positions already tried and a span
/// that led to an arrangement, and anything inside the first span is
/// answered from the second without being tried. The spans can cover
/// positions never tried, so the answer is not always the whole truth,
/// and which puzzles count as soluble depends on it; it is reproduced
/// exactly. What differs is the bookkeeping. The C fills in a trial row
/// square by square and ORs the whole of it into the result at every
/// arrangement found; here each placing is checked in constant time from
/// tables, and what it contributes is added to the result as ranges.
struct LineSolver {
    len: usize,
    known: Vec<u8>,
    /// For each position, the first known black square at or after it.
    next_block: Vec<usize>,
    /// For each position, how many known white squares come before it.
    dots_before: Vec<u32>,
    /// Running differences of how many arrangements found put a white
    /// square, or a black one, at each position.
    add_dot: Vec<i32>,
    add_block: Vec<i32>,
    min_done: Vec<usize>,
    max_done: Vec<usize>,
    min_ok: Vec<usize>,
    max_ok: Vec<usize>,
    /// Every square filled in since this was last emptied.
    log: Vec<usize>,
}

impl LineSolver {
    fn new(max: usize) -> LineSolver {
        LineSolver {
            len: 0,
            known: vec![0; max],
            next_block: vec![0; max + 1],
            dots_before: vec![0; max + 1],
            add_dot: vec![0; max + 1],
            add_block: vec![0; max + 1],
            min_done: vec![0; max],
            max_done: vec![0; max],
            min_ok: vec![0; max],
            max_ok: vec![0; max],
            log: Vec::new(),
        }
    }

    /// Places run `ndone` and those after it in the squares from `lowest`
    /// on, with `freespace` squares to spare. Returns the C's answer
    /// (whether this is thought to lead to an arrangement) and whether an
    /// arrangement was recorded on the way, in which case the caller
    /// records its own part of it.
    fn recurse(&mut self, data: &[i32], freespace: i32, ndone: usize, lowest: usize) -> (bool, bool) {
        let len = self.len;
        if ndone == data.len() {
            // No runs left: the rest is white, if it can be.
            if self.next_block[lowest] < len {
                return (false, false);
            }
            self.add_dot[lowest] += 1;
            self.add_dot[len] -= 1;
            return (true, true);
        }

        if lowest >= self.min_done[ndone] && lowest <= self.max_done[ndone] {
            let ok = lowest >= self.min_ok[ndone] && lowest <= self.max_ok[ndone];
            return (ok, ok);
        }
        if lowest < self.min_done[ndone] {
            self.min_done[ndone] = lowest;
        }
        if lowest > self.max_done[ndone] {
            self.max_done[ndone] = lowest;
        }

        let d = data[ndone] as usize;
        // The white squares before the run may not cover a known black one.
        let limit = self.next_block[lowest];
        let mut any = false;
        let mut i = 0;
        while i as i32 <= freespace {
            let s = lowest + i;
            let e = s + d;
            if s > limit || e > len {
                break;
            }
            if self.dots_before[e] == self.dots_before[s] && (e == len || self.known[e] != BLOCK) {
                let next = if e < len { e + 1 } else { e };
                let (found, recorded) = self.recurse(data, freespace - i as i32, ndone + 1, next);
                if found {
                    if lowest < self.min_ok[ndone] {
                        self.min_ok[ndone] = lowest;
                    }
                    if s > self.max_ok[ndone] {
                        self.max_ok[ndone] = s;
                    }
                    if s > self.max_done[ndone] {
                        self.max_done[ndone] = s;
                    }
                }
                if recorded {
                    self.add_dot[lowest] += 1;
                    self.add_dot[s] -= 1;
                    self.add_block[s] += 1;
                    self.add_block[e] -= 1;
                    self.add_dot[e] += 1;
                    self.add_dot[next] -= 1;
                    any = true;
                }
            }
            i += 1;
        }
        (lowest >= self.min_ok[ndone] && lowest <= self.max_ok[ndone], any)
    }

    /// Works on the line of `len` squares of `matrix` from `start`, `step`
    /// apart, whose clues are `data`. Fills in whatever it learns, counts
    /// each square learnt in `changed`, and returns whether there was any.
    fn row(
        &mut self,
        matrix: &mut [u8],
        start: usize,
        len: usize,
        step: usize,
        data: &[i32],
        changed: &mut [u32],
    ) -> bool {
        self.len = len;
        let mut freespace = len as i32 + 1;
        for (n, &d) in data.iter().enumerate() {
            self.min_done[n] = len - 1;
            self.min_ok[n] = len - 1;
            self.max_done[n] = 0;
            self.max_ok[n] = 0;
            freespace -= d + 1;
        }
        for i in 0..len {
            self.known[i] = matrix[start + i * step];
        }
        freespace -= self.known[..len].iter().rev().take_while(|&&k| k == DOT).count() as i32;

        let whole = if data.is_empty() {
            Some(DOT)
        } else if data.len() == 1 && data[0] == len as i32 {
            Some(BLOCK)
        } else {
            self.next_block[len] = len;
            for i in (0..len).rev() {
                self.next_block[i] = if self.known[i] == BLOCK { i } else { self.next_block[i + 1] };
            }
            self.dots_before[0] = 0;
            for i in 0..len {
                self.dots_before[i + 1] = self.dots_before[i] + (self.known[i] == DOT) as u32;
            }
            self.add_dot[..=len].fill(0);
            self.add_block[..=len].fill(0);
            self.recurse(data, freespace, 0, 0);
            None
        };

        let mut done_any = false;
        let (mut dots, mut blocks) = (0, 0);
        for i in 0..len {
            let deduced = match whole {
                Some(all) => all,
                None => {
                    dots += self.add_dot[i];
                    blocks += self.add_block[i];
                    (if dots > 0 { DOT } else { 0 }) | (if blocks > 0 { BLOCK } else { 0 })
                }
            };
            if deduced != 0 && deduced != STILL_UNKNOWN && self.known[i] == UNKNOWN {
                matrix[start + i * step] = deduced;
                self.log.push(start + i * step);
                changed[i] += 1;
                done_any = true;
            }
        }
        done_any
    }
}

/// The solver's working space, kept from one picture tried to the next.
struct Solver {
    line: LineSolver,
    changed_h: Vec<u32>,
    changed_w: Vec<u32>,
}

impl Solver {
    fn new(w: usize, h: usize) -> Solver {
        Solver { line: LineSolver::new(w.max(h)), changed_h: vec![0; h], changed_w: vec![0; w] }
    }

    /// Solves as far as working line by line goes, from whatever `matrix`
    /// already holds, and returns whether that was all the way.
    ///
    /// Lines are taken in the C's order, those with most news first,
    /// since with the shortcut above the order can matter to the result.
    fn solve(&mut self, clues: &Clues, w: usize, h: usize, matrix: &mut [u8]) -> bool {
        // To begin with, a line's score is how many squares its clues
        // settle outright, and how many are given.
        let score = |data: &[i32], len: usize| -> u32 {
            if data.is_empty() {
                return len as u32;
            }
            let freespace = len as i32 + 1 - data.iter().map(|&d| d + 1).sum::<i32>();
            data.iter().filter(|&&d| d > freespace).map(|&d| (d - freespace) as u32).sum()
        };
        for i in 0..h {
            let given = matrix[i * w..(i + 1) * w].iter().filter(|&&m| m != UNKNOWN).count();
            self.changed_h[i] = score(clues.line(w + i), w) + given as u32;
        }
        for i in 0..w {
            let given = (0..h).filter(|&j| matrix[j * w + i] != UNKNOWN).count();
            self.changed_w[i] = score(clues.line(i), h) + given as u32;
        }
        self.line.log.clear();
        self.run(clues, w, h, matrix);
        matrix.iter().all(|&m| m != UNKNOWN)
    }

    /// Fills in a square from outside, for `run` to work on from.
    fn tell(&mut self, matrix: &mut [u8], w: usize, sq: usize, value: u8) {
        matrix[sq] = value;
        self.changed_h[sq / w] += 1;
        self.changed_w[sq % w] += 1;
    }

    /// Works through the lines that have news, and those that gives news
    /// to, until none has.
    fn run(&mut self, clues: &Clues, w: usize, h: usize, matrix: &mut [u8]) {
        let mut max_h = self.changed_h.iter().copied().max().unwrap_or(0);
        let mut max_w = self.changed_w.iter().copied().max().unwrap_or(0);

        loop {
            while max_h != 0 && max_h >= max_w {
                for i in 0..h {
                    if self.changed_h[i] >= max_h {
                        self.line.row(matrix, i * w, w, 1, clues.line(w + i), &mut self.changed_w);
                        self.changed_h[i] = 0;
                    }
                }
                max_w = self.changed_w.iter().copied().max().unwrap_or(0);
                max_h -= 1;
            }
            while max_w != 0 && max_w >= max_h {
                for i in 0..w {
                    if self.changed_w[i] >= max_w {
                        self.line.row(matrix, i, h, w, clues.line(i), &mut self.changed_h);
                        self.changed_w[i] = 0;
                    }
                }
                max_h = self.changed_h.iter().copied().max().unwrap_or(0);
                max_w -= 1;
            }
            if max_h == 0 && max_w == 0 {
                break;
            }
        }
    }
}

/// How long the C's way of making a puzzle is kept up before the other is
/// used, counted in squares: this many, over the squares of the grid, is
/// the number of pictures tried.
const SQUARES_TRIED: usize = 1_000_000;

/// How many squares are tried at each point where one must be given,
/// for the one that helps the solver most.
const CANDIDATES: usize = 16;

/// A random picture that the solver can reconstruct from its clues. If
/// `tries` is given and none of that many pictures will do, the last is
/// returned with the squares of it that have to be given as well.
///
/// The C's way is to make pictures until the solver can do one. That
/// takes a few tries at 30x30 and a couple of hundred at 40x40, but tens
/// of thousands at 50x50, and beyond that it does not end: in a large
/// picture of this kind no line has a run long enough to start from. So
/// do long thin grids take very long, where few pictures have no line all
/// of one colour. So here, unless the original way is asked for, the
/// last picture made after `SQUARES_TRIED` is kept, and squares of it are
/// given until the solver can do it.
fn generate_soluble(
    rs: &mut RandomState,
    w: usize,
    h: usize,
    tries: Option<usize>,
) -> (Vec<u8>, Option<Vec<bool>>) {
    let mut grid = vec![0u8; w * h];
    let mut matrix = vec![0u8; w * h];
    let mut solver = Solver::new(w, h);
    let mut tried = 0;
    loop {
        generate(rs, w, h, &mut grid);
        tried += 1;

        // The game is a bit too easy if any row or column is all of one
        // colour, so such pictures are passed over.
        let mixed = |start: usize, len: usize, step: usize| {
            let first = grid[start];
            (1..len).any(|i| grid[start + i * step] != first)
        };
        let plain =
            (w > 2 && !(0..h).all(|i| mixed(i * w, w, 1))) || (h > 2 && !(0..w).all(|j| mixed(j, h, w)));

        let clues = Clues::of_grid(&grid, w, h);
        if !plain {
            matrix.fill(UNKNOWN);
            if solver.solve(&clues, w, h, &mut matrix) {
                return (grid, None);
            }
        }
        if tries == Some(tried) {
            // (None to give, if the solver could do the picture and it
            // was only passed over for a line of one colour.)
            let given = give_squares(&grid, w, h, &clues, &mut solver);
            let any = given.contains(&true);
            return (grid, any.then_some(given));
        }
    }
}

/// Chooses squares of a picture to give the player, so that the solver
/// can find the rest from them and the clues.
///
/// Whenever the solver is stuck, one more is given: of the next few
/// unknown squares in reading order, the one from which the solver gets
/// furthest. (Reading order, because the solver does best working out
/// from what it has; squares given here and there need several times as
/// many. With sixteen to choose from, about one square in seventy is
/// given at 100x100, which is as few as are left by giving more and then
/// taking back each that can be spared, and a great deal quicker.)
fn give_squares(grid: &[u8], w: usize, h: usize, clues: &Clues, solver: &mut Solver) -> Vec<bool> {
    let truth = |sq: usize| if grid[sq] == GRID_FULL { BLOCK } else { DOT };
    let mut given = vec![false; w * h];
    let mut matrix = vec![UNKNOWN; w * h];
    solver.solve(clues, w, h, &mut matrix);
    let mut unknown = matrix.iter().filter(|&&m| m == UNKNOWN).count();

    let mut from = 0;
    while unknown > 0 {
        while matrix[from] != UNKNOWN {
            from += 1;
        }
        let (mut best, mut best_learnt) = (from, 0);
        let mut tried = 0;
        for sq in from..w * h {
            if matrix[sq] != UNKNOWN {
                continue;
            }
            solver.line.log.clear();
            solver.tell(&mut matrix, w, sq, truth(sq));
            solver.run(clues, w, h, &mut matrix);
            if solver.line.log.len() > best_learnt {
                (best, best_learnt) = (sq, solver.line.log.len());
            }
            // And back to where we were.
            matrix[sq] = UNKNOWN;
            for &learnt in &solver.line.log {
                matrix[learnt] = UNKNOWN;
            }
            tried += 1;
            if tried == CANDIDATES {
                break;
            }
        }

        given[best] = true;
        solver.line.log.clear();
        solver.tell(&mut matrix, w, best, truth(best));
        solver.run(clues, w, h, &mut matrix);
        unknown -= 1 + solver.line.log.len();
    }
    given
}

// ----------------------------------------------------------------------
// Mistakes shown during play.

/// Whether what is filled in of line `i` (columns first, then rows)
/// cannot be right: some run of black, closed at both ends, that has no
/// place among the clues.
fn check_errors(state: &State, i: usize) -> bool {
    let c = &*state.common;
    let data = c.clues.line(i);
    let (start, step, len) = if i < c.w { (i, c.w, c.h) } else { ((i - c.w) * c.w, 1, c.w) };

    // The clues, with a zero imagined at each end.
    let clue = |k: i32| if k < 0 || k >= data.len() as i32 { 0 } else { data[k as usize] };
    // Where in the clues the next run must be found, and how many of the
    // runs just before it were found one after another with nothing
    // unknown between. (The zero before the first counts as found.)
    let mut rowpos = 0i32;
    let mut ncontig = 1i32;
    let found_run = |r: i32, rowpos: &mut i32, ncontig: &mut i32| -> bool {
        for newpos in *rowpos..=data.len() as i32 {
            if clue(newpos) != r {
                continue;
            }
            if (1..=*ncontig).any(|k| clue(newpos - k) != clue(*rowpos - k)) {
                continue;
            }
            *rowpos = newpos + 1;
            *ncontig += 1;
            return true;
        }
        false
    };

    let mut runlen = -1;
    // One square of white is imagined before the line and one after.
    for j in -1..=len as i32 {
        let val = if j < 0 || j == len as i32 { GRID_EMPTY } else { state.grid[start + j as usize * step] };
        match val {
            GRID_UNKNOWN => {
                runlen = -1;
                ncontig = 0;
            }
            GRID_FULL => {
                if runlen >= 0 {
                    runlen += 1;
                }
            }
            _ => {
                if runlen > 0 && !found_run(runlen, &mut rowpos, &mut ncontig) {
                    return true;
                }
                runlen = 0;
            }
        }
    }

    // The end of the line is the zero after the last clue, which follows
    // straight on from the last run only if nothing unknown came between.
    !found_run(0, &mut rowpos, &mut ncontig)
}

/// Whether every line of the grid has exactly the runs its clues give.
fn is_complete(c: &Common, grid: &[u8]) -> bool {
    let mut found = Vec::new();
    for i in 0..c.w + c.h {
        found.clear();
        let finished = if i < c.w {
            runs(&mut found, grid, i, c.h, c.w)
        } else {
            runs(&mut found, grid, (i - c.w) * c.w, c.w, 1)
        };
        if !finished || found != c.clues.line(i) {
            return false;
        }
    }
    true
}

/// Adds to a description the part that says which squares are given: a
/// letter for each, counting the squares not given since the last (or `z`
/// for 25 of those and none given after), capital if the square is black;
/// then one more for any squares left over.
fn encode_given(desc: &mut String, grid: &[u8], given: &[bool]) {
    desc.push(',');
    let mut run = 0u8;
    for (i, &is_given) in given.iter().enumerate() {
        if is_given {
            desc.push((run + if grid[i] == GRID_FULL { b'A' } else { b'a' }) as char);
            run = 0;
        } else {
            run += 1;
            if run == 25 {
                desc.push('z');
                run = 0;
            }
        }
    }
    if run > 0 {
        desc.push((run + b'a') as char);
    }
}

/// The move that sets a rectangle of squares.
fn rectangle_move(to: u8, x: i32, y: i32, w: i32, h: i32) -> Move {
    let letter = match to {
        GRID_FULL => 'F',
        GRID_EMPTY => 'E',
        _ => 'U',
    };
    Move::Make(format!("{letter}{x},{y},{w},{h}"))
}

/// The character at `pos` of a description, as the C sees it: a NUL at
/// the end.
fn at(desc: &[u8], pos: usize) -> u8 {
    desc.get(pos).copied().unwrap_or(0)
}

pub struct Pattern;

impl Game for Pattern {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Pattern";
    const WINHELP_TOPIC: &'static CStr = c"games.pattern";
    const HTMLHELP_TOPIC: &'static CStr = c"pattern";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 24;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 15, h: 15 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{}", p.w, p.h), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = match string[digits(string)..].strip_prefix(b"x") {
            Some(height) => atoi(height),
            None => params.w,
        };
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        format!("{}x{}", params.w, params.h)
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w <= 0 || params.h <= 0 {
            return Some(c"Width and height must both be greater than zero");
        }
        if params.w > i32::MAX - 1 || params.h > i32::MAX - 1 || params.w > i32::MAX / params.h {
            return Some(c"Puzzle must not be unreasonably large");
        }
        if params.w * params.h < 2 {
            return Some(c"Grid must contain at least two squares");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w as usize, params.h as usize);
        let tries = (!original_generators()).then(|| (SQUARES_TRIED / (w * h)).max(1));
        let (grid, given) = generate_soluble(rs, w, h, tries);

        // The finished picture goes with the game, for Solve.
        let mut aux = String::with_capacity(w * h + 1);
        aux.push('S');
        aux.extend(grid.iter().map(|&g| if g != GRID_EMPTY { '1' } else { '0' }));

        let clues = Clues::of_grid(&grid, w, h);
        let mut desc = String::new();
        for i in 0..w + h {
            if i > 0 {
                desc.push('/');
            }
            for (j, n) in clues.line(i).iter().enumerate() {
                if j > 0 {
                    desc.push('.');
                }
                let _ = write!(desc, "{n}");
            }
        }
        if let Some(given) = given {
            encode_given(&mut desc, &grid, &given);
        }
        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let (w, h) = (params.w, params.h);
        let mut pos = 0;
        for i in 0..w + h {
            let mut rowspace = if i < w { h + 1 } else { w + 1 };
            if at(desc, pos).is_ascii_digit() {
                loop {
                    let n = atoi(&desc[pos.min(desc.len())..]);
                    pos += digits(&desc[pos.min(desc.len())..]);
                    if n <= 0 {
                        return Some(c"all clues must be positive");
                    }
                    if n > i32::MAX - 1 {
                        return Some(c"at least one clue is grossly excessive");
                    }
                    rowspace -= n + 1;
                    if rowspace < 0 {
                        return Some(if i < w {
                            c"at least one column contains more numbers than will fit"
                        } else {
                            c"at least one row contains more numbers than will fit"
                        });
                    }
                    pos += 1;
                    if at(desc, pos - 1) != b'.' {
                        break;
                    }
                }
            } else {
                pos += 1; // expect a slash immediately
            }

            match at(desc, pos - 1) {
                b'/' => {
                    if i + 1 == w + h {
                        return Some(c"too many row/column specifications");
                    }
                }
                0 | b',' => {
                    if i + 1 < w + h {
                        return Some(c"too few row/column specifications");
                    }
                }
                _ => return Some(c"unrecognised character in game specification"),
            }
        }

        if at(desc, pos - 1) == b',' {
            // Squares given: a letter for each, capital for black, saying
            // how many squares not given come before it.
            let area = w as i64 * h as i64;
            let mut i = 0i64;
            while i < area {
                let c = at(desc, pos);
                pos += 1;
                if c.is_ascii_alphabetic() {
                    let len = (c.to_ascii_lowercase() - b'a') as i64;
                    i += len;
                    if len < 25 && i < area {
                        i += 1;
                    }
                    if i > area {
                        return Some(c"too much data in clue-squares section");
                    }
                } else if c == 0 {
                    return Some(c"too little data in clue-squares section");
                } else {
                    return Some(c"unrecognised character in clue-squares section");
                }
            }
            if at(desc, pos) != 0 {
                return Some(c"too much data in clue-squares section");
            }
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w as usize, params.h as usize);
        let mut clues = Clues::new();
        let mut pos = 0;
        for _ in 0..w + h {
            if at(desc, pos).is_ascii_digit() {
                loop {
                    clues.data.push(atoi(&desc[pos..]));
                    pos += digits(&desc[pos..]);
                    pos += 1;
                    if at(desc, pos - 1) != b'.' {
                        break;
                    }
                }
            } else {
                pos += 1;
            }
            clues.end_line();
        }

        // Large numbers, unless some column has one of two digits or some
        // row has more than fit beside the grid.
        let mut small_font = (0..w).any(|i| clues.line(i).iter().any(|&n| n >= 10));
        small_font |= (w..w + h).any(|i| clues.line(i).len() as i32 * 3 - 2 > tlborder(params.w) * 2);

        let mut grid = vec![GRID_UNKNOWN; w * h];
        let mut immutable = vec![false; w * h];
        if at(desc, pos - 1) == b',' {
            let mut i = 0;
            while i < w * h {
                let c = at(desc, pos);
                pos += 1;
                if !c.is_ascii_alphabetic() {
                    break;
                }
                let len = (c.to_ascii_lowercase() - b'a') as usize;
                i += len;
                if len < 25 && i < w * h {
                    grid[i] = if c.is_ascii_uppercase() { GRID_FULL } else { GRID_EMPTY };
                    immutable[i] = true;
                    i += 1;
                }
            }
        }

        State {
            common: Rc::new(Common { w, h, clues, immutable, small_font }),
            grid,
            completed: false,
            cheated: false,
        }
    }

    fn solve(orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        // The picture the puzzle was made from, if we were told it.
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }

        let c = &*orig.common;
        let mut matrix: Vec<u8> = (0..c.w * c.h)
            .map(|i| match (c.immutable[i], orig.grid[i]) {
                (true, GRID_FULL) => BLOCK,
                (true, _) => DOT,
                (false, _) => UNKNOWN,
            })
            .collect();
        if !Solver::new(c.w, c.h).solve(&c.clues, c.w, c.h, &mut matrix) {
            return Err(c"Solving algorithm cannot complete this puzzle");
        }

        let mut ret = String::with_capacity(c.w * c.h + 1);
        ret.push('S');
        ret.extend(matrix.iter().map(|&m| if m == BLOCK { '1' } else { '0' }));
        Ok(ret)
    }

    fn text_format(state: &State) -> String {
        let c = &*state.common;
        let (w, h) = (c.w, c.h);
        let ch = 2;

        // Room above for the longest column of clues, and squares wide
        // enough for the greatest of them.
        let mut top_gap = 0;
        let (mut cw, mut limit) = (1, 1);
        for i in 0..w {
            top_gap = top_gap.max(c.clues.line(i).len());
            for &n in c.clues.line(i) {
                while n >= limit {
                    cw += 1;
                    limit *= 10;
                }
            }
        }
        // Room at the left for the longest row of clues written out.
        let row_text = |i: usize| {
            let mut text = String::new();
            for (j, n) in c.clues.line(w + i).iter().enumerate() {
                let _ = write!(text, "{}{n}", if j > 0 { " " } else { "" });
            }
            text
        };
        let left_gap = (0..h).map(|i| row_text(i).len()).max().unwrap_or(0);

        let cw = cw.max(3);
        let gw = w * cw + 2;
        let gh = h * ch + 1;
        let lw = gw + left_gap;
        let lh = gh + top_gap;
        let topleft = lw * top_gap + left_gap;

        let mut board = vec![b' '; lw * lh];
        for i in 0..lh {
            board[lw - 1 + i * lw] = b'\n';
            if i >= top_gap {
                board[lw - 2 + i * lw] = if (i - top_gap) % ch != 0 { b'|' } else { b'+' };
            }
        }
        for i in 0..w {
            let line = c.clues.line(i);
            for (j, n) in line.iter().enumerate() {
                let cell = topleft + i * cw + 1 - lw * (line.len() - j);
                let text = format!("{n:>width$}", width = cw - 1);
                board[cell..cell + text.len()].copy_from_slice(text.as_bytes());
            }
        }
        for i in 0..h {
            let text = row_text(i);
            let end = topleft + (i * ch + 1) * lw;
            board[end - text.len()..end].copy_from_slice(text.as_bytes());
        }
        for i in 0..h {
            for j in 0..w {
                let cell = topleft + j * cw + i * ch * lw;
                board[cell] = b'+';
                board[cell + 1..cell + cw].fill(b'-');
                board[cell + lw] = b'|';
                match state.grid[i * w + j] {
                    GRID_UNKNOWN => {}
                    g => board[cell + lw + 1..cell + lw + cw].fill(if g == GRID_FULL { b'#' } else { b'.' }),
                }
            }
        }
        board.copy_within(topleft..topleft + gw - 1, topleft + h * ch * lw);
        String::from_utf8(board).unwrap()
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            dragging: false,
            drag_start_x: 0,
            drag_start_y: 0,
            drag_end_x: 0,
            drag_end_y: 0,
            drag: 0,
            release: 0,
            state: GRID_UNKNOWN,
            cur_x: 0,
            cur_y: 0,
            cur_visible: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button != ffi::CURSOR_SELECT && button != ffi::CURSOR_SELECT2 {
            return c"";
        }
        if !ui.cur_visible {
            return c"";
        }
        let first = button == ffi::CURSOR_SELECT;
        match state.grid[ui.cur_y as usize * state.common.w + ui.cur_x as usize] {
            GRID_UNKNOWN if first => c"Black",
            GRID_UNKNOWN => c"White",
            GRID_FULL if first => c"White",
            GRID_FULL => c"Grey",
            _ if first => c"Grey",
            _ => c"Black",
        }
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let c = &*state.common;
        let (w, h) = (c.w as i32, c.h as i32);
        let at = |x: i32, y: i32| (y * w + x) as usize;
        let control = button & ffi::MOD_CTRL != 0;
        let shift = button & ffi::MOD_SHFT != 0;
        let button = button & !ffi::MOD_MASK;

        let ts = ds.map_or(0, |ds| ds.tilesize);
        let (mut x, mut y) = if ts > 0 { (from_coord(ts, w, x), from_coord(ts, h, y)) } else { (-1, -1) };

        if x >= 0
            && x < w
            && y >= 0
            && y < h
            && matches!(button, ffi::LEFT_BUTTON | ffi::RIGHT_BUTTON | ffi::MIDDLE_BUTTON)
        {
            // With a finger there is one button to speak of, so each
            // press moves the square on to its next colour, and a drag
            // gives that colour to the rest.
            let curr = state.grid[at(x, y)];
            ui.dragging = true;
            if button == ffi::LEFT_BUTTON {
                ui.drag = ffi::LEFT_DRAG;
                ui.release = ffi::LEFT_RELEASE;
                ui.state = (curr + 2) % 3; // black, white, unknown
            } else if button == ffi::RIGHT_BUTTON {
                ui.drag = ffi::RIGHT_DRAG;
                ui.release = ffi::RIGHT_RELEASE;
                ui.state = (curr + 1) % 3; // white, black, unknown
            } else {
                ui.drag = ffi::MIDDLE_DRAG;
                ui.release = ffi::MIDDLE_RELEASE;
                ui.state = GRID_UNKNOWN;
            }
            ui.drag_start_x = x;
            ui.drag_end_x = x;
            ui.drag_start_y = y;
            ui.drag_end_y = y;
            ui.cur_visible = false;
            return Move::UiUpdate;
        }

        if ui.dragging && button == ui.drag {
            // Black and white are drawn in straight lines; only clearing
            // takes a whole rectangle.
            if ui.state != GRID_UNKNOWN {
                if (x - ui.drag_start_x).abs() > (y - ui.drag_start_y).abs() {
                    y = ui.drag_start_y;
                } else {
                    x = ui.drag_start_x;
                }
            }
            ui.drag_end_x = x.max(0).min(w - 1);
            ui.drag_end_y = y.max(0).min(h - 1);
            return Move::UiUpdate;
        }

        if ui.dragging && button == ui.release {
            let x1 = ui.drag_start_x.min(ui.drag_end_x);
            let x2 = ui.drag_start_x.max(ui.drag_end_x);
            let y1 = ui.drag_start_y.min(ui.drag_end_y);
            let y2 = ui.drag_start_y.max(ui.drag_end_y);
            let move_needed = (y1..=y2)
                .any(|yy| (x1..=x2).any(|xx| !c.immutable[at(xx, yy)] && state.grid[at(xx, yy)] != ui.state));
            ui.dragging = false;
            return if move_needed {
                rectangle_move(ui.state, x1, y1, x2 - x1 + 1, y2 - y1 + 1)
            } else {
                Move::UiUpdate
            };
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let (ox, oy) = (ui.cur_x, ui.cur_y);
            let ret =
                move_cursor(button, &mut ui.cur_x, &mut ui.cur_y, w, h, false, Some(&mut ui.cur_visible));
            if !control && !shift {
                return ret;
            }
            // With Ctrl or Shift held the cursor paints as it goes.
            let newstate = match (control, shift) {
                (true, true) => GRID_UNKNOWN,
                (true, false) => GRID_FULL,
                _ => GRID_EMPTY,
            };
            if state.grid[at(ox, oy)] == newstate && state.grid[at(ui.cur_x, ui.cur_y)] == newstate {
                return ret;
            }
            return rectangle_move(
                newstate,
                ox.min(ui.cur_x),
                oy.min(ui.cur_y),
                (ox - ui.cur_x).abs() + 1,
                (oy - ui.cur_y).abs() + 1,
            );
        }

        if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            let curr = state.grid[at(ui.cur_x, ui.cur_y)];
            let newstate = if button == ffi::CURSOR_SELECT2 {
                match curr {
                    GRID_UNKNOWN => GRID_EMPTY,
                    GRID_EMPTY => GRID_FULL,
                    _ => GRID_UNKNOWN,
                }
            } else {
                match curr {
                    GRID_UNKNOWN => GRID_FULL,
                    GRID_FULL => GRID_EMPTY,
                    _ => GRID_UNKNOWN,
                }
            };
            return rectangle_move(newstate, ui.cur_x, ui.cur_y, 1, 1);
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let c = &*state.common;
        let (w, h) = (c.w, c.h);
        let letter = *mv.first()?;

        if letter == b'S' && mv.len() == w * h + 1 {
            let mut ret = state.clone();
            for (square, &m) in ret.grid.iter_mut().zip(&mv[1..]) {
                *square = if m == b'1' { GRID_FULL } else { GRID_EMPTY };
            }
            ret.completed = true;
            ret.cheated = true;
            return Some(ret);
        }

        let val = match letter {
            b'F' => GRID_FULL,
            b'E' => GRID_EMPTY,
            b'U' => GRID_UNKNOWN,
            _ => return None,
        };
        let (x1, rest) = scan_int(&mv[1..])?;
        let (y1, rest) = scan_int(rest.strip_prefix(b",")?)?;
        let (x2, rest) = scan_int(rest.strip_prefix(b",")?)?;
        let (y2, _) = scan_int(rest.strip_prefix(b",")?)?;
        if x1 < 0 || x2 < 0 || x1 as i64 + x2 as i64 > w as i64 {
            return None;
        }
        if y1 < 0 || y2 < 0 || y1 as i64 + y2 as i64 > h as i64 {
            return None;
        }

        let mut ret = state.clone();
        for yy in y1 as usize..(y1 + y2) as usize {
            for xx in x1 as usize..(x1 + x2) as usize {
                if !c.immutable[yy * w + xx] {
                    ret.grid[yy * w + xx] = val;
                }
            }
        }
        // Once finished, always finished.
        if !ret.completed {
            ret.completed = is_complete(c, &ret.grid);
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (size(tilesize, params.w), size(tilesize, params.h))
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let mut set = |c: i32, rgb: [f32; 3]| ret[c as usize * 3..][..3].copy_from_slice(&rgb);
        set(COL_BACKGROUND, fe.default_colour());
        set(COL_GRID, [0.3; 3]);
        set(COL_UNKNOWN, [0.5; 3]);
        set(COL_TEXT, [0.0; 3]);
        set(COL_FULL, [0.0; 3]);
        set(COL_EMPTY, [1.0; 3]);
        set(COL_CURSOR_GUIDE, [0.5; 3]);
        set(COL_CURSOR, [1.0, 0.25, 0.25]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let c = &*state.common;
        DrawState {
            started: false,
            w: c.w as i32,
            h: c.h as i32,
            tilesize: 0, // not decided yet
            visible: vec![255; c.w * c.h],
            numcolours: vec![255; c.w + c.h],
            cur_x: 0,
            cur_y: 0,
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
        let c = &*state.common;
        let ts = ds.tilesize;

        if !ds.started {
            // The outline of the grid.
            dr.rect(
                to_coord(ts, ds.w, 0) - 1,
                to_coord(ts, ds.h, 0) - 1,
                ds.w * ts + 3,
                ds.h * ts + 3,
                COL_GRID,
            );
            ds.started = true;
            dr.update(0, 0, size(ts, ds.w), size(ts, ds.h));
        }

        let (x1, x2, y1, y2) = if ui.dragging {
            (
                ui.drag_start_x.min(ui.drag_end_x),
                ui.drag_start_x.max(ui.drag_end_x),
                ui.drag_start_y.min(ui.drag_end_y),
                ui.drag_start_y.max(ui.drag_end_y),
            )
        } else {
            (-1, -1, -1, -1)
        };
        let (cx, cy) = if ui.cur_visible { (ui.cur_x, ui.cur_y) } else { (-1, -1) };
        let cmoved = cx != ds.cur_x || cy != ds.cur_y;
        // The finished picture flashes to its negative and back.
        let inverted =
            flash_time > 0.0 && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0);

        for i in 0..ds.h {
            for j in 0..ds.w {
                let sq = (i * ds.w + j) as usize;
                let mut val = if ui.dragging && x1 <= j && j <= x2 && y1 <= i && i <= y2 && !c.immutable[sq] {
                    ui.state
                } else {
                    state.grid[sq]
                };
                // The squares the cursor has left and come to are drawn
                // again.
                let cc = cmoved && ((j == cx && i == cy) || (j == ds.cur_x && i == ds.cur_y));
                if inverted && val != GRID_UNKNOWN {
                    val ^= GRID_FULL ^ GRID_EMPTY;
                }
                if ds.visible[sq] != val || cc {
                    grid_square(dr, ds, i, j, val, j == cx && i == cy);
                    ds.visible[sq] = val;
                }
            }
        }
        ds.cur_x = cx;
        ds.cur_y = cy;

        for i in 0..c.w + c.h {
            let mut colour = if check_errors(state, i) { COL_ERROR } else { COL_TEXT };
            if colour == COL_TEXT && ((cx >= 0 && i as i32 == cx) || (cy >= 0 && i as i32 == cy + ds.w)) {
                colour = COL_CURSOR_GUIDE;
            }
            if ds.numcolours[i] as i32 != colour {
                draw_numbers(dr, ds, state, i, colour);
                ds.numcolours[i] = colour as u8;
            }
        }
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
        let ts = ds.tilesize;
        ui.cur_visible.then(|| (to_coord(ts, ds.w, ui.cur_x), to_coord(ts, ds.h, ui.cur_y), ts, ts))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

fn grid_square(dr: &mut Drawing, ds: &DrawState, y: i32, x: i32, val: u8, cur: bool) {
    let ts = ds.tilesize;
    let (px, py) = (to_coord(ts, ds.w, x), to_coord(ts, ds.h, y));
    dr.rect(px, py, ts, ts, COL_GRID);

    // Every fifth line of the grid is thicker.
    let xl = (x % 5 == 0) as i32;
    let yt = (y % 5 == 0) as i32;
    let xr = (x % 5 == 4 || x == ds.w - 1) as i32;
    let yb = (y % 5 == 4 || y == ds.h - 1) as i32;

    let (dx, dy) = (px + 1 + xl, py + 1 + yt);
    let (dw, dh) = (ts - xl - xr - 1, ts - yt - yb - 1);
    let colour = match val {
        GRID_FULL => COL_FULL,
        GRID_EMPTY => COL_EMPTY,
        _ => COL_UNKNOWN,
    };
    dr.rect(dx, dy, dw, dh, colour);
    if cur {
        dr.rect_outline(dx, dy, dw, dh, COL_CURSOR);
        dr.rect_outline(dx + 1, dy + 1, dw - 2, dh - 2, COL_CURSOR);
    }
    dr.update(px, py, ts, ts);
}

/// Draws the clues of one column or row afresh.
fn draw_numbers(dr: &mut Drawing, ds: &DrawState, state: &State, i: usize, colour: i32) {
    let c = &*state.common;
    let (w, h) = (c.w as i32, c.h as i32);
    let ts = ds.tilesize;
    let data = c.clues.line(i);
    let rowlen = data.len() as i32;
    let column = i < c.w;

    let (rx, ry, rw, rh) = if column {
        (to_coord(ts, w, i as i32), 0, ts, border(ts) + tlborder(h) * ts)
    } else {
        (0, to_coord(ts, h, (i - c.w) as i32), border(ts) + tlborder(w) * ts, ts)
    };

    dr.clip(rx, ry, rw, rh);
    dr.rect(rx, ry, rw, rh, COL_BACKGROUND);

    let fontsize = ((ts as f32 + 0.5) / if c.small_font { 1.8f32 } else { 1.2f32 }) as i32;
    let align = ffi::ALIGN_VCENTRE;

    if column {
        // Spread down the space above the grid, closing up if there are
        // more than fit a square apiece.
        let nfit = rowlen.max(tlborder(h)) - 1;
        for (j, n) in data.iter().enumerate() {
            let mut y = border(ts) + ts * (tlborder(h) - 1);
            y -= ((rowlen - j as i32 - 1) * ts) * (tlborder(h) - 1) / nfit;
            dr.text(
                rx + ts / 2,
                y + ts / 2,
                ffi::FONT_VARIABLE,
                fontsize,
                ffi::ALIGN_HCENTRE | align,
                colour,
                &format!("{n}"),
            );
        }
    } else {
        // All on one line; squashed up a bit if there are lots.
        let spaces = if rowlen > tlborder(w) { " " } else { "  " };
        let mut text = String::new();
        for (j, n) in data.iter().enumerate() {
            let _ = write!(text, "{}{n}", if j > 0 { spaces } else { "" });
        }
        let x = border(ts) + ts * (tlborder(w) - 1);
        dr.text(x + ts, ry + ts / 2, ffi::FONT_VARIABLE, fontsize, ffi::ALIGN_HRIGHT | align, colour, &text);
    }

    dr.unclip();
    dr.update(rx, ry, rw, rh);
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, three_way};
    let c = &*state.common;
    let (w, h) = (c.w as i32, c.h as i32);
    let ts = ds.tilesize;
    board.grid(h, w);
    for y in 0..h {
        for x in 0..w {
            let i = (y * w + x) as usize;
            let v = state.grid[i];
            let colour = match v {
                GRID_FULL => "black",
                GRID_EMPTY => "white",
                _ => "unknown",
            };
            let given = c.immutable[i];
            let text = if given { format!("given {colour}") } else { String::from(colour) };
            let item = board.square(y, x, (to_coord(ts, w, x), to_coord(ts, h, y)), ts, text);
            if given {
                continue;
            }
            // The left button goes from unknown to black to white and
            // round again, the right button the other way, and the
            // middle one straight to unknown.
            match v {
                GRID_FULL => three_way(item, 1, "black", "white", false),
                GRID_EMPTY => three_way(item, 2, "black", "white", false),
                _ => three_way(item, 0, "black", "white", false),
            }
            if v != GRID_UNKNOWN {
                let middle = item.middle();
                item.actions.retain(|a| a.name != "Unmark");
                item.action("Unmark", click(middle, ffi::MIDDLE_BUTTON).to_vec());
            }
        }
    }
    // The runs of black in each column, then in each row.
    for i in 0..(w + h) as usize {
        let runs: Vec<String> = c.clues.line(i).iter().map(|n| format!("{n}")).collect();
        let runs = if runs.is_empty() { String::from("none") } else { runs.join(" ") };
        let (rect, text) = if i < c.w {
            let rect = (to_coord(ts, w, i as i32), 0, ts, border(ts) + tlborder(h) * ts);
            (rect, format!("column {}, runs of {runs}", i + 1))
        } else {
            let row = (i - c.w) as i32;
            let rect = (0, to_coord(ts, h, row), border(ts) + tlborder(w) * ts, ts);
            (rect, format!("row {}, runs of {runs}", row + 1))
        };
        board.heading(w * h + i as i32, rect, text);
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Pattern", State, DrawState, Ui, describe);

crate::export_game!(pattern, Pattern);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_pattern: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_pattern) }
    }

    fn params(text: &str) -> Params {
        let mut p = Pattern::default_params();
        Pattern::decode_params(&mut p, text.as_bytes());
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

    /// A description and the picture behind it, as the C makes them.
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
        assert_eq!(Pattern::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Pattern::new_desc(&p, &mut rs, false);
        assert_eq!(Pattern::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
    }

    fn c_validate_params(text: &str, full: bool) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let err = c().0.validate_params.unwrap()(p, full);
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    fn c_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let err = c().0.validate_desc.unwrap()(p, desc.as_ptr());
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    fn rust_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        Pattern::validate_desc(&params(text), desc).map(|e| e.to_str().unwrap().into())
    }

    /// Two sessions, C and Rust, on a description written by hand.
    fn sessions_with_desc(p: &str, desc: &str) -> (Session, Session) {
        let make = |game: &'static GameTable| {
            // Started on a small board, as making a large one the C's
            // way can take for ever.
            let mut s = Session::new(game, Some("2x2"), "handwritten");
            let save = String::from_utf8(s.save()).unwrap();
            let mut edited = String::new();
            for line in save.lines() {
                if line.starts_with("DESC ") {
                    edited.push_str(&format!("DESC    :{}:{desc}\n", desc.len()));
                } else if line.starts_with("PARAMS ") || line.starts_with("CPARAMS ") {
                    edited.push_str(&format!("{}:{}:{p}\n", &line[..8], p.len()));
                } else if !line.starts_with("AUXINFO ") {
                    edited.push_str(line);
                    edited.push('\n');
                }
            }
            s.load(edited.as_bytes()).unwrap_or_else(|e| panic!("{p}:{desc}: {e}"));
            s
        };
        (make(c()), make(&pattern))
    }

    fn game_of(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Pattern::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Pattern::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Pattern::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("{mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            Move::Unused => panic!("unused"),
            Move::NoEffect => panic!("no effect"),
            Move::UiUpdate => panic!("only the display changed"),
        }
    }

    // ---- Against the C ----

    #[test]
    fn matches_c_on_presets() {
        for (p, seeds) in
            [(None, 3), (Some("10x10"), 3), (Some("20x20"), 2), (Some("25x25"), 1), (Some("30x30"), 1)]
        {
            for seed in 0..seeds {
                compare(c(), &pattern, p, &format!("seed{seed}"), seed, 250, "");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in [
            "1x2", "2x1", "1x3", "3x1", "2x2", "2x3", "3x2", "3x3", "1x8", "9x1", "2x9", "8x2", "4x4", "5x5",
            "5x8", "12x7", "7x13", "6x18", "17x17",
        ] {
            for seed in 0..2 {
                compare(c(), &pattern, Some(p), &format!("other{seed}"), seed, 200, "");
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("1x2", 6),
            ("2x1", 6),
            ("1x5", 10),
            ("7x1", 10),
            ("2x2", 20),
            ("2x3", 20),
            ("3x2", 20),
            ("3x3", 40),
            ("4x4", 40),
            ("5x5", 40),
            ("5x4", 30),
            ("2x11", 10),
            ("11x2", 10),
            ("7x7", 30),
            ("10x10", 30),
            ("9x14", 10),
            ("15x15", 20),
            ("20x20", 10),
            ("25x25", 4),
            ("30x30", 3),
            ("40x12", 3),
            ("6x45", 3),
            ("40x40", 1),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                let made = with_original_generators(true, || rust_desc(p, &seed));
                assert_eq!(made, c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "0",
            "1",
            "2",
            "0x5",
            "5x0",
            "1x1",
            "1x2",
            "2x1",
            "-3x4",
            "4x-3",
            "x",
            "x7",
            "7x",
            "",
            "15",
            "15x",
            "10x20",
            "46340x46341",
            "46341x46341",
            "65536x65536",
            "2147483647x1",
            "1x2147483647",
            "2147483647x2147483647",
            "1000x1000",
            "3x3junk",
        ] {
            for full in [false, true] {
                let rust = Pattern::validate_params(&params(p), full).map(|e| e.to_str().unwrap().into());
                assert_eq!(rust, c_validate_params(p, full), "{p}");
            }
            let (c_encoded, c_config): (String, Vec<String>) = with_c_params(p, |cp| unsafe {
                let g = &c().0;
                let e = g.encode_params.unwrap()(cp, true);
                let encoded = CStr::from_ptr(e).to_str().unwrap().into();
                free(e as *mut c_void);
                let cfg = g.configure.unwrap()(cp);
                let values = (0..2)
                    .map(|i| CStr::from_ptr((*cfg.add(i)).u.string.sval).to_str().unwrap().into())
                    .collect();
                (encoded, values)
            });
            assert_eq!(Pattern::encode_params(&params(p), true), c_encoded, "{p}");
            let config: Vec<String> = Pattern::configure(&params(p))
                .into_iter()
                .map(|item| match item {
                    ConfigItem::String { value, .. } => value,
                    _ => panic!("not a string"),
                })
                .collect();
            assert_eq!(config, c_config, "{p}");
        }
    }

    /// Descriptions for a board three wide and two high, right and wrong.
    const DESCS_3X2: &[&str] = &[
        "",
        "/",
        "///",
        "////",
        "/////",
        "1/1/1/1/1",
        "2/2/2/3/3",
        "1/1/1/1.1/1.1",
        "3/1/1/1/1",
        "1.1/1/1/1/1",
        "1/1/1/4/1",
        "1/1/1/1.1.1/1",
        "1/1/1/2.1/1",
        "1/1/1/1/1.2",
        "0/1/1/1/1",
        "1/1/1/1/0",
        "1/1/00/1/1",
        "1/1/01/1/1",
        "1..1/1/1/1/1",
        "1./1/1/1/1",
        ".1/1/1/1/1",
        "1.a/1/1/1/1",
        "x/1/1/1/1",
        "1/1/1/1/1/",
        "1/1/1/1/1/1",
        "1/1/1/1",
        "1/1/1/1/",
        "1/1/1/1/1x",
        "1/1/1/1/1 ",
        "1/1/1/1/-1",
        "1/1/1/+1/1",
        "2147483647/1/1/1/1",
        "2147483646/1/1/1/1",
        "1/1/1/1/1,",
        "1/1/1/1/1,a",
        "1/1/1/1/1,f",
        "1/1/1/1/1,F",
        "1/1/1/1/1,g",
        "1/1/1/1/1,G",
        "1/1/1/1/1,h",
        "1/1/1/1/1,z",
        "1/1/1/1/1,aaaaaa",
        "1/1/1/1/1,AaAaAa",
        "1/1/1/1/1,aaaaaaa",
        "1/1/1/1/1,cb",
        "1/1/1/1/1,cc",
        "1/1/1/1/1,cd",
        "1/1/1/1/1,c1",
        "1/1/1/1/1,c/",
        "1/1/1/1/1,eA",
        "1/1/1/1/1,ea",
        "1/1/1/1/1,eb",
        "1/1/1/1/1,fa",
        "1/1/1,f",
        "1/1/1/1/1/,f",
        ",f",
        "////,f",
        "////,Aaaaaa",
    ];

    #[test]
    fn validate_desc_matches_c() {
        for desc in DESCS_3X2 {
            assert_eq!(
                rust_validate_desc("3x2", desc.as_bytes()),
                c_validate_desc("3x2", desc.as_bytes()),
                "{desc:?}"
            );
        }
        // Twenty-five squares not given in a row are a `z`, which gives
        // none after them.
        for desc in [",ze", ",zE", ",zf", ",zd", ",zg", ",yf", ",ye", ",zzz", ",z", ",yd", ",Yd", ",ZD"] {
            let desc = format!("{}{desc}", "/".repeat(30));
            assert_eq!(
                rust_validate_desc("30x1", desc.as_bytes()),
                c_validate_desc("30x1", desc.as_bytes()),
                "{desc:?}"
            );
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        let mut games: Vec<(&str, String)> = DESCS_3X2
            .iter()
            .filter(|d| rust_validate_desc("3x2", d.as_bytes()).is_none())
            .map(|d| ("3x2", d.to_string()))
            .collect();
        assert!(games.len() >= 12, "{}", games.len());
        for (p, desc) in [
            // Two answers, one, and none.
            ("2x2", "1/1/1/1"),
            ("2x2", "1/1/1/1,Ad"),
            ("2x2", "1/1/1/1,ad"),
            ("2x2", "1/1/1/1,cA"),
            ("2x2", "1/1/1/1,ca"),
            ("2x2", "2/2/1/1"),
            ("2x2", "2/2/2/2"),
            ("2x2", "///"),
            ("2x2", "///,AAAA"),
            // A picture of a plus sign, with and without squares given.
            ("5x5", "1/1/5/1/1/1/1/5/1/1"),
            ("5x5", "1/1/5/1/1/1/1/5/1/1,CECAAAACEc"),
            ("5x5", "1/1/5/1/1/1/1/5/1/1,mm"),
            ("5x5", "1/1/5/1/1/1/1/5/1/1,aaaaaaaaaaaaaaaaaaaaaaaaa"),
            // Clues of two digits, and more of them than fit the margin.
            ("12x3", "1/1/1/1/1/1/1/1/1/1/1/1/12/1.1.1.1.1.1/10"),
            ("3x12", "12/1.1.1.1.1.1/10/1/1/1/1/1/1/1/1/1/1/1/1"),
            ("1x4", "1.1/1//1/"),
            ("4x1", "1//1/1/1.1"),
        ] {
            games.push((p, desc.into()));
        }
        for (n, (p, desc)) in games.iter().enumerate() {
            let what = format!("{p}:{desc}");
            let (mut a, mut b) = sessions_with_desc(p, desc);
            assert_same(&what, &a.transcript(), &b.transcript());
            a.run(n as u32, 150, "");
            b.run(n as u32, 150, "");
            assert_same(&what, &a.transcript(), &b.transcript());
            a.solve();
            b.solve();
            assert_same(&what, &a.transcript(), &b.transcript());
            a.run(100 + n as u32, 40, "");
            b.run(100 + n as u32, 40, "");
            assert_same(&what, &a.transcript(), &b.transcript());

            // And solving from the start.
            let (mut a, mut b) = sessions_with_desc(p, desc);
            a.solve();
            b.solve();
            assert_same(&what, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn large_games_match_c_through_play_and_solving() {
        for (p, seed) in [("40x40", "big0"), ("50x35", "big1")] {
            let mut a = Session::new(c(), Some(p), seed);
            let mut b = Session::new(&pattern, Some(p), seed);
            a.run(7, 120, "");
            b.run(7, 120, "");
            a.solve();
            b.solve();
            assert_same(p, &a.transcript(), &b.transcript());
        }
    }

    // ---- The solver ----

    /// The C's `do_recurse`, as it is written: a trial row filled in
    /// square by square, and ORed whole into the result.
    #[allow(clippy::too_many_arguments)]
    fn plain_recurse(
        known: &[u8],
        deduced: &mut [u8],
        row: &mut [u8],
        done: &mut [(usize, usize)],
        ok: &mut [(usize, usize)],
        data: &[i32],
        freespace: i32,
        ndone: usize,
        lowest: usize,
    ) -> bool {
        let len = known.len();
        if ndone == data.len() {
            for i in lowest..len {
                if known[i] == BLOCK {
                    return false;
                }
                row[i] = DOT;
            }
            for i in 0..len {
                deduced[i] |= row[i];
            }
            return true;
        }
        let inside = |span: (usize, usize)| lowest >= span.0 && lowest <= span.1;
        if inside(done[ndone]) {
            if inside(ok[ndone]) {
                for i in 0..lowest {
                    deduced[i] |= row[i];
                }
            }
            return inside(ok[ndone]);
        }
        done[ndone].0 = done[ndone].0.min(lowest);
        done[ndone].1 = done[ndone].1.max(lowest);
        let d = data[ndone] as usize;
        let mut i = 0usize;
        while i as i32 <= freespace {
            let mut place = || {
                let mut j = lowest;
                for _ in 0..i {
                    if known[j] == BLOCK {
                        return None;
                    }
                    row[j] = DOT;
                    j += 1;
                }
                for _ in 0..d {
                    if known[j] == DOT {
                        return None;
                    }
                    row[j] = BLOCK;
                    j += 1;
                }
                if j < len {
                    if known[j] == BLOCK {
                        return None;
                    }
                    row[j] = DOT;
                    j += 1;
                }
                Some(j)
            };
            if let Some(j) = place() {
                if plain_recurse(known, deduced, row, done, ok, data, freespace - i as i32, ndone + 1, j) {
                    ok[ndone].0 = ok[ndone].0.min(lowest);
                    ok[ndone].1 = ok[ndone].1.max(lowest + i);
                    done[ndone].1 = done[ndone].1.max(lowest + i);
                }
            }
            i += 1;
        }
        inside(ok[ndone])
    }

    /// The C's `do_row`.
    fn plain_row(line: &mut [u8], data: &[i32], changed: &mut [u32]) -> bool {
        let len = line.len();
        let known = line.to_vec();
        let mut deduced = vec![0u8; len];
        let mut freespace = len as i32 + 1 - data.iter().map(|d| d + 1).sum::<i32>();
        freespace -= known.iter().rev().take_while(|&&k| k == DOT).count() as i32;
        if data.is_empty() {
            deduced.fill(DOT);
        } else if data.len() == 1 && data[0] == len as i32 {
            deduced.fill(BLOCK);
        } else {
            let mut done = vec![(len - 1, 0); data.len()];
            let mut ok = done.clone();
            plain_recurse(&known, &mut deduced, &mut vec![0; len], &mut done, &mut ok, data, freespace, 0, 0);
        }
        let mut any = false;
        for i in 0..len {
            if deduced[i] != 0 && deduced[i] != STILL_UNKNOWN && known[i] == UNKNOWN {
                line[i] = deduced[i];
                changed[i] += 1;
                any = true;
            }
        }
        any
    }

    #[test]
    fn lines_are_solved_as_the_c_solves_them() {
        let mut rs = RandomState::new(b"lines");
        let mut solver = LineSolver::new(40);
        let mut learnt = 0;
        for trial in 0..6000 {
            let len = 1 + rs.upto(40) as usize;
            // A line of runs and its clues or, now and then, some other
            // clues that fit a line as long.
            let density = 1 + rs.upto(9);
            let truth: Vec<u8> =
                (0..len).map(|_| if rs.upto(10) < density { GRID_FULL } else { GRID_EMPTY }).collect();
            let mut data = Vec::new();
            runs(&mut data, &truth, 0, len, 1);
            if rs.upto(8) == 0 {
                data.clear();
                let mut space = len as i32 + 1;
                loop {
                    let d = 1 + rs.upto(6) as i32;
                    if space < d + 1 || rs.upto(5) == 0 {
                        break;
                    }
                    data.push(d);
                    space -= d + 1;
                }
            }
            // Some of it known and, now and then, something false.
            let reveal = rs.upto(10);
            let mut line: Vec<u8> = truth
                .iter()
                .map(|&t| match (rs.upto(10) < reveal, t) {
                    (false, _) => UNKNOWN,
                    (true, GRID_FULL) => BLOCK,
                    (true, _) => DOT,
                })
                .collect();
            if rs.upto(6) == 0 {
                line[rs.upto(len as _) as usize] = 1 + rs.upto(2) as u8;
            }

            for round in 0..2 {
                let mut plain = line.clone();
                let mut plain_changed = vec![0u32; len];
                let plain_any = plain_row(&mut plain, &data, &mut plain_changed);
                let before = line.clone();
                let mut changed = vec![0u32; len];
                let any = solver.row(&mut line, 0, len, 1, &data, &mut changed);
                assert_eq!(
                    (any, &line, &changed),
                    (plain_any, &plain, &plain_changed),
                    "trial {trial} round {round}: {data:?} on {before:?}"
                );
                learnt += any as u32;
            }
        }
        assert!(learnt > 1000, "{learnt}");
    }

    #[test]
    fn a_line_is_filled_in_where_every_arrangement_agrees() {
        let solve = |text: &str, data: &[i32]| -> String {
            let mut line: Vec<u8> = text
                .bytes()
                .map(|c| match c {
                    b'#' => BLOCK,
                    b'.' => DOT,
                    _ => UNKNOWN,
                })
                .collect();
            let len = line.len();
            LineSolver::new(len).row(&mut line, 0, len, 1, data, &mut vec![0; len]);
            line.iter().map(|&m| ['?', '#', '.'][m as usize]).collect()
        };
        // No clues: all white. One clue the length of the line: all black.
        assert_eq!(solve("?????", &[]), ".....");
        assert_eq!(solve("?????", &[5]), "#####");
        // A run longer than half the line covers the middle.
        assert_eq!(solve("?????", &[3]), "??#??");
        assert_eq!(solve("?????", &[4]), "?###?");
        // Runs that fill the line with one gap each.
        assert_eq!(solve("?????", &[1, 3]), "#.###");
        assert_eq!(solve("??????", &[1, 3]), "???##?");
        // What is known pins the rest.
        assert_eq!(solve("#?????", &[1, 3]), "#.?##?");
        assert_eq!(solve("?????#", &[1, 3]), "??.###");
        assert_eq!(solve("??.???", &[2, 1]), "##.???");
        assert_eq!(solve("?#????", &[2]), "?#?...");
        assert_eq!(solve("????.", &[2]), "????.");
        assert_eq!(solve("???..", &[2]), "?#?..");
        // Clues that cannot fit what is known teach nothing.
        assert_eq!(solve("#.#.#", &[5]), "#.#.#");
        assert_eq!(solve("?#?#?", &[1]), "?#?#?");
    }

    #[test]
    fn the_solver_never_contradicts_the_picture() {
        let mut rs = RandomState::new(b"sound");
        for (w, h) in [(5, 5), (8, 3), (12, 12), (20, 9), (25, 25), (45, 45)] {
            let mut grid = vec![0u8; w * h];
            let mut solver = Solver::new(w, h);
            let (mut whole, mut partial) = (0, 0);
            for _ in 0..30 {
                generate(&mut rs, w, h, &mut grid);
                let clues = Clues::of_grid(&grid, w, h);
                let mut matrix = vec![UNKNOWN; w * h];
                let solved = solver.solve(&clues, w, h, &mut matrix);
                assert_eq!(solved, matrix.iter().all(|&m| m != UNKNOWN));
                for (i, &m) in matrix.iter().enumerate() {
                    assert!(m == UNKNOWN || (m == BLOCK) == (grid[i] == GRID_FULL), "{w}x{h} square {i}");
                }
                whole += solved as u32;
                partial += !solved as u32;
            }
            assert!(whole + partial == 30);
        }
    }

    #[test]
    fn generated_pictures_are_half_black_mixed_in_every_line_and_soluble() {
        for (p, seeds) in [("5x5", 10), ("7x4", 10), ("10x10", 10), ("15x15", 5), ("9x21", 3), ("30x30", 2)] {
            let par = params(p);
            let (w, h) = (par.w as usize, par.h as usize);
            for seed in 0..seeds {
                let (desc, aux) = rust_desc(p, &format!("made{seed}"));
                let picture = &aux.as_bytes()[1..];
                assert_eq!(aux.as_bytes()[0], b'S');
                assert_eq!(picture.len(), w * h);
                let black = picture.iter().filter(|&&c| c == b'1').count();
                assert!((w * h / 2..=w * h / 2 + 1).contains(&black), "{p} {seed}: {black}");
                for y in 0..h {
                    let row = &picture[y * w..(y + 1) * w];
                    assert!(row.contains(&b'0') && row.contains(&b'1'), "{p} {seed} row {y}");
                }
                for x in 0..w {
                    let mut column = (0..h).map(|y| picture[y * w + x]);
                    let first = column.next().unwrap();
                    assert!(column.any(|c| c != first), "{p} {seed} column {x}");
                }

                // Worked out from the clues alone, it is the same picture.
                let state = game_of(p, &desc);
                assert!(state.common.immutable.iter().all(|&i| !i));
                assert_eq!(Pattern::solve(&state, &state, None).unwrap(), aux);
                // And playing it in finishes the game.
                let end = played(&state, &aux);
                assert!(end.completed && end.cheated);
                assert!(is_complete(&end.common, &end.grid));
            }
        }
    }

    // ---- Descriptions ----

    #[test]
    fn a_description_is_the_clues_of_the_columns_then_the_rows() {
        //  .##
        //  #.#
        let grid = [0, 1, 1, 1, 0, 1];
        let clues = Clues::of_grid(&grid, 3, 2);
        let lines: Vec<&[i32]> = (0..5).map(|i| clues.line(i)).collect();
        assert_eq!(lines, [&[1][..], &[1], &[2], &[2], &[1, 1]]);

        let state = game_of("3x2", "1/1/2/2/1.1");
        assert_eq!(state.common.clues, clues);
        assert!(state.grid.iter().all(|&g| g == GRID_UNKNOWN));
        assert!(!state.completed && !state.cheated);

        // A line with nothing in it has nothing between its slashes.
        let state = game_of("3x2", "//1//1");
        let lens: Vec<usize> = (0..5).map(|i| state.common.clues.line(i).len()).collect();
        assert_eq!(lens, [0, 0, 1, 0, 1]);
    }

    #[test]
    fn squares_can_be_given_after_a_comma() {
        // Two not given, a black one, one not given, a white one, one over.
        let state = game_of("3x2", "1/1/2/2/1.1,Cbb");
        let u = GRID_UNKNOWN;
        assert_eq!(state.grid, [u, u, GRID_FULL, u, GRID_EMPTY, u]);
        assert_eq!(state.common.immutable, [false, false, true, false, true, false]);

        // Moves leave them alone, though Solve's answer is taken whole.
        let all = played(&state, "E0,0,3,2");
        assert_eq!(all.grid, [0, 0, GRID_FULL, 0, 0, 0]);
        let all = played(&state, "U0,0,3,2");
        assert_eq!(all.grid, state.grid);
        let all = played(&state, "S000000");
        assert_eq!(all.grid, [0; 6]);

        // The solver is told of both kinds. (The C told it only of the
        // black ones, taking the white for unknown.)
        let two_ways = game_of("2x2", "1/1/1/1");
        assert!(Pattern::solve(&two_ways, &two_ways, None).is_err());
        let black = game_of("2x2", "1/1/1/1,Ad");
        assert_eq!(Pattern::solve(&black, &black, None).unwrap(), "S1001");
        let white = game_of("2x2", "1/1/1/1,ad");
        assert_eq!(Pattern::solve(&white, &white, None).unwrap(), "S0110");
    }

    #[test]
    fn every_kind_of_description_error_is_reported() {
        let mut seen = std::collections::BTreeSet::new();
        for desc in DESCS_3X2 {
            if let Some(e) = rust_validate_desc("3x2", desc.as_bytes()) {
                seen.insert(e);
            }
        }
        let seen: Vec<&str> = seen.iter().map(|s| s.as_str()).collect();
        assert_eq!(
            seen,
            [
                "all clues must be positive",
                "at least one clue is grossly excessive",
                "at least one column contains more numbers than will fit",
                "at least one row contains more numbers than will fit",
                "too few row/column specifications",
                "too little data in clue-squares section",
                "too many row/column specifications",
                "too much data in clue-squares section",
                "unrecognised character in clue-squares section",
                "unrecognised character in game specification",
            ]
        );
    }

    #[test]
    fn presets_and_configuration() {
        let names: Vec<String> = (0..).map_while(Pattern::fetch_preset).map(|(n, _)| n).collect();
        assert_eq!(names, ["10x10", "15x15", "20x20", "25x25", "30x30"]);
        assert!(Pattern::fetch_preset(-1).is_none());
        assert_eq!(Pattern::default_params(), Params { w: 15, h: 15 });
        assert_eq!(params("7"), Params { w: 7, h: 7 });
        assert_eq!(params("7x12"), Params { w: 7, h: 12 });
        assert_eq!(Pattern::encode_params(&params("7x12"), false), "7x12");
        assert_eq!(Pattern::compute_size(&params("10x5"), 24, None), (24 * 14 + 48, 24 * 8 + 48));
        const { assert!(!Pattern::HAS_REQUEST_KEYS) };
    }

    // ---- Play ----

    fn ui() -> Ui {
        Ui {
            dragging: false,
            drag_start_x: 0,
            drag_start_y: 0,
            drag_end_x: 0,
            drag_end_y: 0,
            drag: 0,
            release: 0,
            state: GRID_UNKNOWN,
            cur_x: 0,
            cur_y: 0,
            cur_visible: false,
        }
    }

    fn drawstate(state: &State) -> DrawState {
        let c = &state.common;
        DrawState {
            started: false,
            w: c.w as i32,
            h: c.h as i32,
            tilesize: 24,
            visible: vec![255; c.w * c.h],
            numcolours: vec![255; c.w + c.h],
            cur_x: 0,
            cur_y: 0,
        }
    }

    /// The middle of a square, in pixels.
    fn at(state: &State, x: i32, y: i32) -> (i32, i32) {
        let c = &state.common;
        (to_coord(24, c.w as i32, x) + 12, to_coord(24, c.h as i32, y) + 12)
    }

    /// Presses, drags through the squares given and lets go.
    fn drag(state: &State, ui: &mut Ui, button: i32, path: &[(i32, i32)]) -> Move {
        let ds = drawstate(state);
        let (x, y) = at(state, path[0].0, path[0].1);
        assert_eq!(Pattern::interpret_move(state, ui, Some(&ds), x, y, button), Move::UiUpdate);
        assert!(ui.dragging);
        for &(sx, sy) in &path[1..] {
            let (x, y) = at(state, sx, sy);
            let step = Pattern::interpret_move(state, ui, Some(&ds), x, y, button + 3);
            assert_eq!(step, Move::UiUpdate);
        }
        let (x, y) = at(state, path[path.len() - 1].0, path[path.len() - 1].1);
        let end = Pattern::interpret_move(state, ui, Some(&ds), x, y, button + 6);
        assert!(!ui.dragging);
        end
    }

    /// The plus sign, five squares each way.
    const PLUS: &str = "1/1/5/1/1/1/1/5/1/1";

    #[test]
    fn a_tap_moves_a_square_on_and_a_drag_takes_the_rest_with_it() {
        let state = game_of("5x5", PLUS);
        let mut ui = ui();
        // Unknown to black; black to white; white to unknown.
        assert_eq!(made(drag(&state, &mut ui, ffi::LEFT_BUTTON, &[(1, 1)])), "F1,1,1,1");
        let black = played(&state, "F1,1,1,1");
        assert_eq!(made(drag(&black, &mut ui, ffi::LEFT_BUTTON, &[(1, 1)])), "E1,1,1,1");
        let white = played(&black, "E1,1,1,1");
        assert_eq!(made(drag(&white, &mut ui, ffi::LEFT_BUTTON, &[(1, 1)])), "U1,1,1,1");
        // The other button goes round the other way.
        assert_eq!(made(drag(&state, &mut ui, ffi::RIGHT_BUTTON, &[(1, 1)])), "E1,1,1,1");
        assert_eq!(made(drag(&white, &mut ui, ffi::RIGHT_BUTTON, &[(1, 1)])), "F1,1,1,1");
        assert_eq!(made(drag(&black, &mut ui, ffi::RIGHT_BUTTON, &[(1, 1)])), "U1,1,1,1");

        // A drag paints a straight line, along whichever way it has gone
        // further.
        assert_eq!(made(drag(&state, &mut ui, ffi::LEFT_BUTTON, &[(1, 1), (4, 2)])), "F1,1,4,1");
        assert_eq!(made(drag(&state, &mut ui, ffi::LEFT_BUTTON, &[(1, 1), (2, 4)])), "F1,1,1,4");
        assert_eq!(made(drag(&state, &mut ui, ffi::LEFT_BUTTON, &[(3, 3), (0, 3)])), "F0,3,4,1");
        // Off the edge it stops at the edge.
        assert_eq!(made(drag(&state, &mut ui, ffi::LEFT_BUTTON, &[(3, 3), (9, 3)])), "F3,3,2,1");
        assert_eq!(made(drag(&state, &mut ui, ffi::LEFT_BUTTON, &[(3, 3), (3, -4)])), "F3,0,1,4");

        // The middle button clears, and clears a whole rectangle.
        assert_eq!(made(drag(&black, &mut ui, ffi::MIDDLE_BUTTON, &[(0, 0), (2, 3)])), "U0,0,3,4");
        // With nothing there to change there is no move.
        assert_eq!(drag(&state, &mut ui, ffi::MIDDLE_BUTTON, &[(0, 0), (2, 3)]), Move::UiUpdate);
        // A drag takes its colour from where it starts.
        let row = played(&state, "F0,2,5,1");
        assert_eq!(made(drag(&row, &mut ui, ffi::LEFT_BUTTON, &[(0, 2), (4, 2)])), "E0,2,5,1");
        assert_eq!(made(drag(&row, &mut ui, ffi::LEFT_BUTTON, &[(0, 2), (0, 0)])), "E0,0,1,3");
        // Squares given are passed over, and are no reason for a move.
        let given = game_of("5x5", &format!("{PLUS},CECAAAACEc"));
        let filled = played(&given, "F0,0,5,5");
        assert_eq!(drag(&filled, &mut ui, ffi::MIDDLE_BUTTON, &[(0, 2), (4, 2)]), Move::UiUpdate);
        assert_eq!(made(drag(&filled, &mut ui, ffi::MIDDLE_BUTTON, &[(0, 1), (4, 2)])), "U0,1,5,2");
        let cleared = played(&filled, "U0,1,5,2");
        assert_eq!(cleared.grid[5..15], [2, 2, 1, 2, 2, 1, 1, 1, 1, 1]);
    }

    #[test]
    fn presses_outside_the_grid_do_nothing() {
        let state = game_of("5x5", PLUS);
        let ds = drawstate(&state);
        let mut ui = ui();
        for (x, y) in [(-1, 0), (0, -1), (5, 0), (0, 5), (-3, -3)] {
            let (px, py) = at(&state, x, y);
            let r = Pattern::interpret_move(&state, &mut ui, Some(&ds), px, py, ffi::LEFT_BUTTON);
            assert_eq!(r, Move::Unused, "{x},{y}");
            assert!(!ui.dragging);
        }
        // Nor do drags and releases that no press began, or other keys.
        let (px, py) = at(&state, 1, 1);
        for button in [ffi::LEFT_DRAG, ffi::LEFT_RELEASE, ffi::RIGHT_RELEASE, 'x' as i32, '1' as i32] {
            assert_eq!(Pattern::interpret_move(&state, &mut ui, Some(&ds), px, py, button), Move::Unused);
        }
        // A press hides the keyboard cursor.
        ui.cur_visible = true;
        Pattern::interpret_move(&state, &mut ui, Some(&ds), px, py, ffi::LEFT_BUTTON);
        assert!(!ui.cur_visible);
    }

    #[test]
    fn the_cursor_moves_paints_and_cycles_squares() {
        let state = game_of("5x5", PLUS);
        let ds = drawstate(&state);
        let mut ui = ui();
        let key = |state: &State, ui: &mut Ui, button: i32| {
            Pattern::interpret_move(state, ui, Some(&ds), 0, 0, button)
        };

        // The select keys first show the cursor, then change the square.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible);
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_SELECT)), "F0,0,1,1");
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_SELECT2)), "E0,0,1,1");
        let black = played(&state, "F0,0,1,1");
        assert_eq!(made(key(&black, &mut ui, ffi::CURSOR_SELECT)), "E0,0,1,1");
        assert_eq!(made(key(&black, &mut ui, ffi::CURSOR_SELECT2)), "U0,0,1,1");
        let white = played(&state, "E0,0,1,1");
        assert_eq!(made(key(&white, &mut ui, ffi::CURSOR_SELECT)), "U0,0,1,1");
        assert_eq!(made(key(&white, &mut ui, ffi::CURSOR_SELECT2)), "F0,0,1,1");

        // The buttons are named for what they would do.
        let label =
            |ui: &Ui, state: &State, b: i32| Pattern::current_key_label(ui, state, b).to_str().unwrap();
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT), "Black");
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT2), "White");
        assert_eq!(label(&ui, &black, ffi::CURSOR_SELECT), "White");
        assert_eq!(label(&ui, &black, ffi::CURSOR_SELECT2), "Grey");
        assert_eq!(label(&ui, &white, ffi::CURSOR_SELECT), "Grey");
        assert_eq!(label(&ui, &white, ffi::CURSOR_SELECT2), "Black");
        assert_eq!(label(&ui, &state, 'x' as i32), "");

        // Arrows move it, and stop at the edges.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 1));
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::NoEffect);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 0));

        // With Ctrl held it paints black where it was and where it goes;
        // with Shift, white; with both, it clears.
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_RIGHT | ffi::MOD_CTRL)), "F1,0,2,1");
        assert_eq!((ui.cur_x, ui.cur_y), (2, 0));
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_DOWN | ffi::MOD_SHFT)), "E2,0,1,2");
        let painted = played(&state, "F0,0,5,5");
        assert_eq!(
            made(key(&painted, &mut ui, ffi::CURSOR_LEFT | ffi::MOD_CTRL | ffi::MOD_SHFT)),
            "U1,1,2,1"
        );
        // Nothing to paint: the cursor just moves.
        assert_eq!(key(&painted, &mut ui, ffi::CURSOR_LEFT | ffi::MOD_CTRL), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (0, 1));
        // Against the edge it paints the one square.
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_LEFT | ffi::MOD_CTRL)), "F0,1,1,1");

        // Hidden, the buttons have no names, and the app can hide it.
        Pattern::set_cursor_visibility(&mut ui, false);
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT), "");
        assert_eq!(Pattern::cursor_location(&ui, &ds, &state, &params("5x5")), None);
        Pattern::set_cursor_visibility(&mut ui, true);
        let (x, y) = at(&state, 0, 1);
        assert_eq!(
            Pattern::cursor_location(&ui, &ds, &state, &params("5x5")),
            Some((x - 12, y - 12, 24, 24))
        );
    }

    #[test]
    fn the_right_picture_finishes_the_game_however_it_is_reached() {
        let state = game_of("5x5", PLUS);
        let mut ui = ui();
        let column = played(&state, "F2,0,1,5");
        assert!(!column.completed);
        // Unknown squares will not do for white.
        let cross = played(&column, "F0,2,5,1");
        assert!(!cross.completed);
        let whites = ["E0,0,2,2", "E3,0,2,2", "E0,3,2,2"].iter().fold(cross, |s, m| played(&s, m));
        assert!(!whites.completed);
        let done = played(&whites, "E3,3,2,2");
        assert!(done.completed && !done.cheated);
        assert_eq!(Pattern::status(&done), 1);
        assert_eq!(Pattern::status(&whites), 0);
        assert!(Pattern::changed_state(&mut ui, Some(&whites), &done));
        assert_eq!(Pattern::flash_length(&whites, &done, 1, &mut ui), FLASH_TIME);
        assert!(!Pattern::changed_state(&mut ui, None, &done));

        // Once finished, it stays finished whatever is changed after.
        let spoilt = played(&done, "U0,0,5,5");
        assert!(spoilt.completed);
        assert!(!Pattern::changed_state(&mut ui, Some(&done), &spoilt));
        assert_eq!(Pattern::flash_length(&done, &spoilt, 1, &mut ui), 0.0);

        // Solve finishes it too, without the flash.
        let answer = Pattern::solve(&state, &whites, None).unwrap();
        assert_eq!(answer, "S0010000100111110010000100");
        let solved = played(&whites, &answer);
        assert!(solved.completed && solved.cheated);
        assert_eq!(solved.grid, done.grid);
        assert!(!Pattern::changed_state(&mut ui, Some(&whites), &solved));
        assert_eq!(Pattern::flash_length(&whites, &solved, 1, &mut ui), 0.0);
        // What it was told at generation is taken on trust.
        assert_eq!(Pattern::solve(&state, &state, Some(b"S1111")).unwrap(), "S1111");

        // Another picture with the same clues would do as well.
        let two = game_of("2x2", "1/1/1/1");
        assert!(played(&two, "S1001").completed);
        let other = played(&played(&two, "F0,1,1,1"), "F1,0,1,1");
        assert!(!other.completed);
        assert!(played(&played(&other, "E0,0,1,1"), "E1,1,1,1").completed);
    }

    #[test]
    fn moves_that_make_no_sense_are_refused() {
        let state = game_of("5x4", "1/1/1/1/1/1/1/1/2");
        for mv in [
            "",
            "F",
            "X0,0,1,1",
            "F0,0,1",
            "F0,0,6,1",
            "F0,0,1,5",
            "F5,0,1,1",
            "F4,0,2,1",
            "F-1,0,1,1",
            "F0,-1,1,1",
            "F0,0,-1,1",
            "F0 ,0,1,1",
            "F0;0;1;1",
            "Fa,0,1,1",
            "S",
            "S0101",
            "S000000000000000000000",
            "s00000000000000000000",
            "F2147483647,0,2147483647,1",
        ] {
            assert!(Pattern::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // Empty rectangles, spaces before numbers and rubbish after the
        // last are let through, as `sscanf` lets them.
        for mv in ["F0,0,0,0", "F5,4,0,0", "E 1, 1, 1, 1", "U1,1,1,1junk", "F+1,+1,1,1"] {
            assert!(Pattern::execute_move(&state, mv.as_bytes()).is_some(), "{mv:?}");
        }
        assert_eq!(played(&state, "E 1, 1, 2, 1").grid[5..9], [GRID_UNKNOWN, 0, 0, GRID_UNKNOWN]);
    }

    /// One row with the clues given, filled in as the picture shows.
    fn row_in_error(clues: &str, cells: &str) -> bool {
        let w = cells.len();
        let mut state = game_of(&format!("{w}x1"), &format!("{}{clues}", "/".repeat(w)));
        for (square, c) in state.grid.iter_mut().zip(cells.bytes()) {
            *square = match c {
                b'#' => GRID_FULL,
                b'.' => GRID_EMPTY,
                _ => GRID_UNKNOWN,
            };
        }
        check_errors(&state, w)
    }

    #[test]
    fn a_run_with_no_place_among_the_clues_is_an_error() {
        // Nothing wrong while runs are still open at an end.
        assert!(!row_in_error("2.1", "??????"));
        assert!(!row_in_error("2.1", "###???"));
        assert!(!row_in_error("2.1", "?###??"));
        // Closed at both ends, a run must be one of the clues.
        assert!(row_in_error("2.1", "###.??"));
        assert!(row_in_error("2.1", "?.###."));
        assert!(!row_in_error("2.1", "?.##.?"));
        assert!(!row_in_error("2.1", "??.#.?"));
        // From the edge on with nothing unknown, runs must be the first
        // clues in order.
        assert!(row_in_error("2.1", "#.????"));
        assert!(!row_in_error("2.1", "##.???"));
        assert!(row_in_error("2.1", ".#.#??"));
        assert!(!row_in_error("2.1", "?#.#??") && !row_in_error("2.1", "?.#.??"));
        // Two runs side by side must be clues side by side.
        assert!(row_in_error("2.1", "?.#.##.?"));
        assert!(!row_in_error("1.2", "?.#.##.?"));
        assert!(row_in_error("1.2.1", "?.#.#.??"));
        // And so to the far edge: the last run known must be the last clue.
        assert!(row_in_error("2.1", "????.##"));
        assert!(!row_in_error("2.1", "????.#."));
        assert!(row_in_error("2.1", "##.#.#."));
        assert!(row_in_error("2.1", "##....."));
        assert!(!row_in_error("2.1", "##...#."));
        // A row with no clues may have no black in it.
        assert!(!row_in_error("", "....") && !row_in_error("", "??.."));
        assert!(row_in_error("", ".#.."));
        // A finished row is right or it is wrong.
        assert!(!row_in_error("2.1", "##.#..") && !row_in_error("2.1", "..##.#"));
        assert!(row_in_error("2.1", "#.##.."));
    }

    #[test]
    fn text_shows_the_clues_round_a_grid_of_boxes() {
        let state = played(&played(&game_of("3x2", "1/1/2/2/1.1"), "F1,0,2,1"), "E0,0,1,2");
        let expected =
            "     1  1  2 \n   +--+--+--+\n  2|..|##|##|\n   +--+--+--+\n1 1|..|  |  |\n   +--+--+--+\n";
        assert_eq!(Pattern::text_format(&state), expected);
    }

    #[test]
    fn small_numbers_for_long_clues() {
        // Large unless a column has a clue of two digits or a row more
        // clues than there is room for.
        assert!(!game_of("5x5", PLUS).common.small_font);
        assert!(game_of("3x12", "12/1.1.1.1.1.1/10/1/1/1/1/1/1/1/1/1/1/1/1").common.small_font);
        assert!(!game_of("12x3", "1/1/1/1/1/1/1/1/1/1/1/1/12/1.1.1/10").common.small_font);
        assert!(game_of("12x3", "1/1/1/1/1/1/1/1/1/1/1/1/12/1.1.1.1/10").common.small_font);
    }

    // ---- Large grids ----

    #[test]
    fn squares_given_are_written_as_the_c_reads_them() {
        let mut rs = RandomState::new(b"given");
        for trial in 0..300 {
            let (w, h) = (1 + rs.upto(12) as usize, 2 + rs.upto(12) as usize);
            let rarity = 1 + rs.upto(40);
            let grid: Vec<u8> = (0..w * h).map(|_| rs.upto(2) as u8).collect();
            let given: Vec<bool> = (0..w * h).map(|_| rs.upto(rarity) == 0).collect();
            let clues = "/".repeat(w + h - 1);
            let mut desc = clues.clone();
            encode_given(&mut desc, &grid, &given);
            let p = format!("{w}x{h}");
            assert_eq!(c_validate_desc(&p, desc.as_bytes()), None, "trial {trial}: {p}:{desc}");
            let state = game_of(&p, &desc);
            assert_eq!(state.common.immutable, given, "{p}:{desc}");
            for i in 0..w * h {
                assert_eq!(state.grid[i], if given[i] { grid[i] } else { GRID_UNKNOWN }, "{p}:{desc}");
            }
        }
        // Twenty-five not given and then one that is take two letters.
        let mut given = vec![false; 60];
        given[25] = true;
        given[51] = true;
        let mut desc = String::new();
        encode_given(&mut desc, &[GRID_FULL; 60], &given);
        assert_eq!(desc, ",zAzAi");
        desc.clear();
        encode_given(&mut desc, &[GRID_EMPTY; 4], &[true, false, false, true]);
        assert_eq!(desc, ",ac");
        desc.clear();
        encode_given(&mut desc, &[GRID_EMPTY; 4], &[false; 4]);
        assert_eq!(desc, ",e");
    }

    #[test]
    fn a_picture_the_solver_cannot_do_has_squares_given_until_it_can() {
        // Given one try each, most pictures of this size will not do.
        let (w, h) = (25, 25);
        let (mut plain, mut helped) = (0, 0);
        for seed in 0..12 {
            let mut rs = RandomState::new(format!("one{seed}").as_bytes());
            let (grid, given) = generate_soluble(&mut rs, w, h, Some(1));
            let clues = Clues::of_grid(&grid, w, h);
            let mut solver = Solver::new(w, h);
            let mut matrix = vec![UNKNOWN; w * h];
            let alone = solver.solve(&clues, w, h, &mut matrix);
            let Some(given) = given else {
                assert!(alone);
                plain += 1;
                continue;
            };
            helped += 1;
            let count = given.iter().filter(|&&g| g).count();
            assert!(count > 0 && count <= w * h / 20, "{count}");
            // With them the solver finishes, and finds the picture.
            let mut matrix: Vec<u8> = (0..w * h)
                .map(|i| match (given[i], grid[i]) {
                    (false, _) => UNKNOWN,
                    (true, GRID_FULL) => BLOCK,
                    (true, _) => DOT,
                })
                .collect();
            assert!(solver.solve(&clues, w, h, &mut matrix));
            assert!((0..w * h).all(|i| (matrix[i] == BLOCK) == (grid[i] == GRID_FULL)));
            // And without any one of them it does not.
            let mut spare = 0;
            for g in (0..w * h).filter(|&i| given[i]) {
                let mut matrix: Vec<u8> = (0..w * h)
                    .map(|i| match (given[i] && i != g, grid[i]) {
                        (false, _) => UNKNOWN,
                        (true, GRID_FULL) => BLOCK,
                        (true, _) => DOT,
                    })
                    .collect();
                spare += solver.solve(&clues, w, h, &mut matrix) as usize;
            }
            assert!(spare * 2 <= count, "{spare} of {count} could be spared");
        }
        assert!(plain >= 1 && helped >= 6, "{plain} {helped}");
    }

    #[test]
    fn trying_longer_gives_the_c_puzzle_or_none_sooner() {
        // With tries to spare the puzzle is the one made without limit;
        // with too few, squares are given.
        for seed in 0..6 {
            let seed = format!("tries{seed}");
            let make = |tries| generate_soluble(&mut RandomState::new(seed.as_bytes()), 20, 20, tries);
            let (unlimited, none) = make(None);
            assert!(none.is_none());
            let mut needed = 1;
            while make(Some(needed)).1.is_some() {
                needed += 1;
            }
            assert_eq!(make(Some(needed)), (unlimited.clone(), None));
            assert_eq!(make(Some(needed + 50)), (unlimited, None));
        }
    }

    #[test]
    fn the_original_generator_can_be_asked_for() {
        // Where the C's way does not take long the puzzle is the C's
        // either way.
        for (p, seed) in [("10x10", "a"), ("30x30", "b"), ("4x9", "c")] {
            let original = with_original_generators(true, || rust_desc(p, seed));
            assert_eq!(original, c_desc(p, seed));
            assert_eq!(with_original_generators(false, || rust_desc(p, seed)), original);
            assert!(!original.0.contains(','));
        }
        with_original_generators(true, || compare(c(), &pattern, Some("12x12"), "original", 3, 100, ""));
        // It is no part of a game's parameters.
        assert_eq!(Pattern::configure(&params("60x60")).len(), 2);
        assert_eq!(Pattern::encode_params(&params("60x60"), true), "60x60");
    }

    #[test]
    fn large_and_thin_grids_are_made_and_can_be_solved() {
        for p in ["60x60", "100x100", "3x30", "40x4", "130x70"] {
            let par = params(p);
            let (w, h) = (par.w as usize, par.h as usize);
            let (desc, aux) = rust_desc(p, "large");
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None, "{p}");
            let state = game_of(p, &desc);
            let picture = &aux.as_bytes()[1..];
            let given = state.common.immutable.iter().filter(|&&i| i).count();
            assert!(given <= w * h / 25, "{p}: {given} given");
            for i in 0..w * h {
                if state.common.immutable[i] {
                    assert_eq!(state.grid[i] == GRID_FULL, picture[i] == b'1');
                }
            }
            if w >= 60 {
                assert!(given > 0, "{p}");
            }
            // Solve works from the clues and the squares given.
            assert_eq!(Pattern::solve(&state, &state, None).unwrap(), aux, "{p}");
            assert!(played(&state, &aux).completed);
        }
    }

    #[test]
    fn a_large_game_with_squares_given_plays_the_same_in_c() {
        let (desc, _) = rust_desc("50x50", "shared");
        assert!(desc.contains(','));
        let (mut a, mut b) = sessions_with_desc("50x50", &desc);
        // (Not a random script: that would ask for new games, which the
        // C never finishes making at this size.)
        let rs = RandomState::new(b"taps");
        for s in [&mut a, &mut b] {
            let mut rs = rs.clone();
            for _ in 0..60 {
                let (x, y) = (rs.upto(1100) as i32, rs.upto(1100) as i32);
                let button = [ffi::LEFT_BUTTON, ffi::RIGHT_BUTTON, ffi::MIDDLE_BUTTON][rs.upto(3) as usize];
                s.key(x, y, button);
                s.key(x + rs.upto(200) as i32 - 100, y + rs.upto(200) as i32 - 100, button + 3);
                s.key(x, y, button + 6);
                s.key(0, 0, [ffi::CURSOR_DOWN, ffi::CURSOR_RIGHT, ffi::CURSOR_SELECT][rs.upto(3) as usize]);
            }
            s.solve();
        }
        assert_same("50x50", &a.transcript(), &b.transcript());
    }
}
