//! Keen: a Latin square divided into blocks, each with the sum, product,
//! difference or quotient of its numbers.
//!
//! Ported from `keen.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::latin::{
    latin_generate, latin_solver, LatinSolver, LatinUser, Levels, DIFF_AMBIGUOUS, DIFF_IMPOSSIBLE,
};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const DIFF_EASY: i32 = 0;
const DIFF_NORMAL: i32 = 1;
const DIFF_HARD: i32 = 2;
const DIFF_EXTREME: i32 = 3;
const DIFF_UNREASONABLE: i32 = 4;
const DIFFCOUNT: i32 = 5;
const DIFF_NAMES: [&str; 5] = ["Easy", "Normal", "Hard", "Extreme", "Unreasonable"];
const DIFF_CHARS: &[u8; 5] = b"enhxu";

const LEVELS: Levels = Levels {
    simple: DIFF_EASY,
    set_0: DIFF_HARD,
    set_1: DIFF_EXTREME,
    forcing: DIFF_EXTREME,
    recursive: DIFF_UNREASONABLE,
};

// A clue is its operation, in these bits, and its value in the rest.
const C_ADD: i64 = 0x0000_0000;
const C_MUL: i64 = 0x2000_0000;
const C_SUB: i64 = 0x4000_0000;
const C_DIV: i64 = 0x6000_0000;
const CMASK: i64 = 0x6000_0000;

/// The most squares a block is given by the generator.
const MAXBLK: usize = 6;

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_BLOCK_BORDER: i32 = 2;
const COL_USER: i32 = 3;
const COL_HIGHLIGHT: i32 = 4;
const COL_ERROR: i32 = 5;
const COL_PENCIL: i32 = 6;
const NCOLOURS: usize = 7;

const PREF_PENCIL_KEEP_HIGHLIGHT: usize = 0;

const FLASH_TIME: f32 = 0.4;

const DF_PENCIL_SHIFT: u32 = 16;
const DF_ERR_LATIN: i64 = 0x8000;
const DF_ERR_CLUE: i64 = 0x4000;
const DF_HIGHLIGHT: i64 = 0x2000;
const DF_HIGHLIGHT_PENCIL: i64 = 0x1000;
const DF_DIGIT_MASK: i64 = 0x000F;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    diff: i32,
    multiplication_only: bool,
}

const fn preset(w: i32, diff: i32, multiplication_only: bool) -> Params {
    Params { w, diff, multiplication_only }
}

const PRESETS: [Params; 10] = [
    preset(4, DIFF_EASY, false),
    preset(5, DIFF_EASY, false),
    preset(5, DIFF_EASY, true),
    preset(6, DIFF_EASY, false),
    preset(6, DIFF_NORMAL, false),
    preset(6, DIFF_NORMAL, true),
    preset(6, DIFF_HARD, false),
    preset(6, DIFF_EXTREME, false),
    preset(6, DIFF_UNREASONABLE, false),
    preset(9, DIFF_NORMAL, false),
];

/// The blocks and their clues, which every position of a game shares.
struct Clues {
    w: i32,
    /// The first square (reading along the rows) of each square's block.
    root: Vec<usize>,
    /// How many squares the block of each square has.
    size: Vec<usize>,
    /// At the first square of each block, its clue; 0 elsewhere.
    clues: Vec<i64>,
}

impl Clues {
    /// From the blocks as merged squares.
    fn new(w: i32, dsf: &mut Dsf, clues: Vec<i64>) -> Clues {
        let a = (w * w) as usize;
        Clues {
            w,
            root: (0..a).map(|i| dsf.minimal(i)).collect(),
            size: (0..a).map(|i| dsf.size(i)).collect(),
            clues,
        }
    }

    fn same_block(&self, a: i32, b: i32) -> bool {
        self.root[a as usize] == self.root[b as usize]
    }
}

#[derive(Clone)]
pub struct State {
    par: Params,
    clues: Rc<Clues>,
    grid: Vec<u8>,
    /// Pencil marks: bit `n` for the number `n`.
    pencil: Vec<i32>,
    completed: bool,
    cheated: bool,
}

pub struct Ui {
    hx: i32,
    hy: i32,
    hpencil: bool,
    hshow: bool,
    /// Whether the highlight was put there with the keyboard.
    hcursor: bool,
    pencil_keep_highlight: bool,
}

pub struct DrawState {
    tilesize: i32,
    started: bool,
    tiles: Vec<i64>,
    errors: Vec<i64>,
    minus_sign: String,
    times_sign: String,
    divide_sign: String,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }

    fn gridextra(&self) -> i32 {
        (self.tilesize / 32).max(1)
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }

    fn square_at(&self, x: i32) -> i32 {
        (x + (self.tilesize - self.border())) / self.tilesize - 1
    }
}

// ---- Solver ----

/// What the Latin square solver is told about this puzzle: the blocks.
/// Squares are numbered here as the solver's cube has them, column by
/// column (`x * w + y`).
struct SolverCtx {
    w: usize,
    /// The hardest method allowed. (The easy method stands down when a
    /// better one is.)
    diff: i32,
    nboxes: usize,
    /// Where each box's squares start in `boxlist`, and the end.
    boxes: Vec<usize>,
    boxlist: Vec<usize>,
    /// The box of each square.
    whichbox: Vec<usize>,
    /// The clue of each box.
    clues: Vec<i64>,
    /// One way of filling the box being looked at.
    dscratch: Vec<u8>,
    /// What all the ways found so far allow, as bit masks of digits:
    /// for each square of the box, or (for the hard method) for each
    /// column and then each row.
    iscratch: Vec<i32>,
}

impl SolverCtx {
    /// Notes one way of filling a box.
    fn clue_candidate(&mut self, diff: i32, box_: usize) {
        let w = self.w;
        let n = self.boxes[box_ + 1] - self.boxes[box_];

        if diff == DIFF_EASY {
            // Easy-mode clue deductions: we do not record information
            // about which squares take which values, so we amalgamate
            // all the values in dscratch and OR them all into
            // everywhere.
            let mask = self.dscratch[..n].iter().fold(0, |mask, &d| mask | 1 << d);
            for scratch in &mut self.iscratch[..n] {
                *scratch |= mask;
            }
        } else if diff == DIFF_NORMAL {
            // Normal-mode deductions: we process the information in
            // dscratch in the obvious way.
            for j in 0..n {
                self.iscratch[j] |= 1 << self.dscratch[j];
            }
        } else if diff == DIFF_HARD {
            // Hard-mode deductions: instead of ruling things out
            // _inside_ the clue box, we look for numbers which occur in
            // a given row or column in all candidate layouts, and rule
            // them out of all squares in that row or column that
            // _aren't_ part of this clue box.
            self.iscratch[2 * w..4 * w].fill(0);
            for j in 0..n {
                let sq = self.boxlist[self.boxes[box_] + j];
                let (x, y) = (sq / w, sq % w);
                self.iscratch[2 * w + x] |= 1 << self.dscratch[j];
                self.iscratch[3 * w + y] |= 1 << self.dscratch[j];
            }
            for j in 0..2 * w {
                self.iscratch[j] &= self.iscratch[2 * w + j];
            }
        }
    }

    fn common(&mut self, solver: &mut LatinSolver, diff: i32) -> i32 {
        let w = self.w;
        let mut ret = 0;

        for box_ in 0..self.nboxes {
            let first = self.boxes[box_];
            let n = self.boxes[box_ + 1] - first;
            let value = self.clues[box_] & !CMASK;
            let op = self.clues[box_] & CMASK;
            let sq = |ctx: &SolverCtx, i: usize| ctx.boxlist[first + i];

            // Initialise the scratch: for the hard method, every digit
            // in every row and column (to be cut down); otherwise no
            // digit in any square (to be added to).
            if diff == DIFF_HARD {
                self.iscratch[..2 * w].fill((1 << (w + 1)) - (1 << 1));
            } else {
                self.iscratch[..n].fill(0);
            }

            match op {
                C_SUB | C_DIV => {
                    // These two clue types must always apply to a box
                    // of area 2. Also, the two digits in these boxes
                    // can never be the same (because any domino must
                    // have its two squares in either the same row or
                    // the same column). So we simply iterate over all
                    // possibilities for the two squares (both ways
                    // round), and count the ones that work.
                    assert!(n == 2);
                    let (sq0, sq1) = (sq(self, 0), sq(self, 1));
                    for i in 1..=w as i64 {
                        let j = if op == C_SUB { i + value } else { i * value };
                        if j > w as i64 {
                            break;
                        }
                        // (A quotient of 0, which only a description
                        // written by hand can ask for, has the C
                        // reading the cube out of place; here it just
                        // cannot be met.)
                        if j < 1 {
                            continue;
                        }
                        let (i, j) = (i as usize, j as usize);
                        if solver.possible(sq0 * w + i - 1) && solver.possible(sq1 * w + j - 1) {
                            self.dscratch[0] = i as u8;
                            self.dscratch[1] = j as u8;
                            self.clue_candidate(diff, box_);
                        }
                        if solver.possible(sq0 * w + j - 1) && solver.possible(sq1 * w + i - 1) {
                            self.dscratch[0] = j as u8;
                            self.dscratch[1] = i as u8;
                            self.clue_candidate(diff, box_);
                        }
                    }
                }
                _ => {
                    // For these clue types, I have no alternative but
                    // to go through all possible number combinations.
                    //
                    // Instead of a tedious physical recursion, I
                    // iterate in the scratch array through all
                    // possibilities. At any given moment, i indexes the
                    // element of the box that will next be incremented.
                    let add = op == C_ADD;
                    let mut i = 0usize;
                    self.dscratch[0] = 0;
                    let mut total = value;
                    loop {
                        if i < n {
                            // Find the next valid value for square i:
                            // one that the clue leaves room for, that
                            // can go there, and that no square before
                            // it in the same row or column has.
                            let here = sq(self, i);
                            let mut j = self.dscratch[i] as usize + 1;
                            while j <= w {
                                let fits = if add { total >= j as i64 } else { total % j as i64 == 0 };
                                if fits
                                    && solver.possible(here * w + j - 1)
                                    && !(0..i).any(|k| {
                                        let other = sq(self, k);
                                        self.dscratch[k] as usize == j
                                            && (other % w == here % w || other / w == here / w)
                                    })
                                {
                                    break;
                                }
                                j += 1;
                            }

                            if j > w {
                                // No valid values left; drop back.
                                if i == 0 {
                                    break; // overall iteration is finished
                                }
                                i -= 1;
                                if add {
                                    total += self.dscratch[i] as i64;
                                } else {
                                    total *= self.dscratch[i] as i64;
                                }
                            } else {
                                // Got a valid value; store it and move on.
                                self.dscratch[i] = j as u8;
                                i += 1;
                                if add {
                                    total -= j as i64;
                                } else {
                                    total /= j as i64;
                                }
                                self.dscratch[i] = 0;
                            }
                        } else {
                            if total == if add { 0 } else { 1 } {
                                self.clue_candidate(diff, box_);
                            }
                            i -= 1;
                            if add {
                                total += self.dscratch[i] as i64;
                            } else {
                                total *= self.dscratch[i] as i64;
                            }
                        }
                    }
                }
            }

            if diff < DIFF_HARD {
                // Rule out, in each square, what no way of filling the
                // box put there.
                for i in 0..n {
                    let here = sq(self, i);
                    for j in 1..=w {
                        if solver.possible(here * w + j - 1) && self.iscratch[i] & (1 << j) == 0 {
                            solver.rule_out(here * w + j - 1);
                            ret = 1;
                        }
                    }
                }
            } else {
                // A digit that every way of filling the box puts in
                // some column or row cannot be anywhere else in it.
                for i in 0..2 * w {
                    let (start, step) = if i < w { (i * w, 1) } else { (i - w, w) };
                    for j in 1..=w {
                        if self.iscratch[i] & (1 << j) == 0 {
                            continue;
                        }
                        for k in 0..w {
                            let pos = start + k * step;
                            if self.whichbox[pos] != box_ && solver.possible(pos * w + j - 1) {
                                solver.rule_out(pos * w + j - 1);
                                ret = 1;
                            }
                        }
                    }
                }

                // Once we find one block we can do something with in
                // this way, revert to trying easier deductions, so as
                // not to generate solver diagnostics that make the
                // problem look harder than it is. (We have to do this
                // for the Hard deductions but not the Easy/Normal
                // ones, because only the Hard deductions are
                // cross-box.)
                if ret != 0 {
                    return ret;
                }
            }
        }
        ret
    }
}

impl LatinUser for SolverCtx {
    fn solve(&mut self, solver: &mut LatinSolver, level: i32) -> i32 {
        match level {
            // Omit Easy deductions when solving at Normal level, since
            // the Normal ones subsume them.
            DIFF_EASY if self.diff > DIFF_EASY => 0,
            DIFF_EASY | DIFF_NORMAL | DIFF_HARD => self.common(solver, level),
            _ => 0,
        }
    }

    fn valid(&mut self, solver: &LatinSolver) -> bool {
        let w = self.w;
        // (The grid goes row by row, where the boxes list their squares
        // column by column.)
        let digit = |sq: usize| solver.grid[(sq % w) * w + sq / w] as i64;

        (0..self.nboxes).all(|box_| {
            let sq = &self.boxlist[self.boxes[box_]..self.boxes[box_ + 1]];
            let value = self.clues[box_] & !CMASK;
            match self.clues[box_] & CMASK {
                C_ADD => sq.iter().map(|&s| digit(s)).sum::<i64>() == value,
                C_MUL => {
                    let mut remaining = value;
                    for &s in sq {
                        if remaining % digit(s) != 0 {
                            return false;
                        }
                        remaining /= digit(s);
                    }
                    remaining == 1
                }
                C_SUB => {
                    assert!(sq.len() == 2);
                    value == (digit(sq[0]) - digit(sq[1])).abs()
                }
                _ => {
                    assert!(sq.len() == 2);
                    let (a, b) = (digit(sq[0]), digit(sq[1]));
                    a.min(b) * value == a.max(b)
                }
            }
        })
    }
}

/// Solves a puzzle into `soln` (which starts empty) with methods up to
/// `maxdiff`. Returns the hardest level needed, or one of the solver's
/// verdicts on what could not be graded.
fn solver(clues: &Clues, soln: &mut [u8], maxdiff: i32) -> i32 {
    let w = clues.w as usize;
    let a = w * w;

    // Transform the block structure into a list of the squares of each
    // box, so that we can iterate over each box in turn.
    let mut ctx = SolverCtx {
        w,
        diff: maxdiff,
        nboxes: 0,
        boxes: Vec::new(),
        boxlist: Vec::with_capacity(a),
        whichbox: vec![0; a],
        clues: Vec::new(),
        dscratch: vec![0; a + 1],
        iscratch: vec![0; (a + 1).max(4 * w)],
    };
    for i in (0..a).filter(|&i| clues.root[i] == i) {
        ctx.clues.push(clues.clues[i]);
        ctx.boxes.push(ctx.boxlist.len());
        for j in (0..a).filter(|&j| clues.root[j] == i) {
            let sq = (j % w) * w + (j / w);
            ctx.boxlist.push(sq);
            ctx.whichbox[sq] = ctx.nboxes;
        }
        ctx.nboxes += 1;
    }
    assert!(ctx.boxlist.len() == a);
    ctx.boxes.push(a);

    latin_solver(soln, w, maxdiff, &LEVELS, &mut ctx)
}

// ---- Descriptions ----

/// The two squares on either side of edge `i` of the grid: the upright
/// edges first, row by row, and then the level ones, column by column.
fn edge_squares(i: i32, w: i32) -> (usize, usize) {
    if i < w * (w - 1) {
        let (y, x) = (i / (w - 1), i % (w - 1));
        ((y * w + x) as usize, (y * w + x + 1) as usize)
    } else {
        let (x, y) = (i / (w - 1) - w, i % (w - 1));
        ((y * w + x) as usize, ((y + 1) * w + x) as usize)
    }
}

/// The blocks as text. Going through the edges inside the grid, the
/// length of each run of edges that are not there is a letter (`_` for
/// none, `a` for one, and so on), and so each letter but `z` (25 and
/// more to come) ends with an edge that is; a letter repeated is
/// written once with a count.
fn encode_block_structure(out: &mut String, w: i32, dsf: &mut Dsf) {
    let mut raw: Vec<u8> = Vec::new();
    let mut currrun = 0;
    let nedges = 2 * w * (w - 1);

    for i in 0..=nedges {
        // (After the last edge there is a notional one that is there.)
        let edge = i == nedges || {
            let (p0, p1) = edge_squares(i, w);
            !dsf.equivalent(p0, p1)
        };
        if edge {
            while currrun > 25 {
                raw.push(b'z');
                currrun -= 25;
            }
            raw.push(if currrun != 0 { b'a' - 1 + currrun as u8 } else { b'_' });
            currrun = 0;
        } else {
            currrun += 1;
        }
    }

    for run in raw.chunk_by(|a, b| a == b) {
        out.push(run[0] as char);
        if run.len() == 2 {
            out.push(run[0] as char);
        } else if run.len() > 2 {
            let _ = write!(out, "{}", run.len());
        }
    }
}

/// Reads the blocks from a description into `dsf`, up to the comma
/// after them. Returns what is left of the description.
fn parse_block_structure<'a>(desc: &'a [u8], w: i32, dsf: &mut Dsf) -> Result<&'a [u8], &'static CStr> {
    let nedges = 2 * w * (w - 1);
    let mut p = desc;
    let mut pos = 0;
    let (mut repc, mut repn) = (0, 0);

    dsf.reinit();

    while let Some(&ch) = p.first().filter(|&&ch| repn > 0 || ch != b',') {
        let mut c;
        if repn > 0 {
            repn -= 1;
            c = repc;
        } else if ch == b'_' || ch.is_ascii_lowercase() {
            c = if ch == b'_' { 0 } else { (ch - b'a') as i32 + 1 };
            p = &p[1..];
            if p.first().is_some_and(|d| d.is_ascii_digit()) {
                repc = c;
                repn = atoi(p).wrapping_sub(1);
                p = &p[digits(p)..];
            }
        } else {
            return Err(c"Invalid character in game description");
        }

        // `z' is a special case in this encoding: 25 edges that are
        // not there, and no edge after them. (The C took it for 26 and
        // an edge, which is not what it wrote.)
        let adv = c != 26;
        if !adv {
            c = 25;
        }

        while c > 0 {
            c -= 1;
            if pos >= nedges {
                return Err(c"Too much data in block structure specification");
            }
            let (p0, p1) = edge_squares(pos, w);
            dsf.merge(p0, p1);
            pos += 1;
        }
        if adv {
            pos += 1;
            if pos > nedges + 1 {
                return Err(c"Too much data in block structure specification");
            }
        }
    }

    // When desc is exhausted, we expect to have gone exactly one space
    // _past_ the end of the grid, due to the dummy edge at the end.
    if pos != nedges + 1 {
        return Err(c"Not enough data in block structure specification");
    }
    Ok(p)
}

/// A number as the C's `atol` reads it: the digits at the start, and
/// the greatest number there is if they come to more than that.
fn atol(s: &[u8]) -> i64 {
    s.iter()
        .take_while(|c| c.is_ascii_digit())
        .fold(0i64, |n, &c| n.saturating_mul(10).saturating_add((c - b'0') as i64))
}

// Flags for the kinds of clue a block could have, while choosing. The
// same shifted up are the kinds it could have at a pinch.
const F_ADD: i32 = 0x01;
const F_SUB: i32 = 0x02;
const F_MUL: i32 = 0x04;
const F_DIV: i32 = 0x08;
const BAD_SHIFT: i32 = 4;

/// Whether a filled-in grid has anything wrong with it, or anything
/// missing. With `errors`, the squares at fault are flagged there:
/// repeats in a row or column, and the first square of a full block
/// that does not come to its clue.
fn check_errors(state: &State, mut errors: Option<&mut [i64]>) -> bool {
    let w = state.par.w as usize;
    let a = w * w;
    let clues = &state.clues;
    let mut errs = false;

    let mut cluevals = vec![0i64; a];
    let mut full = vec![true; a];
    if let Some(errors) = errors.as_deref_mut() {
        errors[..a].fill(0);
    }

    for i in 0..a {
        let j = clues.root[i];
        let here = state.grid[i] as i64;
        if j == i {
            cluevals[i] = here;
        } else {
            match clues.clues[j] & CMASK {
                C_ADD => cluevals[j] += here,
                C_MUL => cluevals[j] *= here,
                C_SUB => cluevals[j] = (cluevals[j] - here).abs(),
                _ => {
                    let (d1, d2) = (cluevals[j].min(here), cluevals[j].max(here));
                    cluevals[j] = if d1 == 0 || d2 % d1 != 0 { 0 } else { d2 / d1 };
                }
            }
        }
        if state.grid[i] == 0 {
            full[j] = false;
        }
    }

    for i in (0..a).filter(|&i| clues.root[i] == i) {
        if clues.clues[i] & !CMASK != cluevals[i] {
            errs = true;
            if let Some(errors) = errors.as_deref_mut() {
                if full[i] {
                    errors[i] |= DF_ERR_CLUE;
                }
            }
        }
    }

    // Each row, then each column: every digit once.
    let all = (1 << (w + 1)) - (1 << 1);
    for line in 0..2 * w {
        let at = |k: usize| if line < w { line * w + k } else { k * w + (line - w) };
        let (mut mask, mut errmask) = (0, 0);
        for k in 0..w {
            let bit = 1 << state.grid[at(k)];
            errmask |= mask & bit;
            mask |= bit;
        }

        if mask != all {
            errs = true;
            errmask &= !1;
            if let Some(errors) = errors.as_deref_mut() {
                for k in 0..w {
                    if errmask & (1 << state.grid[at(k)]) != 0 {
                        errors[at(k)] |= DF_ERR_LATIN;
                    }
                }
            }
        }
    }

    errs
}

pub struct Keen;

impl Game for Keen {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Keen";
    const WINHELP_TOPIC: &'static CStr = c"games.keen";
    const HTMLHELP_TOPIC: &'static CStr = c"keen";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = 48;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON | ffi::REQUIRE_NUMPAD;
    const HAS_PREFS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 6, diff: DIFF_NORMAL, multiplication_only: false }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        let mut name = format!("{}x{} {}", p.w, p.w, DIFF_NAMES[p.diff as usize]);
        if p.multiplication_only {
            name.push_str(", multiplication only");
        }
        Some((name, p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        let mut p = &string[digits(string)..];

        if let Some(rest) = p.strip_prefix(b"d") {
            p = rest;
            // A letter that is none of ours is a difficulty there is not.
            params.diff = DIFFCOUNT + 1;
            if let Some(&c) = p.first() {
                if let Some(i) = DIFF_CHARS.iter().position(|&d| d == c) {
                    params.diff = i as i32;
                }
                p = &p[1..];
            }
        }

        if p.first() == Some(&b'm') {
            params.multiplication_only = true;
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}", params.w);
        if full {
            ret.push('d');
            // (The C reads off the end of its table for a difficulty
            // there is not; here that is left as the bare `d`.)
            if let Some(&c) = usize::try_from(params.diff).ok().and_then(|d| DIFF_CHARS.get(d)) {
                ret.push(c as char);
            }
            if params.multiplication_only {
                ret.push('m');
            }
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Grid size", kw: None, value: format!("{}", params.w) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Normal:Hard:Extreme:Unreasonable",
                kws: None,
                selected: params.diff,
            },
            ConfigItem::Boolean { name: c"Multiplication only", kw: None, value: params.multiplication_only },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), diff: cfg.choice(1), multiplication_only: cfg.boolean(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 3 || params.w > 9 {
            return Some(c"Grid size must be between 3 and 9");
        }
        if params.diff >= DIFFCOUNT {
            return Some(c"Unknown difficulty rating");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let w = params.w as usize;
        let a = w * w;

        // Difficulty exceptions: 3x3 puzzles at difficulty Hard or
        // higher are currently not generable - the generator will spin
        // forever looking for puzzles of the appropriate difficulty. We
        // dial each of these down to the next lower difficulty.
        let diff = if w == 3 && params.diff > DIFF_NORMAL { DIFF_NORMAL } else { params.diff };

        let mut order: Vec<usize> = vec![0; a];
        let mut revorder = vec![0usize; a];
        let mut singletons = vec![0i32; a];
        let mut dsf = Dsf::new_min(a);
        let mut clues = vec![0i64; a];
        let mut cluevals = vec![0i64; a];
        let mut soln = vec![0u8; a];

        let grid = loop {
            // First construct a latin square to be the solution.
            let grid = latin_generate(w, rs);

            // Divide the grid into arbitrarily sized blocks, but so as
            // to arrange plenty of dominoes which can be SUB/DIV clues.
            // We do this by first placing dominoes at random for a
            // while, then tying the remaining singletons one by one
            // into neighbouring blocks.
            for (i, o) in order.iter_mut().enumerate() {
                *o = i;
            }
            rs.shuffle(&mut order);
            for (i, &o) in order.iter().enumerate() {
                revorder[o] = i;
            }
            singletons.fill(1);
            dsf.reinit();

            // The neighbours of a square that pass a test, and of those
            // the one earliest in the shuffled order.
            let best_neighbour = |i: usize, ok: &mut dyn FnMut(usize) -> bool| -> Option<usize> {
                let (x, y) = (i % w, i / w);
                let mut best: Option<usize> = None;
                let mut consider = |j: usize| {
                    if ok(j) && best.is_none_or(|b| revorder[j] < revorder[b]) {
                        best = Some(j);
                    }
                };
                if x > 0 {
                    consider(i - 1);
                }
                if x + 1 < w {
                    consider(i + 1);
                }
                if y > 0 {
                    consider(i - w);
                }
                if y + 1 < w {
                    consider(i + w);
                }
                best
            };

            // Place dominoes.
            for i in 0..a {
                if singletons[i] == 0 {
                    continue;
                }
                let best = best_neighbour(i, &mut |j| singletons[j] != 0);
                // When we find a potential domino, we place it with
                // probability 3/4, which seems to strike a decent
                // balance between plenty of dominoes and leaving enough
                // singletons to make interesting larger shapes.
                if let Some(best) = best {
                    if rs.upto(4) != 0 {
                        singletons[i] = 0;
                        singletons[best] = 0;
                        dsf.merge(i, best);
                    }
                }
            }

            // Fold in singletons.
            for i in 0..a {
                if singletons[i] == 0 {
                    continue;
                }
                let best = best_neighbour(i, &mut |j| dsf.size(j) < MAXBLK);
                if let Some(best) = best {
                    singletons[i] = 0;
                    singletons[best] = 0;
                    dsf.merge(i, best);
                }
            }

            // Quit and start again if we have any singletons left over
            // which we weren't able to do anything at all with.
            if singletons.iter().any(|&s| s != 0) {
                continue;
            }

            // Decide what would be acceptable clues for each block.
            //
            // Blocks larger than 2 have free choice of ADD or MUL;
            // blocks of size 2 can be anything in principle (except
            // that they can only be DIV if the two numbers have an
            // integer quotient, of course), but we rule out (or try to
            // avoid) some clues because they're of low quality.
            //
            // Hence, we iterate once over the grid, stopping at the
            // canonical element of every >2 block and the _non_-
            // canonical element of every 2-block; the latter means that
            // we can make our decision about a 2-block in the knowledge
            // of both numbers in it.
            //
            // We reuse the 'singletons' array (finished with in the
            // above loop) to hold information about which blocks are
            // suitable for what.
            for i in 0..a {
                singletons[i] = 0;
                let j = dsf.minimal(i);
                let k = dsf.size(j);
                if params.multiplication_only {
                    singletons[j] = F_MUL;
                } else if j == i && k > 2 {
                    singletons[j] |= F_ADD | F_MUL;
                } else if j != i && k == 2 {
                    // Fetch the two numbers and sort them into order.
                    let (p, q) = (grid[j].max(grid[i]) as i32, grid[j].min(grid[i]) as i32);
                    let wi = w as i32;

                    // Addition clues are always allowed, but we try to
                    // avoid sums of 3, 4, (2w-1) and (2w-2) if we can,
                    // because they're too easy - they only leave one
                    // option for the pair of numbers involved.
                    let v = p + q;
                    if v > 4 && v < 2 * wi - 2 {
                        singletons[j] |= F_ADD;
                    } else {
                        singletons[j] |= F_ADD << BAD_SHIFT;
                    }

                    // Multiplication clues: above Normal difficulty, we
                    // prefer (but don't absolutely insist on) clues of
                    // this type which leave multiple options open.
                    let v = p * q;
                    let n = (1..=wi).filter(|&k| v % k == 0 && v / k <= wi && v / k != k).count();
                    if n <= 2 && diff > DIFF_NORMAL {
                        singletons[j] |= F_MUL << BAD_SHIFT;
                    } else {
                        singletons[j] |= F_MUL;
                    }

                    // Subtraction: we completely avoid a difference of
                    // w-1.
                    if p - q < wi - 1 {
                        singletons[j] |= F_SUB;
                    }

                    // Division: for a start, the quotient must be an
                    // integer or the clue type is impossible. Also, we
                    // never use quotients strictly greater than w/2,
                    // because they're not only too easy but would even
                    // be solvable by the solver's own Easy mode.
                    if p % q == 0 && 2 * (p / q) <= wi {
                        singletons[j] |= F_DIV;
                    }
                }
            }

            // Actually choose a clue for each block, trying to keep the
            // numbers of each type even, and starting with the
            // preferred candidates for each type where possible.
            //
            // I'm sure there should be a faster algorithm for doing
            // this, but I can't be bothered: O(N^2) is good enough when
            // N is at most the number of dominoes that fits into a 9x9
            // square.
            rs.shuffle(&mut order);
            clues.fill(0);
            loop {
                let mut done_something = false;

                for (clue, good) in [(C_DIV, F_DIV), (C_SUB, F_SUB), (C_MUL, F_MUL), (C_ADD, F_ADD)] {
                    // The first block in the order that this kind of
                    // clue suits; failing that, the first it would do
                    // for.
                    let found = order
                        .iter()
                        .find(|&&j| singletons[j] & good != 0)
                        .or_else(|| order.iter().find(|&&j| singletons[j] & (good << BAD_SHIFT) != 0));
                    if let Some(&j) = found {
                        clues[j] = clue;
                        singletons[j] = 0;
                        done_something = true;
                    }
                }

                if !done_something {
                    break;
                }
            }

            // Having chosen the clue types, calculate the clue values.
            for i in 0..a {
                let j = dsf.minimal(i);
                let here = grid[i] as i64;
                if j == i {
                    cluevals[j] = here;
                } else {
                    match clues[j] {
                        C_ADD => cluevals[j] += here,
                        C_MUL => cluevals[j] *= here,
                        C_SUB => cluevals[j] = (cluevals[j] - here).abs(),
                        _ => {
                            let (d1, d2) = (cluevals[j], here);
                            cluevals[j] = if d1 == 0 || d2 == 0 { 0 } else { d2 / d1 + d1 / d2 };
                        }
                    }
                }
            }
            for i in 0..a {
                if dsf.minimal(i) == i {
                    clues[i] |= cluevals[i];
                }
            }

            // See if the game can be solved at the specified
            // difficulty level, but not at the one below.
            let puzzle = Clues::new(w as i32, &mut dsf, clues.clone());
            if diff > 0 {
                soln.fill(0);
                if solver(&puzzle, &mut soln, diff - 1) <= diff - 1 {
                    continue;
                }
            }
            soln.fill(0);
            if solver(&puzzle, &mut soln, diff) != diff {
                continue; // go round again
            }

            // I wondered if at this point it would be worth trying to
            // merge adjacent blocks together, to make the puzzle
            // gradually more difficult if it's currently easier than
            // specced, increasing the chance of a given generation run
            // being successful.
            //
            // It doesn't seem to be critical for the generation speed,
            // though, so for the moment I'm leaving it out.

            // We've got a usable puzzle!
            break grid;
        };

        // Encode the puzzle description.
        let mut desc = String::new();
        encode_block_structure(&mut desc, w as i32, &mut dsf);
        desc.push(',');
        for i in 0..a {
            if dsf.minimal(i) == i {
                desc.push(match clues[i] & CMASK {
                    C_ADD => 'a',
                    C_SUB => 's',
                    C_MUL => 'm',
                    _ => 'd',
                });
                let _ = write!(desc, "{}", clues[i] & !CMASK);
            }
        }

        // Encode the solution.
        assert!(soln == grid);
        let mut aux = String::with_capacity(a + 1);
        aux.push('S');
        aux.extend(soln.iter().map(|&d| (b'0' + d) as char));

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let w = params.w;
        let a = (w * w) as usize;
        let mut dsf = Dsf::new_min(a);

        // Verify that the block structure makes sense.
        let mut p = match parse_block_structure(desc, w, &mut dsf) {
            Ok(rest) => rest,
            Err(e) => return Some(e),
        };
        if p.first() != Some(&b',') {
            return Some(c"Expected ',' after block structure description");
        }
        p = &p[1..];

        // Verify that the right number of clues are given, and that
        // SUB and DIV clues don't apply to blocks of the wrong size.
        for i in 0..a {
            if dsf.minimal(i) != i {
                continue;
            }
            match p.first() {
                Some(b'a' | b'm') => {}
                Some(b'd' | b's') => {
                    if dsf.size(i) != 2 {
                        return Some(c"Subtraction and division blocks must have area 2");
                    }
                }
                None => return Some(c"Too few clues for block structure"),
                Some(_) => return Some(c"Unrecognised clue type"),
            }
            p = &p[1..];
            p = &p[digits(p)..];
        }
        if !p.is_empty() {
            return Some(c"Too many clues for block structure");
        }
        None
    }

    fn request_keys(params: &Params) -> (Vec<KeyLabel>, i32) {
        let mut keys: Vec<KeyLabel> = (0..params.w)
            .map(|i| KeyLabel {
                label: None,
                button: if i < 9 { b'1' as i32 + i } else { b'a' as i32 + i - 9 },
                needs_arrows: false,
            })
            .collect();
        keys.push(KeyLabel { label: None, button: 8, needs_arrows: false });
        keys.push(KeyLabel { label: Some("Mark".into()), button: b'M' as i32, needs_arrows: false });
        (keys, ffi::ANDROID_ARROWS_LEFT)
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let w = params.w;
        let a = (w * w) as usize;
        let mut dsf = Dsf::new_min(a);
        let mut p = parse_block_structure(desc, w, &mut dsf).expect("description was validated");
        assert!(p.first() == Some(&b','));
        p = &p[1..];

        let mut clues = vec![0i64; a];
        for (i, clue) in clues.iter_mut().enumerate() {
            if dsf.minimal(i) != i {
                continue;
            }
            let op = match p.first() {
                Some(b'a') => C_ADD,
                Some(b'm') => C_MUL,
                Some(b's') => C_SUB,
                Some(b'd') => C_DIV,
                _ => panic!("Bad description in new_game"),
            };
            p = &p[1..];
            // (A number too big for its bits runs into the operation's,
            // as in the C.)
            *clue = op | atol(p);
            p = &p[digits(p)..];
        }

        State {
            par: params.clone(),
            clues: Rc::new(Clues::new(w, &mut dsf, clues)),
            grid: vec![0; a],
            pencil: vec![0; a],
            completed: false,
            cheated: false,
        }
    }

    fn solve(orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }

        let mut soln = vec![0u8; orig.grid.len()];
        let ret = solver(&orig.clues, &mut soln, DIFFCOUNT - 1);

        if ret == DIFF_IMPOSSIBLE {
            Err(c"No solution exists for this puzzle")
        } else if ret == DIFF_AMBIGUOUS {
            Err(c"Multiple solutions exist for this puzzle")
        } else {
            let mut out = String::with_capacity(soln.len() + 1);
            out.push('S');
            out.extend(soln.iter().map(|&d| (b'0' + d) as char));
            Ok(out)
        }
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
        // We prevent pencil-mode highlighting of a filled square, unless
        // we're using the cursor keys. So if the user has just filled in
        // a square which we had a pencil-mode highlight in (by Undo, or
        // by Redo, or by Solve), then we cancel the highlight.
        if ui.hshow && ui.hpencil && !ui.hcursor && new.grid[(ui.hy * new.par.w + ui.hx) as usize] != 0 {
            ui.hshow = false;
            ui.hpencil = false;
        }
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if ui.hshow && button == ffi::CURSOR_SELECT {
            return if ui.hpencil { c"Ink" } else { c"Pencil" };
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
        let w = state.par.w;
        let button = button & !ffi::MOD_MASK;

        let (tx, ty) = match ds.filter(|ds| ds.tilesize > 0) {
            Some(ds) => (ds.square_at(x), ds.square_at(y)),
            None => (-1, -1),
        };

        if tx >= 0 && tx < w && ty >= 0 && ty < w {
            if button == ffi::LEFT_BUTTON {
                // A second tap on the highlighted square turns the
                // highlight to pencil and back.
                if tx == ui.hx && ty == ui.hy && ui.hshow {
                    ui.hpencil = !ui.hpencil;
                } else {
                    ui.hx = tx;
                    ui.hy = ty;
                    ui.hshow = true;
                }
                ui.hcursor = false;
                return Move::UiUpdate;
            }
            if button == ffi::RIGHT_BUTTON {
                // Pencil-mode highlighting for non filled squares.
                let empty = state.grid[(ty * w + tx) as usize] == 0;
                if empty && !(tx == ui.hx && ty == ui.hy && ui.hshow && ui.hpencil) {
                    ui.hpencil = true;
                    ui.hx = tx;
                    ui.hy = ty;
                    ui.hshow = true;
                } else {
                    ui.hshow = false;
                    ui.hpencil = false;
                }
                ui.hcursor = false;
                return Move::UiUpdate;
            }
        } else if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            ui.hshow = false;
            ui.hpencil = false;
            return Move::UiUpdate;
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            ui.hcursor = true;
            return move_cursor(button, &mut ui.hx, &mut ui.hy, w, w, false, Some(&mut ui.hshow));
        }
        if ui.hshow && button == ffi::CURSOR_SELECT {
            ui.hpencil = !ui.hpencil;
            ui.hcursor = true;
            return Move::UiUpdate;
        }

        let digit = button >= b'0' as i32 && button <= b'9' as i32 && button - b'0' as i32 <= w;
        let clear = button == ffi::CURSOR_SELECT2 || button == 8;
        if ui.hshow && (digit || clear) {
            let n = if clear { 0 } else { button - b'0' as i32 };
            let here = (ui.hy * w + ui.hx) as usize;

            // Can't make pencil marks in a filled square. This can only
            // become highlighted if we're using cursor keys.
            if ui.hpencil && state.grid[here] != 0 {
                return Move::Unused;
            }

            // If you ask to fill a square with what it already contains,
            // or blank it when it's already empty, that has no effect...
            if (!ui.hpencil || n == 0) && state.grid[here] as i32 == n && state.pencil[here] == 0 {
                // ... expect to remove the cursor in mouse mode.
                if !ui.hcursor && !ui.pencil_keep_highlight {
                    ui.hshow = false;
                    return Move::UiUpdate;
                }
                return Move::Unused;
            }

            let c = if ui.hpencil && n > 0 { 'P' } else { 'R' };
            let mv = format!("{c}{},{},{n}", ui.hx, ui.hy);

            if !ui.hcursor && !ui.pencil_keep_highlight {
                ui.hshow = false;
            }
            return Move::Make(mv);
        }

        if button == b'M' as i32 || button == b'm' as i32 {
            return Move::Make("M".into());
        }

        Move::Unused
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let w = from.par.w;
        let a = (w * w) as usize;

        match *mv.first()? {
            b'S' => {
                // The whole grid, a digit for each square.
                let digits = &mv[1..];
                if digits.len() != a || digits.iter().any(|&c| c < b'1' || c > b'0' + w as u8) {
                    return None;
                }
                let mut ret = from.clone();
                ret.completed = true;
                ret.cheated = true;
                for (g, &c) in ret.grid.iter_mut().zip(digits) {
                    *g = c - b'0';
                }
                ret.pencil.fill(0);
                Some(ret)
            }
            c @ (b'P' | b'R') => {
                // A pencil mark to turn over, or a number to put (0 for
                // none); whatever comes after the numbers is not looked
                // at.
                let (x, p) = scan_int(&mv[1..])?;
                let (y, p) = scan_int(p.strip_prefix(b",")?)?;
                let (n, _) = scan_int(p.strip_prefix(b",")?)?;
                if x < 0 || x >= w || y < 0 || y >= w || n < 0 || n > w {
                    return None;
                }
                let i = (y * w + x) as usize;

                let mut ret = from.clone();
                if c == b'P' && n > 0 {
                    ret.pencil[i] ^= 1 << n;
                } else {
                    ret.grid[i] = n as u8;
                    ret.pencil[i] = 0;

                    if !ret.completed && !check_errors(&ret, None) {
                        ret.completed = true;
                    }
                }
                Some(ret)
            }
            b'M' => {
                // Fill in absolutely all pencil marks everywhere. (I
                // wouldn't use this for actual play, but it's a handy
                // starting point when following through a set of
                // diagnostics output by the standalone solver.)
                let mut ret = from.clone();
                for (pencil, &g) in ret.pencil.iter_mut().zip(&ret.grid) {
                    if g == 0 {
                        *pencil = (1 << (w + 1)) - (1 << 1);
                    }
                }
                Some(ret)
            }
            _ => None,
        }
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let size = params.w * tilesize + 2 * (tilesize / 2);
        (size, size)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let bg = fe.default_colour();
        let mut set = |colour: i32, rgb: [f32; 3]| ret[colour as usize * 3..][..3].copy_from_slice(&rgb);

        set(COL_BACKGROUND, bg);
        set(COL_GRID, [0.0, 0.0, 0.0]);
        set(COL_BLOCK_BORDER, [0.0, 0.0, 0.0]);
        set(COL_USER, [0.0, 0.6 * bg[1], 0.0]);
        set(COL_HIGHLIGHT, [0.78 * bg[0], 0.78 * bg[1], 0.78 * bg[2]]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_PENCIL, [0.5 * bg[0], 0.5 * bg[1], bg[2]]);

        ret
    }

    fn new_drawstate(dr: &mut Drawing, state: &State) -> DrawState {
        let a = state.grid.len();
        DrawState {
            tilesize: 0,
            started: false,
            tiles: vec![-1; a],
            errors: vec![0; a],
            // The proper signs if the front end has them, or else the
            // ones every font has.
            minus_sign: dr.text_fallback(&[c"\u{2212}", c"-"]),
            times_sign: dr.text_fallback(&[c"\u{d7}", c"*"]),
            divide_sign: dr.text_fallback(&[c"\u{f7}", c"/"]),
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
        let w = state.par.w;
        let size = w * ds.tilesize + 2 * ds.border();
        let ge = ds.gridextra();

        if !ds.started {
            // Big containing rectangle.
            dr.rect(
                ds.coord(0) - ge,
                ds.coord(0) - ge,
                w * ds.tilesize + 1 + ge * 2,
                w * ds.tilesize + 1 + ge * 2,
                COL_GRID,
            );
            dr.update(0, 0, size, size);
            ds.started = true;
        }

        check_errors(state, Some(&mut ds.errors));

        let flashing =
            flash_time > 0.0 && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0);
        for y in 0..w {
            for x in 0..w {
                let i = (y * w + x) as usize;
                let mut tile = if state.grid[i] != 0 {
                    state.grid[i] as i64
                } else {
                    (state.pencil[i] as i64) << DF_PENCIL_SHIFT
                };

                if ui.hshow && ui.hx == x && ui.hy == y {
                    tile |= if ui.hpencil { DF_HIGHLIGHT_PENCIL } else { DF_HIGHLIGHT };
                }
                if flashing {
                    tile |= DF_HIGHLIGHT; // completion flash
                }
                tile |= ds.errors[i];

                if ds.tiles[i] != tile {
                    ds.tiles[i] = tile;
                    draw_tile(dr, ds, &state.clues, x, y, tile, state.par.multiplication_only);
                }
            }
        }

        outline_block_structure(dr, ds, &state.clues, COL_BLOCK_BORDER);
        dr.update(0, 0, size, size);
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
        let ge = ds.gridextra();
        let side = ds.tilesize - 1 - 2 * ge;
        ui.hshow.then(|| {
            (
                ds.border() + ui.hx * ds.tilesize + 1 + ge,
                ds.border() + ui.hy * ds.tilesize + 1 + ge,
                side,
                side,
            )
        })
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

fn draw_tile(dr: &mut Drawing, ds: &DrawState, clues: &Clues, x: i32, y: i32, tile: i64, only_one_op: bool) {
    let w = clues.w;
    let ts = ds.tilesize;
    let ge = ds.gridextra();
    let here = y * w + x;
    let draw_clue = clues.root[here as usize] == here as usize;

    let tx = ds.border() + x * ts + 1 + ge;
    let ty = ds.border() + y * ts + 1 + ge;

    // The square's own area, and what is cleared: that and the grid
    // lines between it and its neighbours in the same block.
    let (mut cx, mut cy) = (tx, ty);
    let (mut cw, mut ch) = (ts - 1 - 2 * ge, ts - 1 - 2 * ge);

    if x > 0 && clues.same_block(here, here - 1) {
        cx -= ge;
        cw += ge;
    }
    if x + 1 < w && clues.same_block(here, here + 1) {
        cw += ge;
    }
    if y > 0 && clues.same_block(here, here - w) {
        cy -= ge;
        ch += ge;
    }
    if y + 1 < w && clues.same_block(here, here + w) {
        ch += ge;
    }

    dr.clip(cx, cy, cw, ch);

    // background needs erasing
    dr.rect(cx, cy, cw, ch, if tile & DF_HIGHLIGHT != 0 { COL_HIGHLIGHT } else { COL_BACKGROUND });

    // pencil-mode highlight
    if tile & DF_HIGHLIGHT_PENCIL != 0 {
        dr.polygon(&[cx, cy, cx + cw / 2, cy, cx, cy + ch / 2], COL_HIGHLIGHT, COL_HIGHLIGHT);
    }

    // Draw the corners of thick lines in corner-adjacent squares, which
    // jut into this square by one pixel.
    if x > 0 && y > 0 && !clues.same_block(here, here - w - 1) {
        dr.rect(tx - ge, ty - ge, ge, ge, COL_BLOCK_BORDER);
    }
    if x + 1 < w && y > 0 && !clues.same_block(here, here - w + 1) {
        dr.rect(tx + ts - 1 - 2 * ge, ty - ge, ge, ge, COL_BLOCK_BORDER);
    }
    if x > 0 && y + 1 < w && !clues.same_block(here, here + w - 1) {
        dr.rect(tx - ge, ty + ts - 1 - 2 * ge, ge, ge, COL_BLOCK_BORDER);
    }
    if x + 1 < w && y + 1 < w && !clues.same_block(here, here + w + 1) {
        dr.rect(tx + ts - 1 - 2 * ge, ty + ts - 1 - 2 * ge, ge, ge, COL_BLOCK_BORDER);
    }

    // Draw the box clue.
    if draw_clue {
        let clue = clues.clues[here as usize];
        let (cluetype, clueval) = (clue & CMASK, clue & !CMASK);
        let size = clues.size[here as usize];
        // In multiplication-only puzzles it's pointless to display the
        // multiplication sign, and so is it for a block of one square.
        let sign = if size == 1 || only_one_op {
            ""
        } else {
            match cluetype {
                C_ADD => "+",
                C_SUB => &ds.minus_sign,
                C_MUL => &ds.times_sign,
                _ => &ds.divide_sign,
            }
        };
        dr.text(
            tx + ge * 2,
            ty + ge * 2 + ts / 4,
            ffi::FONT_VARIABLE,
            ts / 4,
            ffi::ALIGN_VNORMAL | ffi::ALIGN_HLEFT,
            if tile & DF_ERR_CLUE != 0 { COL_ERROR } else { COL_BLOCK_BORDER },
            &format!("{clueval}{sign}"),
        );
    }

    // new number needs drawing?
    if tile & DF_DIGIT_MASK != 0 {
        let mut buf = [0u8; 4];
        let text = (((tile & DF_DIGIT_MASK) as u8 + b'0') as char).encode_utf8(&mut buf);
        dr.text(
            tx + ts / 2,
            ty + ts / 2,
            ffi::FONT_VARIABLE,
            ts / 2,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            if tile & DF_ERR_LATIN != 0 { COL_ERROR } else { COL_USER },
            text,
        );
        dr.held(tx + ts / 2, ty + ts / 2, ts * 3 / 10, COL_USER, text);
    } else {
        // Count the pencil marks required.
        let marked = |i: i32| tile & (1i64 << (i as u32 + DF_PENCIL_SHIFT)) != 0;
        let npencil = (1..=w).filter(|&i| marked(i)).count() as i32;

        if npencil != 0 {
            let minph = 2;

            // Determine the bounding rectangle within which we're going
            // to put the pencil marks.
            // Start with the whole square.
            let pl = tx + ge;
            let pr = pl + ts - ge;
            let mut pt = ty + ge;
            let pb = pt + ts - ge;
            if draw_clue {
                // Make space for the clue text.
                pt += ts / 4;
            }

            // We arrange our pencil marks in a grid layout, with the
            // number of rows and columns adjusted to allow the maximum
            // font size.
            //
            // So now we work out what the grid size ought to be.
            let mut bestsize = 0.0f32;
            let mut pbest = 1;
            // Minimum is 3 columns.
            for pw in 3..npencil.max(4) {
                let ph = ((npencil + pw - 1) / pw).max(minph);
                let fw = (pr - pl) as f32 / pw as f32;
                let fh = (pb - pt) as f32 / ph as f32;
                let fs = if fw < fh { fw } else { fh };
                if fs > bestsize {
                    bestsize = fs;
                    pbest = pw;
                }
            }
            let pw = pbest;
            let ph = ((npencil + pw - 1) / pw).max(minph);

            // Now we've got our grid dimensions, work out the pixel
            // size of a grid element, and round it to the nearest
            // integer (so that we can use it as a font size).
            let fontsize = ((pr - pl) / pw).min((pb - pt) / ph);

            // Centre the resulting figure in the square.
            let pl = tx + (ts - fontsize * pw) / 2;
            let mut pt = ty + (ts - fontsize * ph) / 2;
            // And move it down a bit if it's collided with some clue
            // text.
            if draw_clue {
                pt = pt.max(ty + ge * 3 + ts / 4);
            }

            // Now actually draw the pencil marks.
            for (j, i) in (1..=w).filter(|&i| marked(i)).enumerate() {
                let (dx, dy) = (j as i32 % pw, j as i32 / pw);
                let mut buf = [0u8; 4];
                let text = ((i as u8 + b'0') as char).encode_utf8(&mut buf);
                dr.text(
                    pl + fontsize * (2 * dx + 1) / 2,
                    pt + fontsize * (2 * dy + 1) / 2,
                    ffi::FONT_VARIABLE,
                    fontsize,
                    ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                    COL_PENCIL,
                    text,
                );
            }
        }
    }

    dr.unclip();
    dr.update(cx, cy, cw, ch);
}

/// The outline of each block as a thick polygon: round it with the
/// block on the left hand, starting from its first square.
fn outline_block_structure(dr: &mut Drawing, ds: &DrawState, clues: &Clues, ink: i32) {
    let w = clues.w;
    let a = (w * w) as usize;
    let inside = |x: i32, y: i32, i: usize| {
        x >= 0 && x < w && y >= 0 && y < w && clues.root[(y * w + x) as usize] == i
    };
    let mut coords: Vec<i32> = Vec::with_capacity(4 * a);

    for i in (0..a).filter(|&i| clues.root[i] == i) {
        // Starting at the first square of the block, facing left, there
        // is certainly an edge ahead: nothing to the left of it or
        // above it is in the block.
        let (mut x, mut y) = (i as i32 % w, i as i32 / w);
        let (mut dx, mut dy) = (-1, 0);
        let (sx, sy, sdx, sdy) = (x, y, dx, dy);
        coords.clear();

        loop {
            // Advance to the next edge, by looking at the two squares
            // beyond it. If they're both outside the block, we turn
            // right (by leaving x,y the same and rotating dx,dy
            // clockwise); if they're both inside, we turn left (by
            // rotating dx,dy anticlockwise and contriving to leave x+dx,
            // y+dy unchanged); if one of each, we go straight on (and
            // may enforce by assertion that they're one of each the
            // _right_ way round).
            let mut nin = 0;
            nin += inside(x - dy + dx, y + dx + dy, i) as i32;
            nin += inside(x - dy, y + dx, i) as i32;

            if nin == 0 {
                // Turn right.
                (dx, dy) = (-dy, dx);
            } else if nin == 2 {
                // Turn left.
                x += dx;
                y += dy;
                (dx, dy) = (dy, -dx);
                x -= dx;
                y -= dy;
            } else {
                // Go straight on.
                x -= dy;
                y += dx;
            }

            // Now enforce by assertion that we ended up somewhere
            // sensible.
            assert!(inside(x, y, i));
            assert!(!inside(x + dx, y + dy, i));

            // Record the point we just went past at one end of the edge.
            // To do this, we translate (x,y) down and right by half a
            // unit (so they're describing a point in the _centre_ of the
            // square) and then translate back again in a manner rotated
            // by dy and dx.
            assert!(coords.len() + 1 < 4 * a);
            let cx = ((2 * x + 1) + dy + dx) / 2;
            let cy = ((2 * y + 1) - dx + dy) / 2;
            coords.push(ds.border() + cx * ds.tilesize);
            coords.push(ds.border() + cy * ds.tilesize);

            if x == sx && y == sy && dx == sdx && dy == sdy {
                break;
            }
        }

        dr.thick_polygon(3.0, &coords, -1, ink);
    }
}

crate::export_game!(keen, Keen);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the sums are marked.
// A tick lands in every cage, one after another, and then a gold star
// is stamped on the work.

use crate::celebrate as party;

const SCENE_MARKING: f32 = 2.0;

fn scene_length(_state: &State) -> f32 {
    SCENE_MARKING + 1.4
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    let w = state.par.w;
    if ts < 6.0 {
        return;
    }
    let clues = &state.clues;
    let cages = (0..(w * w) as usize).filter(|&i| clues.root[i] == i).count().max(1) as f32;
    let mut nth = 0.0;
    for i in 0..(w * w) as usize {
        if clues.root[i] != i {
            continue;
        }
        let at = SCENE_MARKING * nth / cages;
        nth += 1.0;
        if t < at {
            continue;
        }
        // The tick goes in the last square of the cage, clear of the
        // clue in the first, at the bottom right.
        let last = (0..(w * w) as usize).rev().find(|&j| clues.root[j] == i).unwrap_or(i);
        let (x, y) = ((last as i32 % w), (last as i32 / w));
        let land = party::ease_out(party::phase(t, at, at + 0.18));
        let big = ts * (0.34 + 0.3 * (1.0 - land));
        let (cx, cy) = (ds.coord(x) as f32 + ts * 0.72, ds.coord(y) as f32 + ts * 0.74);
        let thick = (ts / 9.0).max(1.5);
        dr.thick_line(thick, cx - big * 0.5, cy, cx - big * 0.15, cy + big * 0.35, party::GREEN);
        dr.thick_line(thick, cx - big * 0.15, cy + big * 0.35, cx + big * 0.5, cy - big * 0.45, party::GREEN);
    }

    // The star comes down large, turning, and settles in the corner.
    let side = w as f32 * ts;
    let (mid, corner) = (ds.coord(0) as f32 + side / 2.0, ds.coord(0) as f32 + side - ts * 0.55);
    let stamp = party::phase(t, SCENE_MARKING, SCENE_MARKING + 0.35);
    if stamp > 0.0 {
        let settle = party::ease_out(party::phase(t, SCENE_MARKING + 0.7, SCENE_MARKING + 1.2));
        let r = side * (0.9 - 0.52 * party::ease_out(stamp)) * (1.0 - settle) + ts * 0.5 * settle;
        let c = mid + (corner - mid) * settle;
        let turn = party::TURN * 0.2 * (1.0 - party::ease_out(stamp));
        party::star(dr, c, c, r * 1.08, turn, party::ORANGE);
        party::star(dr, c, c, r, turn, party::GOLD);
        party::burst(
            dr,
            mid,
            mid,
            side * 0.6,
            party::phase(t, SCENE_MARKING + 0.3, SCENE_MARKING + 1.1),
            22,
            5,
            party::GOLD,
        );
    }
    let size = w * ds.tilesize + 2 * ds.border();
    dr.update(0, 0, size, size);
}

pub static SCENE: party::Scene = crate::scene!(c"Keen", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_keen: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_keen) }
    }

    const KEYS: &str = "0123456789\u{8}Mm";

    /// A 3x3 puzzle with a clue of each kind and a block of one square.
    ///
    /// ```text
    ///   +-------+---+
    ///   | 1   2 | 3 |    3+     2-
    ///   +---+---+   |
    ///   | 2 | 3 | 1 |    6x  3/
    ///   |   |   +---+
    ///   | 3 | 1 | 2 |            2
    ///   +---+---+---+
    /// ```
    const SMALL: &str = "a_5ab_,a3s2m6d3a2";
    const SMALL_ANSWER: &str = "S123231312";

    fn params(text: &str) -> Params {
        let mut p = Keen::default_params();
        Keen::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Keen::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Keen::new_desc(&p, &mut rs, false);
        assert_eq!(Keen::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
        (make(c()), make(&keen))
    }

    fn game_of(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Keen::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Keen::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Keen::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("{mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            Move::Unused => panic!("unused"),
            Move::NoEffect => panic!("no effect"),
            Move::UiUpdate => panic!("only the display changed"),
        }
    }

    fn drawstate(w: usize, tilesize: i32) -> DrawState {
        DrawState {
            tilesize,
            started: false,
            tiles: vec![-1; w * w],
            errors: vec![0; w * w],
            minus_sign: "-".into(),
            times_sign: "*".into(),
            divide_sign: "/".into(),
        }
    }

    fn ui() -> Ui {
        Ui { hx: 0, hy: 0, hpencil: false, hshow: false, hcursor: false, pencil_keep_highlight: true }
    }

    /// How hard the solver finds a description, allowed everything.
    /// The blocks of a grid drawn as letters, a row at a time, as a
    /// description has them.
    fn blocks(w: i32, map: &str) -> String {
        let map: Vec<u8> = map.bytes().filter(|c| !c.is_ascii_whitespace()).collect();
        assert_eq!(map.len(), (w * w) as usize);
        let mut dsf = Dsf::new_min(map.len());
        for i in 0..map.len() {
            let first = map.iter().position(|&c| c == map[i]).unwrap();
            dsf.merge(first, i);
        }
        let mut out = String::new();
        encode_block_structure(&mut out, w, &mut dsf);
        out
    }

    fn grade(p: &str, desc: &str, maxdiff: i32) -> (i32, String) {
        let state = game_of(p, desc);
        let mut soln = vec![0u8; state.grid.len()];
        let diff = solver(&state.clues, &mut soln, maxdiff);
        (diff, soln.iter().map(|&d| (b'0' + d) as char).collect())
    }

    // ---- Against the C ----

    #[test]
    fn matches_c_on_presets() {
        let presets = [
            None,
            Some("4de"),
            Some("5de"),
            Some("5dem"),
            Some("6de"),
            Some("6dnm"),
            Some("6dh"),
            Some("6dx"),
            Some("6du"),
            Some("9dn"),
        ];
        for p in presets {
            for seed in 0..3 {
                compare(c(), &keen, p, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        // (Not 4x4 Unreasonable with multiplication only: there seem to
        // be next to none, and neither generator comes back.)
        for p in [
            "3de", "3dn", "3dh", "3du", "3dem", "3dnm", "4dn", "4dh", "4dx", "4du", "6dhm", "5dn", "5dh",
            "5dx", "5du", "7de", "7dn", "7dh", "7dnm", "8de", "8dn", "9de",
        ] {
            for seed in 0..2 {
                compare(c(), &keen, Some(p), &format!("other{seed}"), seed, 200, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("3de", 10),
            ("3dn", 10),
            ("3dh", 5),
            ("3du", 5),
            ("3dem", 5),
            ("4de", 20),
            ("4dn", 10),
            ("4dh", 10),
            ("4dx", 10),
            ("4du", 10),
            ("4dnm", 10),
            ("5de", 10),
            ("5dn", 10),
            ("5dh", 10),
            ("5dx", 10),
            ("5du", 10),
            ("5dhm", 10),
            ("6dn", 8),
            ("6dh", 8),
            ("6dx", 6),
            ("6du", 6),
            ("6dxm", 6),
            ("7dn", 4),
            ("7dh", 4),
            ("7dx", 3),
            ("7du", 3),
            ("8de", 3),
            ("8dn", 3),
            ("8dh", 2),
            ("8dx", 1),
            ("9de", 2),
            ("9dn", 2),
            ("9dh", 1),
            ("9dnm", 1),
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
            "6dn", "5", "3", "2", "9", "10", "0", "-4", "5de", "5dh", "5dx", "5du", "5dq", "5d", "3du",
            "9du", "x", "6x6", "5dem", "5m", "5dm", "5dqm", "5denm", "m",
        ] {
            for full in [false, true] {
                let ours = Keen::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let descs: [&[u8]; 44] = [
            SMALL.as_bytes(),
            b"",
            b",",
            b"a_5ab_",
            b"a_5ab_,",
            b"a_5ab_,a3s2m6d3",
            b"a_5ab_,a3s2m6d3a2a1",
            b"a_5ab_,a3s2m6d3a2,",
            b"a_5ab_,a3s2m6d3x2",
            b"a_5ab_,a3s2m6d3s2",
            b"a_5ab_,a3s2m6d3d2",
            b"a_5ab_,3a2s6m3d2a",
            b"a_5ab_,asmda",
            b"a_5ab_,a003s2m6d3a2",
            b"a_5ab_,a3 s2m6d3a2",
            b"a_5ab_,A3S2M6D3A2",
            b"a_5ab_ a3s2m6d3a2",
            b"a_5ab,a3s2m6d3a2",
            b"a_5ab__,a3s2m6d3a2",
            b"a_5ab_a,a3s2m6d3a2",
            b"a_____ab_,a3s2m6d3a2",
            b"a_2_3ab_,a3s2m6d3a2",
            b"a_1_4ab_,a3s2m6d3a2",
            b"a_0_5ab_,a3s2m6d3a2",
            b"a_6ab_,a3s2m6d3a2",
            b"a_99ab_,a3s2m6d3a2",
            b"A_5ab_,a3s2m6d3a2",
            b"a-5ab_,a3s2m6d3a2",
            b"5a_ab_,a3s2m6d3a2",
            // One block of everything; every square its own block.
            b"l,a18",
            b"l,m46656",
            b"l,s1",
            b"_13,a1a2a3a2a3a1a3a1a2",
            b"_13,m1m2m3m2m3m1m3m1m2",
            b"_13,a1a2a3a2a3a1a3a1",
            b"_12,a1a2a3a2a3a1a3a1a2",
            b"_14,a1a2a3a2a3a1a3a1a2",
            // z is 25 with no edge after; 4x4 has 24 edges inside.
            b"x,a40",
            b"y,a40",
            b"z,a40",
            b"m,a18",
            b"k,a18",
            b"l2,a18",
            b"_13",
        ];
        for p in ["3de", "4de"] {
            for desc in descs {
                let ours = Keen::validate_desc(&params(p), desc).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_desc(p, desc), "{p} {:?}", String::from_utf8_lossy(desc));
            }
        }
    }

    #[test]
    fn every_kind_of_description_error_is_reported() {
        let p = params("3de");
        let err = |desc: &str| Keen::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(err(SMALL), None);
        assert_eq!(err("a-5ab_,a3s2m6d3a2"), Some("Invalid character in game description"));
        assert_eq!(err("a_6ab_,a3s2m6d3a2"), Some("Too much data in block structure specification"));
        assert_eq!(err("a_5ab,a3s2m6d3a2"), Some("Not enough data in block structure specification"));
        assert_eq!(err("a_5ab_"), Some("Expected ',' after block structure description"));
        assert_eq!(err("l,s1"), Some("Subtraction and division blocks must have area 2"));
        assert_eq!(err("a_5ab_,a3s2m6d3"), Some("Too few clues for block structure"));
        assert_eq!(err("a_5ab_,a3s2m6d3x2"), Some("Unrecognised clue type"));
        assert_eq!(err("a_5ab_,a3s2m6d3a2a1"), Some("Too many clues for block structure"));
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        for (p, desc) in [
            ("3de", SMALL),
            // Every square its own block: the answer is given away.
            ("3de", "_13,a1a2a3a2a3a1a3a1a2"),
            ("3de", "_13,m1m2m3m2m3m1m3m1m2"),
            // One block of the whole grid: any Latin square will do.
            ("3de", "l,a18"),
            ("3de", "l,m46656"),
            // A sum no Latin square has, and a product.
            ("3de", "l,a17"),
            ("3de", "l,m7"),
            // Clues that cannot be met: two squares in a line adding to
            // 2, a difference of 3, a quotient of 5.
            ("3de", "a_5ab_,a2s2m6d3a2"),
            ("3de", "a_5ab_,a3s3m6d3a2"),
            ("3de", "a_5ab_,a3s2m6d5a2"),
            // A difference of 0 (the two squares the same, which a line
            // does not allow) and a product of 0.
            ("3de", "a_5ab_,a3s0m6d3a2"),
            ("3de", "a_5ab_,a3s2m0d3a2"),
            // A clue for a single square that is out of range.
            ("3de", "a_5ab_,a3s2m6d3a7"),
            // Two answers.
            ("3de", "a_5ab_,a3s2m6s2a2"),
            ("4dn", "_25,a1a2a3a4a2a1a4a3a3a4a1a2a4a3a2a1"),
            ("4dn", "x,a40"),
            ("4dn", &format!("{},m24m24m24m24", blocks(4, "aabb aabb ccdd ccdd"))),
            ("4dn", &format!("{},a7a33", blocks(4, "aabb bbbb bbbb bbbb"))),
        ] {
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None, "{p} {desc}");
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

    // ---- Parameters ----

    #[test]
    fn parameters_read_back_as_written() {
        for text in ["6dn", "4de", "5dem", "9du", "7dxm", "3dh"] {
            assert_eq!(Keen::encode_params(&params(text), true), text);
        }
        assert_eq!(Keen::encode_params(&params("5dem"), false), "5");
        // A difficulty that there is not is kept as one.
        assert_eq!(params("5dq").diff, DIFFCOUNT + 1);
        assert_eq!(params("5d").diff, DIFFCOUNT + 1);
        // No difficulty leaves the one there was; m asks for
        // multiplication only, with a difficulty or without.
        assert_eq!(params("7").diff, DIFF_NORMAL);
        assert!(params("7m").multiplication_only);
        assert!(params("7dhm").multiplication_only);
        assert!(!params("7dh").multiplication_only);

        let names: Vec<String> = (0..).map_while(Keen::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(names.len(), 10);
        assert_eq!(names[0], "4x4 Easy");
        assert_eq!(names[2], "5x5 Easy, multiplication only");
        assert_eq!(names[9], "9x9 Normal");
        assert!(Keen::fetch_preset(10).is_none());
        assert!(Keen::fetch_preset(-1).is_none());
    }

    // ---- Blocks as text ----

    /// The blocks of a description, as the first square of each square's.
    fn roots(p: &str, desc: &str) -> Vec<usize> {
        game_of(p, desc).clues.root.clone()
    }

    #[test]
    fn blocks_read_as_written() {
        assert_eq!(roots("3de", SMALL), [0, 0, 2, 3, 4, 2, 3, 4, 8]);
        // Every edge there: a run of 13 with the one after the last.
        assert_eq!(roots("3de", "_13,a1a2a3a2a3a1a3a1a2"), [0, 1, 2, 3, 4, 5, 6, 7, 8]);
        // None: twelve edges missing, then the last.
        assert_eq!(roots("3de", "l,a18"), [0; 9]);
        // A count and the letters spelt out are the same thing.
        assert_eq!(roots("3de", "a_____ab_,a3s2m6d3a2"), roots("3de", SMALL));
        assert_eq!(roots("3de", "a_2_3ab_,a3s2m6d3a2"), roots("3de", SMALL));

        // Written back, each comes out in the shortest form.
        for (p, desc) in
            [("3de", SMALL), ("3de", "_13,a1a2a3a2a3a1a3a1a2"), ("3de", "l,a18"), ("4de", "x,a40")]
        {
            let w = params(p).w;
            let a = (w * w) as usize;
            let mut dsf = Dsf::new_min(a);
            let rest = parse_block_structure(desc.as_bytes(), w, &mut dsf).unwrap();
            assert_eq!(rest[0], b',');
            let mut out = String::new();
            encode_block_structure(&mut out, w, &mut dsf);
            assert_eq!(out, desc.split(',').next().unwrap(), "{desc}");
        }

        // More than 25 edges missing in a run needs a z: 6x6 as one
        // block has 60.
        let mut dsf = Dsf::new_min(36);
        for i in 1..36 {
            dsf.merge(0, i);
        }
        let mut out = String::new();
        encode_block_structure(&mut out, 6, &mut dsf);
        assert_eq!(out, "zzj");
        let mut back = Dsf::new_min(36);
        assert_eq!(parse_block_structure(b"zzj,", 6, &mut back), Ok(&b","[..]));
        assert_eq!(back.size(0), 36);
        assert_eq!(parse_block_structure(b"z2j,", 6, &mut back), Ok(&b","[..]));
        assert_eq!(back.size(0), 36);
        // (`y` is 25 and then an edge: one too few here.)
        assert!(parse_block_structure(b"yyj,", 6, &mut back).is_err());
        // The C reads it the same.
        assert_eq!(c_validate_desc("6de", b"zzj,a126"), None);
        assert_eq!(Keen::validate_desc(&params("6de"), b"zzj,a126"), None);
    }

    #[test]
    fn generated_blocks_survive_the_round_trip() {
        for (p, seed) in [("5dn", "a"), ("7dn", "b"), ("9de", "c"), ("9dn", "d")] {
            let (desc, _) = rust_desc(p, seed);
            let state = game_of(p, &desc);
            let w = state.par.w;
            let a = (w * w) as usize;
            let mut dsf = Dsf::new_min(a);
            parse_block_structure(desc.as_bytes(), w, &mut dsf).unwrap();
            let mut out = String::new();
            encode_block_structure(&mut out, w, &mut dsf);
            assert_eq!(out, desc.split(',').next().unwrap());
        }
    }

    // ---- Solver ----

    #[test]
    fn solver_grades_the_small_puzzle() {
        // (Asked for more than the easy method, the solver leaves it out,
        // the normal one doing all it does: so the grade depends on the
        // most that was allowed.)
        assert_eq!(grade("3de", SMALL, DIFF_UNREASONABLE), (DIFF_NORMAL, SMALL_ANSWER[1..].into()));
        assert_eq!(grade("3de", SMALL, DIFF_EASY), (DIFF_EASY, SMALL_ANSWER[1..].into()));
        // Every square its own block.
        assert_eq!(grade("3de", "_13,a1a2a3a2a3a1a3a1a2", DIFF_EASY).0, DIFF_EASY);
        // One block: stuck without guessing, several answers with it.
        assert_eq!(grade("3de", "l,a18", DIFF_EXTREME).0, crate::latin::DIFF_UNFINISHED);
        assert_eq!(grade("3de", "l,a18", DIFF_UNREASONABLE).0, DIFF_AMBIGUOUS);
        // A sum that cannot be made.
        assert_eq!(grade("3de", "l,a17", DIFF_UNREASONABLE).0, DIFF_IMPOSSIBLE);
        assert_eq!(grade("3de", "a_5ab_,a2s2m6d3a2", DIFF_EASY).0, DIFF_IMPOSSIBLE);
        assert_eq!(grade("3de", "a_5ab_,a3s2m6d5a2", DIFF_EASY).0, DIFF_IMPOSSIBLE);
        // A quotient of 0 has no answer (and does not upset anything).
        assert_eq!(grade("3de", "a_5ab_,a3s2m6d0a2", DIFF_UNREASONABLE).0, DIFF_IMPOSSIBLE);
    }

    #[test]
    fn a_grid_that_fits_the_lines_must_fit_the_clues_too() {
        // 4x4 in four 2x2 blocks, each holding all four digits: many
        // answers, found only by guessing, and each guess is checked
        // against the clues.
        let desc = &format!("{},m24m24m24m24", blocks(4, "aabb aabb ccdd ccdd"));
        let (diff, _) = grade("4dn", desc, DIFF_UNREASONABLE);
        assert_eq!(diff, DIFF_AMBIGUOUS);
        // The first of them fits every clue.
        let state = game_of("4dn", desc);
        let mut soln = vec![0u8; 16];
        solver(&state.clues, &mut soln, DIFF_UNREASONABLE);
        let mut done = state.clone();
        done.grid = soln;
        assert!(!check_errors(&done, None));
    }

    #[test]
    fn each_method_reads_a_clue_its_own_way() {
        // A domino in the top row of a 4x4 that adds to 7: 3 and 4. The
        // easy method learns that both squares are 3 or 4; so does the
        // normal one, there being nothing to tell them apart; and the
        // hard one that the rest of the row has neither.
        let desc = &format!("{},a7a33", blocks(4, "aabb bbbb bbbb bbbb"));
        // (Check the blocks are what was meant.)
        let state = game_of("4dn", desc);
        assert_eq!(state.clues.root[..4], [0, 0, 2, 2]);
        assert_eq!(state.clues.size[0], 2);
        assert_eq!(state.clues.size[2], 14);

        let run = |diff: i32| -> LatinSolver {
            let mut ctx = SolverCtx {
                w: 4,
                diff,
                nboxes: 2,
                boxes: vec![0, 2, 16],
                boxlist: {
                    // Column by column numbering: (x, y) is x * 4 + y.
                    let mut list = vec![0, 4];
                    list.extend((0..16).filter(|&s| s != 0 && s != 4));
                    list
                },
                whichbox: (0..16).map(|s| if s == 0 || s == 4 { 0 } else { 1 }).collect(),
                clues: vec![C_ADD | 7, C_ADD | 33],
                dscratch: vec![0; 17],
                iscratch: vec![0; 17],
            };
            let mut solver = LatinSolver::new(&[0; 16], 4).unwrap();
            ctx.common(&mut solver, diff);
            solver
        };
        let cands = |s: &LatinSolver, x: usize, y: usize| -> Vec<usize> {
            (1..=4).filter(|&n| s.cube(x, y, n)).collect()
        };

        for diff in [DIFF_EASY, DIFF_NORMAL] {
            let s = run(diff);
            assert_eq!(cands(&s, 0, 0), [3, 4]);
            assert_eq!(cands(&s, 1, 0), [3, 4]);
            // The rest of the grid is one block adding to 33, which is
            // three whole rows and 3 more: the easy method, looking only
            // at which digits a block can hold, makes nothing of that,
            // and the normal one sees where the 1 and 2 must go.
            let rest = if diff == DIFF_EASY { vec![1, 2, 3, 4] } else { vec![1, 2] };
            assert_eq!(cands(&s, 2, 0), rest, "at {diff}");
            assert_eq!(cands(&s, 2, 1), [1, 2, 3, 4], "at {diff}");
        }
        let s = run(DIFF_HARD);
        assert_eq!(cands(&s, 0, 0), [1, 2, 3, 4], "the hard method leaves the block itself alone");
        assert_eq!(cands(&s, 2, 0), [1, 2]);
        assert_eq!(cands(&s, 3, 0), [1, 2]);
        assert_eq!(cands(&s, 2, 1), [1, 2, 3, 4]);
    }

    #[test]
    fn solve_gives_the_whole_answer_or_says_why_not() {
        let state = game_of("3de", SMALL);
        assert_eq!(Keen::solve(&state, &state, None).unwrap(), SMALL_ANSWER);
        // What has been filled in wrongly does not get in the way.
        let wrong = played(&played(&state, "R0,0,3"), "R1,1,1");
        assert_eq!(Keen::solve(&state, &wrong, None).unwrap(), SMALL_ANSWER);
        // The generator's answer is used when there is one.
        assert_eq!(Keen::solve(&state, &state, Some(b"S312123231")).unwrap(), "S312123231");

        let none = game_of("3de", "l,a17");
        assert_eq!(
            Keen::solve(&none, &none, None).unwrap_err().to_str().unwrap(),
            "No solution exists for this puzzle"
        );
        let many = game_of("3de", "l,a18");
        assert_eq!(
            Keen::solve(&many, &many, None).unwrap_err().to_str().unwrap(),
            "Multiple solutions exist for this puzzle"
        );
    }

    // ---- Generator ----

    #[test]
    fn generated_puzzles_are_what_was_asked_for() {
        for (p, seeds) in [
            ("3de", 4),
            ("3dn", 4),
            ("4de", 6),
            ("4dn", 6),
            ("4dh", 4),
            ("5dn", 6),
            ("5dx", 4),
            ("5du", 4),
            ("6dn", 4),
            ("6dh", 4),
            ("6dnm", 4),
            ("7dn", 3),
            ("8dn", 2),
            ("9dn", 2),
        ] {
            let par = params(p);
            let w = par.w as usize;
            for seed in 0..seeds {
                let (desc, aux) = rust_desc(p, &format!("gen{seed}"));
                let state = game_of(p, &desc);
                let clues = &state.clues;

                // No block of one square, none of more than six, and
                // differences and quotients only on dominoes.
                for i in (0..w * w).filter(|&i| clues.root[i] == i) {
                    let size = clues.size[i];
                    assert!((2..=MAXBLK).contains(&size), "{desc}: block of {size}");
                    let op = clues.clues[i] & CMASK;
                    if op == C_SUB || op == C_DIV {
                        assert_eq!(size, 2, "{desc}");
                    }
                    if par.multiplication_only {
                        assert_eq!(op, C_MUL, "{desc}");
                    }
                }

                // The answer fits, and finishes the puzzle.
                let solved = played(&state, &aux);
                assert!(!check_errors(&solved, None), "{desc}");

                // It needs the methods of its level, and no more.
                let (diff, soln) = grade(p, &desc, par.diff);
                assert_eq!(diff, par.diff, "{p} {desc}");
                assert_eq!(soln, aux[1..]);
                if par.diff > 0 {
                    assert!(grade(p, &desc, par.diff - 1).0 > par.diff - 1, "{p} {desc}");
                }
            }
        }
    }

    #[test]
    fn three_by_three_is_never_harder_than_normal() {
        for seed in 0..5 {
            let seed = format!("small{seed}");
            assert_eq!(rust_desc("3du", &seed), rust_desc("3dn", &seed));
            assert_eq!(rust_desc("3dh", &seed), rust_desc("3dn", &seed));
        }
    }

    // ---- Play ----

    #[test]
    fn numbers_go_in_and_finish_the_puzzle() {
        let start = game_of("3de", SMALL);
        let mut state = start.clone();
        for (i, c) in SMALL_ANSWER[1..].bytes().enumerate() {
            assert!(!state.completed);
            state = played(&state, &format!("R{},{},{}", i % 3, i / 3, c - b'0'));
        }
        assert!(state.completed && !state.cheated);
        assert_eq!(Keen::status(&state), 1);
        assert_eq!(Keen::flash_length(&start, &state, 1, &mut ui()), FLASH_TIME);

        // Once completed, it stays so.
        let after = played(&state, "R0,0,0");
        assert!(after.completed);
        assert_eq!(Keen::flash_length(&state, &after, 1, &mut ui()), 0.0);

        // Solve finishes it without the flash.
        let solved = played(&start, SMALL_ANSWER);
        assert!(solved.completed && solved.cheated);
        assert_eq!(Keen::flash_length(&start, &solved, 1, &mut ui()), 0.0);
        // (Even with the wrong numbers: the move is taken at its word.)
        let wrong = played(&start, "S111111111");
        assert!(wrong.completed && wrong.cheated);
    }

    #[test]
    fn errors_are_flagged_on_the_squares_at_fault() {
        let state = game_of("3de", SMALL);
        let errors = |s: &State| {
            let mut e = vec![0i64; 9];
            assert!(check_errors(s, Some(&mut e)));
            e
        };

        // Nothing wrong, only unfinished.
        assert_eq!(errors(&state), [0; 9]);

        // The same number twice in a row: the later one is flagged, and
        // so is the first... both have the digit that repeats.
        let s = played(&played(&state, "R0,1,2"), "R2,1,2");
        let e = errors(&s);
        assert_eq!(e[3] & DF_ERR_LATIN, DF_ERR_LATIN);
        assert_eq!(e[5] & DF_ERR_LATIN, DF_ERR_LATIN);
        assert_eq!(e[4], 0);
        // And in a column.
        let s = played(&played(&state, "R1,0,3"), "R1,2,3");
        let e = errors(&s);
        assert_eq!((e[1] & DF_ERR_LATIN, e[7] & DF_ERR_LATIN), (DF_ERR_LATIN, DF_ERR_LATIN));

        // A block that is full and does not come to its clue: on its
        // first square. Half full, it is not flagged yet.
        let s = played(&state, "R0,0,2");
        assert_eq!(errors(&s), [0; 9]);
        let s = played(&s, "R1,0,3");
        assert_eq!(errors(&s)[0], DF_ERR_CLUE);
        // Each kind of clue: 2-, 6x, 3/ and the single 2.
        let s = played(&played(&state, "R2,0,3"), "R2,1,2");
        assert_eq!(errors(&s)[2], DF_ERR_CLUE);
        let s = played(&played(&state, "R2,0,1"), "R2,1,3");
        assert_eq!(errors(&s)[2], 0, "a difference either way round");
        let s = played(&played(&state, "R0,1,1"), "R0,2,3");
        assert_eq!(errors(&s)[3], DF_ERR_CLUE);
        let s = played(&played(&state, "R1,1,1"), "R1,2,2");
        assert_eq!(errors(&s)[4], DF_ERR_CLUE);
        let s = played(&played(&state, "R1,1,1"), "R1,2,3");
        assert_eq!(errors(&s)[4], 0, "a quotient either way round");
        let s = played(&state, "R2,2,3");
        assert_eq!(errors(&s)[8], DF_ERR_CLUE);
    }

    #[test]
    fn pencil_marks_turn_over_and_go_when_a_number_is_put() {
        let state = game_of("3de", SMALL);
        let s = played(&played(&state, "P1,2,2"), "P1,2,3");
        assert_eq!(s.pencil[7], 0b1100);
        let s = played(&s, "P1,2,2");
        assert_eq!(s.pencil[7], 0b1000);
        let s = played(&s, "R1,2,1");
        assert_eq!((s.grid[7], s.pencil[7]), (1, 0));

        // Mark fills in every mark in every empty square.
        let s = played(&s, "M");
        assert_eq!(s.pencil[0], 0b1110);
        assert_eq!(s.pencil[7], 0);
    }

    #[test]
    fn moves_that_make_no_sense_are_refused() {
        let state = game_of("3de", SMALL);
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
            "X",
            "r0,0,1",
            "H",
        ] {
            assert!(Keen::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // Whatever follows the numbers is not looked at.
        assert!(Keen::execute_move(&state, b"R0,0,1junk").is_some());
        assert!(Keen::execute_move(&state, b"Mjunk").is_some());
    }

    // ---- Mouse and keys ----

    #[test]
    fn a_tap_highlights_and_a_second_tap_pencils() {
        let state = played(&game_of("3de", SMALL), "R1,1,3");
        let ds = drawstate(3, 48);
        let mut ui = ui();
        let centre = |x: i32| ds.coord(x) + 24;
        let tap = |ui: &mut Ui, x: i32, y: i32, button: i32| {
            assert!(matches!(
                Keen::interpret_move(&state, ui, Some(&ds), centre(x), centre(y), button),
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
            Keen::interpret_move(&state, &mut ui, Some(&ds), 2, 2, ffi::LEFT_BUTTON),
            Move::UiUpdate
        ));
        assert!(!ui.hshow);
        // The edges of the grid: the first and last pixel of a square.
        assert_eq!((ds.square_at(23), ds.square_at(24), ds.square_at(71), ds.square_at(72)), (-1, 0, 0, 1));
        assert_eq!(ds.square_at(0), -1);
    }

    #[test]
    fn keys_put_numbers_and_marks() {
        let state = game_of("3de", SMALL);
        let mut ui = ui();
        let key =
            |ui: &mut Ui, state: &State, button: i32| Keen::interpret_move(state, ui, None, 0, 0, button);

        // Nothing highlighted: numbers do nothing.
        assert!(matches!(key(&mut ui, &state, '1' as i32), Move::Unused));
        // An arrow shows the cursor and moves it.
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_RIGHT), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hcursor), (1, 0, true, true));

        assert_eq!(made(key(&mut ui, &state, '3' as i32)), "R1,0,3");
        assert!(ui.hshow, "the keyboard cursor stays");
        // Too big for the grid.
        assert!(matches!(key(&mut ui, &state, '4' as i32), Move::Unused));
        // Clearing an empty square with no marks is nothing.
        assert!(matches!(key(&mut ui, &state, 8), Move::Unused));
        assert!(matches!(key(&mut ui, &state, '0' as i32), Move::Unused));
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_SELECT2), Move::Unused));
        // With marks it clears them.
        let marked = played(&state, "P1,0,2");
        assert_eq!(made(key(&mut ui, &marked, 8)), "R1,0,0");
        assert_eq!(made(key(&mut ui, &marked, ffi::CURSOR_SELECT2)), "R1,0,0");
        // The same number again is nothing.
        let filled = played(&state, "R1,0,3");
        assert!(matches!(key(&mut ui, &filled, '3' as i32), Move::Unused));
        assert_eq!(made(key(&mut ui, &filled, '1' as i32)), "R1,0,1");

        // Select turns the cursor to pencil and back.
        assert_eq!(Keen::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "Pencil");
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert!(ui.hpencil);
        assert_eq!(Keen::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "Ink");
        assert_eq!(made(key(&mut ui, &state, '3' as i32)), "P1,0,3");
        // No pencil in a filled square.
        assert!(matches!(key(&mut ui, &filled, '2' as i32), Move::Unused));
        // Pencil and clear is a plain clear.
        assert_eq!(made(key(&mut ui, &marked, 8)), "R1,0,0");

        // Mark, in either case, cursor or none.
        assert_eq!(made(key(&mut ui, &state, 'M' as i32)), "M");
        ui.hshow = false;
        assert_eq!(made(key(&mut ui, &state, 'm' as i32)), "M");
        assert_eq!(Keen::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "");

        let (keys, arrows) = Keen::request_keys(&params("5"));
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT);
        let buttons: String = keys.iter().map(|k| char::from_u32(k.button as u32).unwrap()).collect();
        assert_eq!(buttons, "12345\u{8}M");
        assert_eq!(keys[6].label.as_deref(), Some("Mark"));
    }

    #[test]
    fn the_highlight_can_go_after_each_number() {
        let state = game_of("3de", SMALL);
        let ds = drawstate(3, 48);
        let mut ui = Ui { pencil_keep_highlight: false, ..ui() };
        let at = ds.coord(1) + 24;

        // Put there with the mouse, it goes once a number is entered.
        Keen::interpret_move(&state, &mut ui, Some(&ds), at, at, ffi::LEFT_BUTTON);
        assert_eq!(made(Keen::interpret_move(&state, &mut ui, None, 0, 0, '2' as i32)), "R1,1,2");
        assert!(!ui.hshow);
        // Even when the number changes nothing.
        Keen::interpret_move(&state, &mut ui, Some(&ds), at, at, ffi::LEFT_BUTTON);
        assert!(matches!(Keen::interpret_move(&state, &mut ui, None, 0, 0, 8), Move::UiUpdate));
        assert!(!ui.hshow);
        // The keyboard cursor stays whatever the setting.
        Keen::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_DOWN);
        assert_eq!(made(Keen::interpret_move(&state, &mut ui, None, 0, 0, '2' as i32)), "R1,2,2");
        assert!(ui.hshow);

        let prefs = Keen::get_prefs(&ui);
        assert_eq!(prefs.len(), 1);
        assert!(matches!(&prefs[0], ConfigItem::Boolean { value: false, .. }));
    }

    #[test]
    fn a_pencil_highlight_goes_when_its_square_fills() {
        let state = game_of("3de", SMALL);
        let filled = played(&state, "R1,1,2");

        let mut ui = Ui { hx: 1, hy: 1, hshow: true, hpencil: true, ..ui() };
        Keen::changed_state(&mut ui, Some(&state), &filled);
        assert_eq!((ui.hshow, ui.hpencil), (false, false));
        // Not the keyboard cursor, nor a plain highlight.
        let mut ui = Ui { hx: 1, hy: 1, hshow: true, hpencil: true, hcursor: true, ..self::ui() };
        Keen::changed_state(&mut ui, Some(&state), &filled);
        assert!(ui.hshow && ui.hpencil);
        let mut ui = Ui { hx: 1, hy: 1, hshow: true, ..self::ui() };
        Keen::changed_state(&mut ui, Some(&state), &filled);
        assert!(ui.hshow);
    }

    #[test]
    fn the_board_is_squares_with_half_a_square_round_them() {
        assert_eq!(Keen::compute_size(&params("4"), 48, None), (48 * 4 + 48, 48 * 4 + 48));
        assert_eq!(Keen::compute_size(&params("7"), 15, None), (15 * 7 + 14, 15 * 7 + 14));

        let state = game_of("3de", SMALL);
        let ds = drawstate(3, 48);
        let ui = Ui { hx: 2, hy: 1, hshow: true, ..ui() };
        // Inside the grid lines, which are a pixel thick, or two from
        // 64 pixels a square.
        assert_eq!(Keen::cursor_location(&ui, &ds, &state, &params("3de")), Some((122, 74, 45, 45)));
        let big = drawstate(3, 64);
        assert_eq!(
            Keen::cursor_location(&ui, &big, &state, &params("3de")),
            Some((32 + 128 + 3, 32 + 64 + 3, 59, 59))
        );
        assert_eq!(Keen::cursor_location(&self::ui(), &ds, &state, &params("3de")), None);
    }
}
