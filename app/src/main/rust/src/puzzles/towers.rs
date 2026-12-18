//! Towers: a Latin square of tower heights, with clues round the edge
//! saying how many towers can be seen from there.
//!
//! Ported from `towers.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::latin::{
    latin_generate, latin_solver, LatinSolver, LatinUser, Levels, DIFF_AMBIGUOUS, DIFF_IMPOSSIBLE,
};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const DIFF_EASY: i32 = 0;
const DIFF_HARD: i32 = 1;
const DIFF_EXTREME: i32 = 2;
const DIFF_UNREASONABLE: i32 = 3;
const DIFFCOUNT: i32 = 4;
const DIFF_NAMES: [&str; 4] = ["Easy", "Hard", "Extreme", "Unreasonable"];
const DIFF_CHARS: &[u8; 4] = b"ehxu";

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_USER: i32 = 2;
const COL_HIGHLIGHT: i32 = 3;
const COL_ERROR: i32 = 4;
const COL_PENCIL: i32 = 5;
const COL_DONE: i32 = 6;
const NCOLOURS: usize = 7;

const PREF_PENCIL_KEEP_HIGHLIGHT: usize = 0;
const PREF_APPEARANCE: usize = 1;

const FLASH_TIME: f32 = 0.4;

const DF_PENCIL_SHIFT: u32 = 16;
const DF_CLUE_DONE: i64 = 0x10000;
const DF_ERROR: i64 = 0x8000;
const DF_HIGHLIGHT: i64 = 0x4000;
const DF_HIGHLIGHT_PENCIL: i64 = 0x2000;
const DF_IMMUTABLE: i64 = 0x1000;
const DF_PLAYAREA: i64 = 0x0800;
const DF_DIGIT_MASK: i64 = 0x00FF;

/// How the general methods of the Latin square solver are graded here.
const LEVELS: Levels = Levels {
    simple: DIFF_EASY,
    set_0: DIFF_HARD,
    set_1: DIFF_EXTREME,
    forcing: DIFF_EXTREME,
    recursive: DIFF_UNREASONABLE,
};

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    diff: i32,
}

const PRESETS: [Params; 7] = [
    Params { w: 4, diff: DIFF_EASY },
    Params { w: 5, diff: DIFF_EASY },
    Params { w: 5, diff: DIFF_HARD },
    Params { w: 6, diff: DIFF_EASY },
    Params { w: 6, diff: DIFF_HARD },
    Params { w: 6, diff: DIFF_EXTREME },
    Params { w: 6, diff: DIFF_UNREASONABLE },
];

/// What a game starts with and never changes.
struct Clues {
    /// The clues round the edge, 0 for none: along the top, along the
    /// bottom, down the left and down the right.
    clues: Vec<i32>,
    /// The towers given, 0 for none.
    immutable: Vec<u8>,
}

#[derive(Clone)]
pub struct State {
    w: i32,
    clues: Rc<Clues>,
    /// Clues the player has ticked off.
    clues_done: Vec<bool>,
    grid: Vec<u8>,
    /// Pencil marks: bit `n` for height `n`.
    pencil: Vec<i32>,
    completed: bool,
    cheated: bool,
}

pub struct Ui {
    hx: i32,
    hy: i32,
    /// The highlight is for pencil marks.
    hpencil: bool,
    hshow: bool,
    /// The highlight is a keyboard cursor, and stays after an entry.
    hcursor: bool,
    /// Towers drawn with height: 0 for flat, as the preference has it.
    three_d: i32,
    pencil_keep_highlight: bool,
}

pub struct DrawState {
    tilesize: i32,
    tiles: Vec<i64>,
    /// What was last drawn at each corner where four tiles meet.
    drawn: Vec<i64>,
    errtmp: Vec<bool>,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize * 9 / 8
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }

    fn square_at(&self, x: i32) -> i32 {
        (x + (self.tilesize - self.border())) / self.tilesize - 1
    }

    /// How far right a tower of this height is drawn from its base.
    fn x_3d_disp(&self, height: i32, w: i32) -> i32 {
        height * self.tilesize / (8 * w)
    }

    /// And how far up.
    fn y_3d_disp(&self, height: i32, w: i32) -> i32 {
        height * self.tilesize / (4 * w)
    }
}

/// For a clue, where in the grid its line of sight starts and the step
/// from one square to the next.
fn startstep(index: i32, w: i32) -> (i32, i32) {
    if index < w {
        (index, w)
    } else if index < 2 * w {
        ((w - 1) * w + (index - w), -w)
    } else if index < 3 * w {
        (w * (index - 2 * w), 1)
    } else {
        (w * (index - 3 * w) + (w - 1), -1)
    }
}

/// The same in the solver's cube, which goes column by column.
fn cstartstep(index: i32, w: i32) -> (i32, i32) {
    startstep((index + 2 * w) % (4 * w), w)
}

/// Where a clue is drawn, in squares; the grid's own are 0 to `w - 1`.
fn cluepos(index: i32, w: i32) -> (i32, i32) {
    if index < w {
        (index, -1)
    } else if index < 2 * w {
        (index - w, w)
    } else if index < 3 * w {
        (-1, index - 2 * w)
    } else {
        (w, index - 3 * w)
    }
}

// ---- Solver ----

/// What the exhaustive analysis of a line found the last time it met
/// the line in the same state: for a clue and the candidates left in
/// each square of its line, the heights that some arrangement puts in
/// each square. The analysis is by far the slowest thing the solver
/// does, and the generator has it look at the same lines over and over,
/// taking one clue or tower away at a time.
#[derive(Default)]
struct Analyses {
    known: BTreeMap<(u8, u128), [u16; 9]>,
}

/// More than a generator run is likely to meet; the table is emptied if
/// it gets this far, to keep it within a few megabytes.
const MAX_ANALYSES: usize = 100_000;

struct SolverCtx<'a> {
    w: i32,
    started: bool,
    clues: &'a [i32],
    iscratch: Vec<i64>,
    dscratch: Vec<i32>,
    analyses: &'a mut Analyses,
}

impl SolverCtx<'_> {
    fn easy(&mut self, solver: &mut LatinSolver) -> i32 {
        let w = self.w;
        let wu = w as usize;
        let mut ret = 0;

        if !self.started {
            self.started = true;
            // One-off preliminary: a pair of facing clues that add up to
            // w+1 say exactly where the tallest tower is.
            let mut c = 0;
            while c < 3 * w {
                let c2 = c + w;
                let (clue, clue2) = (self.clues[c as usize], self.clues[c2 as usize]);
                if clue != 0 && clue2 != 0 && clue + clue2 == w + 1 {
                    let (start, step) = startstep(c, w);
                    let (cstart, cstep) = cstartstep(c, w);
                    let pos = (start + (clue - 1) * step) as usize;
                    let cpos = (cstart + (clue - 1) * cstep) as usize;
                    if solver.possible(cpos * wu + wu - 1) {
                        solver.place(pos % wu, pos / wu, wu);
                        ret = 1;
                    } else {
                        ret = -1;
                    }
                }
                c = if c == w - 1 { 2 * w } else { c + 1 };
            }
            if ret != 0 {
                return ret;
            }
        }

        // Go over every clue doing reasonably simple heuristic
        // deductions.
        for c in 0..4 * w {
            let clue = self.clues[c as usize];
            if clue == 0 {
                continue;
            }
            let (start, step) = startstep(c, w);
            let (cstart, cstep) = cstartstep(c, w);

            // Where along the line each height is, or w if not yet
            // placed.
            let d = &mut self.dscratch;
            d[..wu].fill(w);
            for i in 0..w {
                let g = solver.grid[(start + i * step) as usize];
                if g != 0 {
                    d[g as usize - 1] = i;
                }
            }

            // How many of the tallest towers are placed, each nearer
            // than the one above it, and how near the last of them is.
            let mut n = 0;
            let mut furthest = w;
            for i in (1..=w).rev() {
                if d[i as usize - 1] == w {
                    break;
                } else if d[i as usize - 1] < furthest {
                    furthest = d[i as usize - 1];
                    n += 1;
                }
            }
            if clue == n + 1 && furthest > 1 {
                // Just one more tower is to be seen, in front of all
                // those: the first square must hold the tallest of
                // whatever goes in front, so cannot hold anything that
                // leaves too few larger ones to fill the gap.
                let mut j = furthest - 1; // number of small towers we can rule out
                let mut i = 1;
                while i <= w && j > 0 {
                    if !(d[i as usize - 1] < w && d[i as usize - 1] >= furthest) {
                        j -= 1;
                        let at = cstart as usize * wu + i as usize - 1;
                        if solver.possible(at) {
                            solver.rule_out(at);
                            ret = 1;
                        }
                    }
                    i += 1;
                }
            }

            if ret != 0 {
                return ret;
            }

            // Lower bounds: a tower too tall too near the clue would
            // hide too many of the others.
            let mut i = 0;
            for n in (1..=w).rev() {
                let nu = n as usize;
                // A tower already placed behind a taller one is hidden,
                // and does not come into it.
                if d[nu - 1] < w && (nu + 1..wu).any(|m| d[m] < d[nu - 1]) {
                    continue;
                }

                for j in 0..clue - i - 1 {
                    let at = (cstart + j * cstep) as usize * wu + nu - 1;
                    if solver.possible(at) {
                        solver.rule_out(at);
                        ret = 1;
                    }
                }
                i += 1;
            }
        }

        ret
    }

    fn hard(&mut self, solver: &mut LatinSolver) -> i32 {
        let w = self.w;
        let wu = w as usize;

        // Go over every clue analysing all possibilities.
        for c in 0..4 * w {
            let clue = self.clues[c as usize];
            if clue == 0 {
                continue;
            }
            let (start, step) = cstartstep(c, w);
            let pos = |i: i32| (start + step * i) as usize;

            // The candidates along the line, as the key to what is
            // known about it already.
            let mut line = 0u128;
            for i in 0..w {
                for j in 0..wu {
                    if solver.possible(pos(i) * wu + j) {
                        line |= 1 << (i as usize * wu + j);
                    }
                }
            }
            let key = (clue as u8, line);
            if let Some(known) = self.analyses.known.get(&key) {
                for (to, &from) in self.iscratch.iter_mut().zip(known) {
                    *to = from as i64;
                }
            } else {
                self.analyse(solver, clue, start, step);
                if self.analyses.known.len() >= MAX_ANALYSES {
                    self.analyses.known.clear();
                }
                let mut found = [0u16; 9];
                for (to, &from) in found.iter_mut().zip(&self.iscratch) {
                    *to = from as u16;
                }
                self.analyses.known.insert(key, found);
            }

            // Anything in no arrangement goes; one square's worth at a
            // time.
            for i in 0..w {
                let mut ret = 0;
                for j in 1..=wu {
                    let at = pos(i) * wu + j - 1;
                    if solver.possible(at) && self.iscratch[i as usize] & (1 << j) == 0 {
                        solver.rule_out(at);
                        ret = 1;
                    }
                }
                if ret != 0 {
                    return ret;
                }
            }
        }

        0
    }

    /// Goes through every arrangement of a clue's line that the cube
    /// allows, by depth-first search, and notes in `iscratch` the
    /// heights each square has in those that show the right number of
    /// towers.
    fn analyse(&mut self, solver: &LatinSolver, clue: i32, start: i32, step: i32) {
        let w = self.w;
        let wu = w as usize;
        let pos = |i: i32| (start + step * i) as usize;

        self.iscratch[..wu].fill(0);

        let d = &mut self.dscratch;
        let mut i = 0i32;
        d[0] = 0;
        let mut best = 0;
        let mut n = 0;
        let mut bitmap = 0i64;

        loop {
            let mut back = false;
            if i < w {
                // Find the next valid value for square i. Once the
                // clue's number of towers can be seen, nothing
                // taller may follow.
                let limit = if n == clue { best } else { w };
                let mut j = d[i as usize] + 1;
                while j <= limit {
                    if bitmap & (1 << j) == 0 && solver.possible(pos(i) * wu + j as usize - 1) {
                        break;
                    }
                    j += 1;
                }

                if j > limit {
                    // No valid values left; drop back.
                    i -= 1;
                    if i < 0 {
                        break; // overall iteration is finished
                    }
                    back = true;
                } else {
                    bitmap |= 1 << j;
                    d[i as usize] = j;
                    i += 1;
                    if j > best {
                        best = j;
                        n += 1;
                    }
                    d[i as usize] = 0;
                }
            } else {
                if n == clue {
                    for j in 0..wu {
                        self.iscratch[j] |= 1 << d[j];
                    }
                }
                i -= 1;
                back = true;
            }

            if back {
                bitmap &= !(1 << d[i as usize]);
                if d[i as usize] == best {
                    n -= 1;
                    best = d[..i as usize].iter().copied().max().unwrap_or(0).max(0);
                }
            }
        }
    }
}

impl LatinUser for SolverCtx<'_> {
    fn solve(&mut self, solver: &mut LatinSolver, level: i32) -> i32 {
        match level {
            DIFF_EASY => self.easy(solver),
            DIFF_HARD => self.hard(solver),
            _ => 0,
        }
    }

    fn valid(&mut self, solver: &LatinSolver) -> bool {
        let w = self.w;
        (0..4 * w).all(|c| {
            let clue = self.clues[c as usize];
            clue == 0 || visible(&solver.grid, c, w) == clue
        })
    }
}

/// How many towers can be seen from a clue's place in a full grid.
fn visible(grid: &[u8], index: i32, w: i32) -> i32 {
    let (start, step) = startstep(index, w);
    let mut n = 0;
    let mut best = 0;
    for i in 0..w {
        let height = grid[(start + i * step) as usize];
        if height > best {
            best = height;
            n += 1;
        }
    }
    n
}

fn solver(w: i32, clues: &[i32], soln: &mut [u8], maxdiff: i32, analyses: &mut Analyses) -> i32 {
    let mut ctx = SolverCtx {
        w,
        started: false,
        clues,
        iscratch: vec![0; w as usize],
        dscratch: vec![0; w as usize + 1],
        analyses,
    };
    latin_solver(soln, w as usize, maxdiff, &LEVELS, &mut ctx)
}

// ---- Errors ----

/// Whether anything is wrong or missing. With `errors`, marks what is
/// wrong in a grid two squares wider and taller than the game's, to
/// take in the clues.
fn check_errors(state: &State, mut errors: Option<&mut [bool]>) -> bool {
    let w = state.w as usize;
    let ww = w + 2;
    let grid = &state.grid;
    let mut errs = false;
    let full = (1u32 << (w + 1)) - 2;

    if let Some(errors) = errors.as_deref_mut() {
        errors.fill(false);
    }

    // Heights twice in a row, then in a column.
    for across in [true, false] {
        for line in 0..w {
            let at = |i: usize| if across { line * w + i } else { i * w + line };
            let (mut mask, mut errmask) = (0u32, 0u32);
            for i in 0..w {
                let bit = 1 << grid[at(i)];
                errmask |= mask & bit;
                mask |= bit;
            }

            if mask != full {
                errs = true;
                errmask &= !1;
                if let Some(errors) = errors.as_deref_mut() {
                    for i in 0..w {
                        if errmask & (1 << grid[at(i)]) != 0 {
                            errors[(at(i) / w + 1) * ww + (at(i) % w + 1)] = true;
                        }
                    }
                }
            }
        }
    }

    // Clues that cannot come right any more.
    let wi = state.w;
    for i in 0..4 * wi {
        let clue = state.clues.clues[i as usize];
        if clue == 0 {
            continue;
        }
        let (start, step) = startstep(i, wi);

        let (mut best, mut n) = (0, 0);
        for j in 0..wi {
            let number = grid[(start + j * step) as usize] as i32;
            if number == 0 {
                break; // can't tell what happens next
            }
            if number > best {
                best = number;
                n += 1;
            }
        }

        if n > clue || (best == wi && n < clue) || (best < wi && n == clue) {
            if let Some(errors) = errors.as_deref_mut() {
                let (x, y) = cluepos(i, wi);
                errors[((y + 1) * ww as i32 + (x + 1)) as usize] = true;
            }
            errs = true;
        }
    }

    errs
}

fn clue_index(w: i32, x: i32, y: i32) -> i32 {
    if x == -1 || x == w {
        w * (if x == -1 { 2 } else { 3 }) + y
    } else if y == -1 || y == w {
        (if y == -1 { 0 } else { w }) + x
    } else {
        -1
    }
}

/// Whether there is a clue at that place beside the grid.
fn is_clue(state: &State, x: i32, y: i32) -> bool {
    let w = state.w;
    (((x == -1 || x == w) && y >= 0 && y < w) || ((y == -1 || y == w) && x >= 0 && x < w))
        && state.clues.clues[clue_index(w, x, y) as usize] != 0
}

pub struct Towers;

impl Game for Towers {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Towers";
    const WINHELP_TOPIC: &'static CStr = c"games.towers";
    const HTMLHELP_TOPIC: &'static CStr = c"towers";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 48;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON | ffi::REQUIRE_NUMPAD;
    const HAS_PREFS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 5, diff: DIFF_EASY }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{} {}", p.w, p.w, DIFF_NAMES[p.diff as usize]), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        let p = &string[digits(string)..];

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
        let mut ret = format!("{}", params.w);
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
            ConfigItem::String { name: c"Grid size", kw: None, value: format!("{}", params.w) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Hard:Extreme:Unreasonable",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), diff: cfg.choice(1) }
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
        let w = params.w;
        let wu = w as usize;
        let a = wu * wu;

        // Difficulty exceptions: some combinations of size and
        // difficulty cannot be satisfied, because all puzzles of at
        // most that difficulty are actually even easier.
        let diff = if params.diff > DIFF_HARD && w <= 3 { DIFF_HARD } else { params.diff };

        let mut clues = vec![0i32; 4 * wu];
        let mut soln2 = vec![0u8; a];
        let mut order = vec![0i32; a.max(4 * wu)];
        let mut analyses = Analyses::default();

        let (grid, soln) = loop {
            // Construct a latin square to be the solution, and fill in
            // the clues.
            let mut grid = latin_generate(wu, rs);
            for (i, clue) in clues.iter_mut().enumerate() {
                *clue = visible(&grid, i as i32, w);
            }

            // Remember the solution, for the aux string.
            let soln = grid.clone();

            // Easy on a small grid cannot be done from the clues alone
            // if it needs anything more; there is nothing to gain from
            // adding towers, so try another square.
            if diff == DIFF_EASY && w <= 5 {
                soln2.fill(0);
                if solver(w, &clues, &mut soln2, diff, &mut analyses) > diff {
                    continue;
                }
            }

            // Remove the grid numbers one by one for as long as the
            // puzzle stays soluble at this difficulty.
            for (i, o) in order[..a].iter_mut().enumerate() {
                *o = i as i32;
            }
            rs.shuffle(&mut order[..a]);
            for i in 0..a {
                let j = order[i] as usize;
                soln2.copy_from_slice(&grid);
                soln2[j] = 0;
                if solver(w, &clues, &mut soln2, diff, &mut analyses) <= diff {
                    grid[j] = 0;
                }
            }

            // Above Easy, see which clues can go as well.
            if diff > DIFF_EASY {
                for (i, o) in order[..4 * wu].iter_mut().enumerate() {
                    *o = i as i32;
                }
                rs.shuffle(&mut order[..4 * wu]);
                for i in 0..4 * wu {
                    let j = order[i] as usize;
                    let clue = clues[j];
                    soln2.copy_from_slice(&grid);
                    clues[j] = 0;
                    if solver(w, &clues, &mut soln2, diff, &mut analyses) > diff {
                        clues[j] = clue;
                    }
                }
            }

            // See if the game can be solved at the specified difficulty
            // level, but not at the one below.
            soln2.copy_from_slice(&grid);
            if solver(w, &clues, &mut soln2, diff, &mut analyses) != diff {
                continue; // go round again
            }

            break (grid, soln);
        };

        // The clues, with slashes between; then, if any towers are
        // given, a comma and the grid, with letters for runs of empty
        // squares.
        let mut desc = String::new();
        for (i, &clue) in clues.iter().enumerate() {
            if i > 0 {
                desc.push('/');
            }
            if clue != 0 {
                let _ = write!(desc, "{clue}");
            }
        }
        if grid.iter().any(|&g| g != 0) {
            let mut run = 0;
            desc.push(',');
            for i in 0..=a {
                let n = if i < a { grid[i] as i32 } else { -1 };
                if n == 0 {
                    run += 1;
                } else {
                    if run != 0 {
                        while run > 0 {
                            let thisrun = run.min(26);
                            desc.push((thisrun as u8 - 1 + b'a') as char);
                            run -= thisrun;
                        }
                    } else if i > 0 && n > 0 {
                        // Two numbers side by side need telling apart.
                        desc.push('_');
                    }
                    if n > 0 {
                        let _ = write!(desc, "{n}");
                    }
                    run = 0;
                }
            }
        }

        let mut aux = String::with_capacity(a + 1);
        aux.push('S');
        aux.extend(soln.iter().map(|&d| (b'0' + d) as char));

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let w = params.w;
        let a = w * w;
        let mut p = desc;

        for i in 0..4 * w {
            if p.is_empty() {
                return Some(c"Too few clues for grid size");
            }

            if i > 0 {
                if p[0] != b'/' {
                    return Some(c"Expected commas between clues");
                }
                p = &p[1..];
            }

            if p.first().is_some_and(|c| c.is_ascii_digit()) {
                let clue = atoi(p);
                p = &p[digits(p)..];
                if clue <= 0 || clue > w {
                    return Some(c"Clue number out of range");
                }
            }
        }
        if p.first() == Some(&b'/') {
            return Some(c"Too many clues for grid size");
        }

        if let Some(rest) = p.strip_prefix(b",") {
            // Verify that the right number of squares is given.
            let mut squares = 0;
            p = rest;
            while let Some((&c, rest)) = p.split_first() {
                match c {
                    b'a'..=b'z' => {
                        squares += (c - b'a') as i32 + 1;
                        p = rest;
                    }
                    b'_' => p = rest,
                    b'1'..=b'9' => {
                        let val = atoi(p);
                        if val < 1 || val > w {
                            return Some(c"Out-of-range number in grid description");
                        }
                        squares += 1;
                        p = &rest[digits(rest)..];
                    }
                    _ => return Some(c"Invalid character in game description"),
                }
            }

            if squares < a {
                return Some(c"Not enough data to fill grid");
            }
            if squares > a {
                return Some(c"Too much data to fit in grid");
            }
        }

        if !p.is_empty() {
            return Some(c"Rubbish at end of game description");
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
        let wu = w as usize;
        let a = wu * wu;
        let mut clues = vec![0i32; 4 * wu];
        let mut immutable = vec![0u8; a];
        let mut p = desc;

        for (i, clue) in clues.iter_mut().enumerate() {
            if i > 0 {
                assert!(p.first() == Some(&b'/'));
                p = &p[1..];
            }
            if p.first().is_some_and(|c| c.is_ascii_digit()) {
                *clue = atoi(p);
                p = &p[digits(p)..];
            }
        }

        if let Some(rest) = p.strip_prefix(b",") {
            let mut pos = 0;
            p = rest;
            while let Some((&c, rest)) = p.split_first() {
                match c {
                    b'a'..=b'z' => {
                        pos += (c - b'a') as usize + 1;
                        p = rest;
                    }
                    b'_' => p = rest,
                    b'1'..=b'9' => {
                        let val = atoi(p);
                        assert!(val >= 1 && val <= w);
                        assert!(pos < a);
                        immutable[pos] = val as u8;
                        pos += 1;
                        p = &rest[digits(rest)..];
                    }
                    _ => panic!("Corrupt game description"),
                }
            }
            assert!(pos == a);
        }
        assert!(p.is_empty());

        State {
            w,
            grid: immutable.clone(),
            clues: Rc::new(Clues { clues, immutable }),
            clues_done: vec![false; 4 * wu],
            pencil: vec![0; a],
            completed: false,
            cheated: false,
        }
    }

    fn solve(orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }

        let mut soln = orig.clues.immutable.clone();
        let ret = solver(orig.w, &orig.clues.clues, &mut soln, DIFFCOUNT - 1, &mut Analyses::default());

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

    fn text_format(state: &State) -> String {
        let w = state.w as usize;
        let clues = &state.clues.clues;
        let digit = |n: i32| if n != 0 { (b'0' + n as u8) as char } else { ' ' };
        let mut ret = String::with_capacity(2 * w * w + 10 * w + 9);

        // The clues along the top.
        ret.push_str("  ");
        for x in 0..w {
            ret.push(' ');
            ret.push(digit(clues[x]));
        }
        ret.push_str("\n\n");

        // The grid, with a clue at each end of every row.
        for y in 0..w {
            ret.push(digit(clues[y + 2 * w]));
            ret.push(' ');
            for x in 0..w {
                ret.push(' ');
                ret.push(digit(state.grid[y * w + x] as i32));
            }
            ret.push_str("  ");
            ret.push(digit(clues[y + 3 * w]));
            ret.push('\n');
        }
        ret.push('\n');

        // And the clues along the bottom.
        ret.push_str("  ");
        for x in 0..w {
            ret.push(' ');
            ret.push(digit(clues[x + w]));
        }
        ret.push('\n');

        ret
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Boolean {
                name: c"Keep cursor after changing numbers",
                kw: Some(c"pencil-keep-highlight"),
                value: ui.pencil_keep_highlight,
            },
            ConfigItem::Choices {
                name: c"Puzzle appearance",
                kw: Some(c"appearance"),
                names: c":2D:3D",
                kws: Some(c":2d:3d"),
                selected: ui.three_d,
            },
        ]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.pencil_keep_highlight = cfg.boolean(PREF_PENCIL_KEEP_HIGHLIGHT);
        ui.three_d = cfg.choice(PREF_APPEARANCE);
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: both read an environment variable.
        let cursor = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 };
        // (The old way to choose the appearance. Whatever the variable
        // says is taken for the setting itself, as in the C.)
        let legacy = unsafe { ffi::getenv_bool(c"TOWERS_2D".as_ptr(), -1) };
        Ui {
            hx: 0,
            hy: 0,
            hpencil: false,
            hshow: cursor,
            hcursor: cursor,
            three_d: if legacy != -1 { legacy } else { 1 },
            pencil_keep_highlight: true,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.hshow = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // A pencil highlight put there with the mouse goes when its
        // square has been filled in (by Undo, say): there is nothing to
        // pencil in any more.
        if ui.hshow && ui.hpencil && !ui.hcursor && new.grid[(ui.hy * new.w + ui.hx) as usize] != 0 {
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
        let w = state.w;
        let shift_or_control = button & (ffi::MOD_SHFT | ffi::MOD_CTRL) != 0;
        let button = button & !ffi::MOD_MASK;
        let at = |x: i32, y: i32| (y * w + x) as usize;

        let (mut tx, mut ty) = (-1, -1);
        if let Some(ds) = ds.filter(|ds| ds.tilesize > 0) {
            let ts = ds.tilesize;
            tx = ds.square_at(x);
            ty = ds.square_at(y);

            if ui.three_d != 0 {
                // The towers lean over their neighbours up and to the
                // right, so the point may be on a tower that stands on
                // the square below or to the left: find the one drawn
                // last. (Each look starts from the last one found, as
                // in the C.)
                for dy in 0..=1 {
                    for dx in [0, -1] {
                        let (cx, cy) = (tx + dx, ty + dy);
                        if cx >= 0 && cx < w && cy >= 0 && cy < w {
                            let height = state.grid[at(cx, cy)] as i32;
                            let (bx, by) = (ds.coord(cx), ds.coord(cy));
                            let ox = bx + ds.x_3d_disp(height, w);
                            let oy = by - ds.y_3d_disp(height, w);
                            if
                            // on the top face
                            (x - ox >= 0 && x - ox < ts && y - oy >= 0 && y - oy < ts)
                                // in the triangle at the top left
                                || (ox > bx
                                    && x >= bx
                                    && x <= ox
                                    && y <= by
                                    && (by - y) * (ox - bx) <= (by - oy) * (x - bx))
                                // in the triangle at the bottom right
                                || (ox > bx
                                    && x >= bx + ts
                                    && x <= ox + ts
                                    && y >= oy + ts
                                    && (by - y + ts) * (ox - bx) >= (by - oy) * (x - bx - ts))
                            {
                                tx = cx;
                                ty = cy;
                            }
                        }
                    }
                }
            }
        }

        if tx >= 0 && tx < w && ty >= 0 && ty < w {
            if button == ffi::LEFT_BUTTON {
                if tx == ui.hx && ty == ui.hy && ui.hshow {
                    // A second tap on the same square goes between pen
                    // and pencil.
                    ui.hpencil = !ui.hpencil;
                    ui.hshow = true;
                } else {
                    ui.hx = tx;
                    ui.hy = ty;
                    ui.hshow = state.clues.immutable[at(tx, ty)] == 0;
                }
                return Move::UiUpdate;
            }
            if button == ffi::RIGHT_BUTTON {
                // Pencil-mode highlighting, for squares that are empty.
                if state.grid[at(tx, ty)] == 0 {
                    if tx == ui.hx && ty == ui.hy && ui.hshow && ui.hpencil {
                        ui.hshow = false;
                        ui.hpencil = false;
                    } else {
                        ui.hpencil = true;
                        ui.hx = tx;
                        ui.hy = ty;
                        ui.hshow = true;
                    }
                } else {
                    ui.hshow = false;
                    ui.hpencil = false;
                }
                ui.hcursor = false;
                return Move::UiUpdate;
            }
        } else if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            if is_clue(state, tx, ty) {
                return Move::Make(format!("D{tx},{ty}"));
            }
            ui.hshow = false;
            ui.hpencil = false;
            return Move::UiUpdate;
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            if shift_or_control {
                // The clue at the end of the cursor's row or column.
                let (mut x, mut y) = (ui.hx, ui.hy);
                match button {
                    ffi::CURSOR_LEFT => x = -1,
                    ffi::CURSOR_RIGHT => x = w,
                    ffi::CURSOR_UP => y = -1,
                    _ => y = w,
                }
                if is_clue(state, x, y) {
                    return Move::Make(format!("D{x},{y}"));
                }
                return Move::Unused;
            }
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
            let here = at(ui.hx, ui.hy);

            // Can't make pencil marks in a filled square, or change a
            // tower that was given.
            if ui.hpencil && state.grid[here] != 0 {
                return Move::Unused;
            }
            if state.clues.immutable[here] != 0 {
                return Move::Unused;
            }

            // Nothing to do: the square is that already.
            if (!ui.hpencil || n == 0) && state.grid[here] as i32 == n && state.pencil[here] == 0 {
                // (But a highlight put there with the mouse goes as it
                // would have.)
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
        let w = from.w;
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
                // A pencil mark to turn over, or a height to put (0
                // for none); whatever comes after the numbers is not
                // looked at.
                let (x, p) = scan_int(&mv[1..])?;
                let (y, p) = scan_int(p.strip_prefix(b",")?)?;
                let (n, _) = scan_int(p.strip_prefix(b",")?)?;
                if x < 0 || x >= w || y < 0 || y >= w || n < 0 || n > w {
                    return None;
                }
                let i = (y * w + x) as usize;
                if from.clues.immutable[i] != 0 {
                    return None;
                }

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
                // Fill in absolutely all pencil marks everywhere.
                let mut ret = from.clone();
                for (pencil, &g) in ret.pencil.iter_mut().zip(&ret.grid) {
                    if g == 0 {
                        *pencil = (1 << (w + 1)) - 2;
                    }
                }
                Some(ret)
            }
            b'D' => {
                // Tick a clue off, or back on.
                let (x, p) = scan_int(&mv[1..])?;
                let (y, _) = scan_int(p.strip_prefix(b",")?)?;
                if !is_clue(from, x, y) {
                    return None;
                }
                let index = clue_index(w, x, y) as usize;
                let mut ret = from.clone();
                ret.clues_done[index] = !ret.clues_done[index];
                Some(ret)
            }
            _ => None,
        }
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let size = params.w * tilesize + 2 * (tilesize * 9 / 8);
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
        set(COL_USER, [0.0, 0.6 * bg[1], 0.0]);
        set(COL_HIGHLIGHT, [0.78 * bg[0], 0.78 * bg[1], 0.78 * bg[2]]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_PENCIL, [0.5 * bg[0], 0.5 * bg[1], bg[2]]);
        set(COL_DONE, [bg[0] / 1.5, bg[1] / 1.5, bg[2] / 1.5]);

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let ww = state.w as usize + 2;
        DrawState {
            tilesize: 0,
            tiles: vec![0; ww * ww],
            drawn: vec![-1; ww * ww * 4],
            errtmp: vec![false; ww * ww],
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
        let w = state.w;
        let ww = (w + 2) as usize;
        let ts = ds.tilesize;
        let tile_at = |x: i32, y: i32| ((y + 1) * (w + 2) + (x + 1)) as usize;

        check_errors(state, Some(&mut ds.errtmp));

        ds.tiles.fill(0);

        // The clues round the edge.
        for i in 0..4 * w {
            let mut tile = state.clues.clues[i as usize] as i64;
            let (x, y) = cluepos(i, w);

            if ds.errtmp[tile_at(x, y)] {
                tile |= DF_ERROR;
            } else if state.clues_done[i as usize] {
                tile |= DF_CLUE_DONE;
            }

            ds.tiles[tile_at(x, y)] = tile;
        }

        // The grid.
        let flashing =
            flash_time > 0.0 && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0);
        for y in 0..w {
            for x in 0..w {
                let i = (y * w + x) as usize;
                let mut tile = DF_PLAYAREA;

                if state.grid[i] != 0 {
                    tile |= state.grid[i] as i64;
                } else {
                    tile |= (state.pencil[i] as i64) << DF_PENCIL_SHIFT;
                }

                if ui.hshow && ui.hx == x && ui.hy == y {
                    tile |= if ui.hpencil { DF_HIGHLIGHT_PENCIL } else { DF_HIGHLIGHT };
                }

                if state.clues.immutable[i] != 0 {
                    tile |= DF_IMMUTABLE;
                }

                if flashing {
                    tile |= DF_HIGHLIGHT; // completion flash
                }

                if ds.errtmp[tile_at(x, y)] {
                    tile |= DF_ERROR;
                }

                ds.tiles[tile_at(x, y)] = tile;
            }
        }

        // A tower overhangs the squares above and to the right of it,
        // so what is drawn in each square's space depends on four
        // tiles: its own, and those to the left, below, and below left.
        for y in 0..ww {
            for x in 0..ww {
                let i = y * ww + x;
                let tr = ds.tiles[i];
                let tl = if x == 0 { 0 } else { ds.tiles[i - 1] };
                let br = if y == ww - 1 { 0 } else { ds.tiles[i + ww] };
                let bl = if x == 0 || y == ww - 1 { 0 } else { ds.tiles[i + ww - 1] };

                if ds.drawn[i * 4..i * 4 + 4] != [tl, tr, bl, br] {
                    let (gx, gy) = (x as i32 - 1, y as i32 - 1);
                    dr.clip(ds.coord(gx), ds.coord(gy), ts, ts);

                    draw_tile(dr, ds, ui, w, gx, gy, tr);
                    if x > 0 {
                        draw_tile(dr, ds, ui, w, gx - 1, gy, tl);
                    }
                    if y < ww - 1 {
                        draw_tile(dr, ds, ui, w, gx, gy + 1, br);
                    }
                    if x > 0 && y < ww - 1 {
                        draw_tile(dr, ds, ui, w, gx - 1, gy + 1, bl);
                    }

                    dr.unclip();
                    dr.update(ds.coord(gx), ds.coord(gy), ts, ts);

                    ds.drawn[i * 4..i * 4 + 4].copy_from_slice(&[tl, tr, bl, br]);
                }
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
        ui.hshow.then(|| (ds.coord(ui.hx), ds.coord(ui.hy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

fn draw_tile(dr: &mut Drawing, ds: &DrawState, ui: &Ui, w: i32, x: i32, y: i32, tile: i64) {
    let ts = ds.tilesize;
    let mut tx = ds.coord(x);
    let mut ty = ds.coord(y);
    let digit = (tile & DF_DIGIT_MASK) as i32;
    let three_d = ui.three_d != 0;

    let bg = if tile & DF_HIGHLIGHT != 0 { COL_HIGHLIGHT } else { COL_BACKGROUND };

    // The sides of the tower.
    if three_d && tile & DF_PLAYAREA != 0 && digit != 0 {
        let xoff = ds.x_3d_disp(digit, w);
        let yoff = ds.y_3d_disp(digit, w);

        // left side of tower
        let (x0, y0, x1, y1) = (tx, ty - 1, tx, ty + ts - 1);
        dr.polygon(&[x0, y0, x1, y1, x1 + xoff, y1 - yoff, x0 + xoff, y0 - yoff], bg, COL_GRID);

        // bottom face of tower
        let (x0, y0, x1, y1) = (tx + ts, ty + ts - 1, tx, ty + ts - 1);
        dr.polygon(&[x0, y0, x1, y1, x1 + xoff, y1 - yoff, x0 + xoff, y0 - yoff], bg, COL_GRID);

        // now offset all subsequent drawing to the top of the tower
        tx += xoff;
        ty -= yoff;
    }

    // erase background
    dr.rect(tx, ty, ts, ts, bg);

    // pencil-mode highlight
    if tile & DF_HIGHLIGHT_PENCIL != 0 {
        dr.polygon(&[tx, ty, tx + ts / 2, ty, tx, ty + ts / 2], COL_HIGHLIGHT, COL_HIGHLIGHT);
    }

    // draw box outline
    if tile & DF_PLAYAREA != 0 {
        dr.polygon(&[tx, ty - 1, tx + ts, ty - 1, tx + ts, ty + ts - 1, tx, ty + ts - 1], -1, COL_GRID);
    }

    if digit != 0 {
        // new number needs drawing?
        let colour = if tile & DF_ERROR != 0 {
            COL_ERROR
        } else if tile & DF_CLUE_DONE != 0 {
            COL_DONE
        } else if x < 0 || y < 0 || x >= w || y >= w || tile & DF_IMMUTABLE != 0 {
            COL_GRID
        } else {
            COL_USER
        };
        let mut buf = [0u8; 4];
        let text = ((digit as u8).wrapping_add(b'0') as char).encode_utf8(&mut buf);
        dr.text(
            tx + ts / 2,
            ty + ts / 2,
            ffi::FONT_VARIABLE,
            if tile & DF_PLAYAREA != 0 { ts / 2 } else { ts * 2 / 5 },
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            colour,
            text,
        );
        if tile & DF_PLAYAREA != 0 {
            dr.held(tx + ts / 2, ty + ts / 2, ts * 3 / 10, colour, text);
        }
    } else {
        // Pencil marks: as many to a row as makes them biggest.
        let marked = |i: i32| tile & (1i64 << (i as u32 + DF_PENCIL_SHIFT)) != 0;
        let npencil = (1..=w).filter(|&i| marked(i)).count() as i32;
        if npencil != 0 {
            let minph = 2;

            // Determine the bounding rectangle within which we're going
            // to put the pencil marks.
            let mut pl = tx + if three_d { ds.x_3d_disp(w, w) } else { 0 };
            let pr = tx + ts;
            let mut pt = ty;
            let pb = ty + ts - if three_d { ds.y_3d_disp(w, w) } else { 0 };

            // We arrange our pencil marks in a grid layout, with the
            // number of rows and columns adjusted to allow the maximum
            // font size.
            let mut bestsize = 0.0f32;
            let mut pbest = 0;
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
            assert!(pbest > 0);
            let pw = pbest;
            let ph = ((npencil + pw - 1) / pw).max(minph);

            // Now we've got our grid dimensions, work out the pixel
            // size of a grid element, and round it to the nearest
            // integer (so that we can use it as a font size).
            let fontsize = ((pr - pl) / pw).min((pb - pt) / ph);

            // Centre the resulting figure in the square.
            pl += (pr - pl - fontsize * pw) / 2;
            pt += (pb - pt - fontsize * ph) / 2;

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
}

crate::export_game!(towers, Towers);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): a night out on the
// skyline. A rocket goes up from the roof of each of the tallest towers
// and bursts above it, and then the rest of the town joins in.

use crate::celebrate as party;

fn scene_length(_state: &State) -> f32 {
    3.6
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    let w = state.w;
    if ts < 6.0 {
        return;
    }
    // The middle of a tower's roof, which stands up and to the right of
    // its square when the towers are drawn with height.
    let roof = |x: i32, y: i32, height: i32| {
        let (rx, ry) =
            if ui.three_d != 0 { (ds.x_3d_disp(height, w), ds.y_3d_disp(height, w)) } else { (0, 0) };
        ((ds.coord(x) + ds.tilesize / 2 + rx) as f32, (ds.coord(y) + ds.tilesize / 2 - ry) as f32)
    };
    let mut nth = 0;
    for y in 0..w {
        for x in 0..w {
            let height = state.grid[(y * w + x) as usize] as i32;
            let seed = (y * w + x) as u32;
            let (cx, cy) = roof(x, y, height);
            if height == w {
                // The tallest: one rocket each, in turn.
                let start = 0.1 + 1.6 * nth as f32 / w as f32;
                nth += 1;
                let top = (cy - ts * (0.9 + 0.5 * party::chance(seed, 1))).max(ts * 0.8);
                let rise = party::phase(t, start, start + 0.45);
                if rise > 0.0 && rise < 1.0 {
                    let ry = cy + (top - cy) * party::ease_out(rise);
                    dr.thick_line((ts / 14.0).max(1.0), cx, ry, cx, ry + ts * 0.3, party::GOLD);
                    dr.circle(cx as i32, ry as i32, (ts / 12.0).max(1.0) as i32, party::WHITE, party::WHITE);
                }
                let colour = party::BRIGHT[(seed as usize * 5 + 1) % 8];
                let p = party::phase(t, start + 0.45, start + 1.45);
                party::burst(dr, cx, top, ts * 1.8, p, 20, seed, colour);
                party::burst(dr, cx, top, ts * 0.8, p, 9, seed + 500, party::WHITE);
            } else if height > 0 {
                // The rest: a sparkler on the roof in the finale.
                let start = 2.0 + 0.8 * party::chance(seed, 2);
                let colour = party::BRIGHT[(party::chance(seed, 3) * 8.0) as usize % 8];
                party::burst(
                    dr,
                    cx,
                    cy,
                    ts * (0.8 + 0.1 * height as f32),
                    party::phase(t, start, start + 0.8),
                    9,
                    seed,
                    colour,
                );
            }
        }
    }
    let side = w * ds.tilesize + 2 * ds.border();
    dr.update(0, 0, side, side);
}

pub static SCENE: party::Scene = crate::scene!(c"Towers", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_towers: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_towers) }
    }

    const KEYS: &str = "0123456789\u{8}Mm";

    /// A 3x3 puzzle with every clue and no towers given. Its answer:
    ///
    /// ```text
    ///     3 2 1
    ///   3 1 2 3 1
    ///   2 2 3 1 2
    ///   1 3 1 2 2
    ///     1 2 2
    /// ```
    const SMALL: &str = "3/2/1/1/2/2/3/2/1/1/2/2";
    const SMALL_ANSWER: &str = "S123231312";

    fn params(text: &str) -> Params {
        let mut p = Towers::default_params();
        Towers::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Towers::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Towers::new_desc(&p, &mut rs, false);
        assert_eq!(Towers::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
        (make(c()), make(&towers))
    }

    fn game_of(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Towers::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Towers::new_game(&p, desc.as_bytes())
    }

    /// A description from clues (top, bottom, left, right) and the grid
    /// part, if any.
    fn desc_of(clues: &[i32], grid: &str) -> String {
        let clues: Vec<String> =
            clues.iter().map(|&c| if c != 0 { format!("{c}") } else { String::new() }).collect();
        let mut desc = clues.join("/");
        if !grid.is_empty() {
            desc.push(',');
            desc.push_str(grid);
        }
        desc
    }

    fn played(state: &State, mv: &str) -> State {
        Towers::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("{mv} refused"))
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
        let ww = w + 2;
        DrawState {
            tilesize,
            tiles: vec![0; ww * ww],
            drawn: vec![-1; ww * ww * 4],
            errtmp: vec![false; ww * ww],
        }
    }

    fn ui() -> Ui {
        Ui {
            hx: 0,
            hy: 0,
            hpencil: false,
            hshow: false,
            hcursor: false,
            three_d: 1,
            pencil_keep_highlight: true,
        }
    }

    /// The clues and given towers of a description.
    fn parts(p: &str, desc: &str) -> (i32, Vec<i32>, Vec<u8>) {
        let state = game_of(p, desc);
        (state.w, state.clues.clues.clone(), state.clues.immutable.clone())
    }

    // ---- Against the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [None, Some("4de"), Some("5dh"), Some("6de"), Some("6dh"), Some("6dx"), Some("6du")] {
            for seed in 0..4 {
                compare(c(), &towers, p, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in
            ["3de", "3dh", "3dx", "3du", "4dh", "4dx", "4du", "5dx", "5du", "7de", "7dh", "7dx", "8de", "9de"]
        {
            for seed in 0..3 {
                compare(c(), &towers, Some(p), &format!("other{seed}"), seed, 200, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("3de", 10),
            ("3dh", 10),
            ("3du", 5),
            ("4de", 20),
            ("4dh", 10),
            ("4dx", 10),
            ("4du", 10),
            ("5de", 10),
            ("5dh", 10),
            ("5dx", 10),
            ("5du", 10),
            ("6dx", 6),
            ("6du", 6),
            ("7dh", 4),
            ("7dx", 3),
            ("7du", 3),
            ("8de", 3),
            ("8dh", 2),
            ("8dx", 1),
            ("9de", 2),
            ("9dh", 1),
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
            "5de", "5", "3", "2", "9", "10", "0", "-4", "5dh", "5dx", "5du", "5dq", "5d", "3du", "9du", "x",
            "6x6",
        ] {
            for full in [false, true] {
                let ours = Towers::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let descs: [&[u8]; 44] = [
            SMALL.as_bytes(),
            b"///////////",
            b"//////////",
            b"////////////",
            b"",
            b"3",
            b"3/2/1/1/2/2/3/2/1/1/2",
            b"3/2/1/1/2/2/3/2/1/1/2/",
            b"3/2/1/1/2/2/3/2/1/1/2/2/",
            b"3/2/1/1/2/2/3/2/1/1/2/2/1",
            b"3,2,1,1,2,2,3,2,1,1,2,2",
            b"3/2/1/1/2/2/3/2/1/1/2/4",
            b"3/2/1/1/2/2/3/2/1/1/2/0",
            b"0/2/1/1/2/2/3/2/1/1/2/2",
            b"4/2/1/1/2/2/3/2/1/1/2/2",
            b"03/2/1/1/2/2/3/2/1/1/2/2",
            b"3/2/1/1/2/2/3/2/1/1/2/12",
            b"3/2/1/1/2/2/3/2/1/1/2/2x",
            b"3/2/1/1/2/2/3/2/1/1/2/2 ",
            b"3/2/1/x/2/2/3/2/1/1/2/2",
            b"3/2/1/-1/2/2/3/2/1/1/2/2",
            b"3/2/1/1/2/2/3/2/1/1/2/2,",
            b"3/2/1/1/2/2/3/2/1/1/2/2,i",
            b"3/2/1/1/2/2/3/2/1/1/2/2,h",
            b"3/2/1/1/2/2/3/2/1/1/2/2,j",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a1g",
            b"3/2/1/1/2/2/3/2/1/1/2/2,1h",
            b"3/2/1/1/2/2/3/2/1/1/2/2,h1",
            b"3/2/1/1/2/2/3/2/1/1/2/2,1_2_3_2_3_1_3_1_2",
            b"3/2/1/1/2/2/3/2/1/1/2/2,123231312",
            b"3/2/1/1/2/2/3/2/1/1/2/2,1_2_3_2_3_1_3_1",
            b"3/2/1/1/2/2/3/2/1/1/2/2,1_2_3_2_3_1_3_1_2_1",
            b"3/2/1/1/2/2/3/2/1/1/2/2,_1__2_3_2_3_1_3_1_2_",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a4g",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a0g",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a10g",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a01g",
            b"3/2/1/1/2/2/3/2/1/1/2/2,aAg",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a-1g",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a1g,",
            b"3/2/1/1/2/2/3/2/1/1/2/2,a1g/",
            b"3/2/1/1/2/2/3/2/1/1/2/2,zz",
            b"///////////,i",
            b"/\xe9/////////",
        ];
        for desc in descs {
            let ours = Towers::validate_desc(&params("3"), desc).map(|e| e.to_str().unwrap().to_string());
            assert_eq!(ours, c_validate_desc("3", desc), "{:?}", String::from_utf8_lossy(desc));
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        let cases: [(&str, String); 12] = [
            ("3", SMALL.into()),
            // No clues at all: any Latin square will do.
            ("3", desc_of(&[0; 12], "")),
            // The towers all given.
            ("3", desc_of(&[0; 12], "1_2_3_2_3_1_3_1_2")),
            ("3", format!("{SMALL},1_2_3_2_3_1_3_1_2")),
            // Given towers that break the clues, and each other.
            ("3", format!("{SMALL},3h")),
            ("3", desc_of(&[0; 12], "1_1g")),
            // Clues that cannot be: two facing 3s, and all 1s.
            ("3", desc_of(&[3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0], "")),
            ("3", desc_of(&[1; 12], "")),
            // Some clues, some towers.
            ("4", desc_of(&[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "c1l")),
            ("4", desc_of(&[0, 2, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0], "e3j")),
            ("5", desc_of(&[5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "")),
            ("5", desc_of(&[0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0], "l5l")),
        ];
        for (p, desc) in &cases {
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

    // ---- The solver ----

    #[test]
    fn remembered_analyses_change_nothing() {
        // Every puzzle solved twice at each level: with what was learnt
        // from all the puzzles before, and from nothing.
        let mut shared = Analyses::default();
        for (p, seeds) in [("4dh", 6), ("5dx", 6), ("6du", 4), ("7dh", 2)] {
            for seed in 0..seeds {
                let (desc, _) = rust_desc(p, &format!("memo{seed}"));
                let (w, mut clues, given) = parts(p, &desc);
                // As it is, and with clues taken away one at a time.
                for round in 0..6 {
                    for maxdiff in 0..DIFFCOUNT {
                        let mut with = given.clone();
                        let mut without = given.clone();
                        let a = solver(w, &clues, &mut with, maxdiff, &mut shared);
                        let b = solver(w, &clues, &mut without, maxdiff, &mut Analyses::default());
                        assert_eq!((a, with), (b, without), "{p} {desc} round {round} at {maxdiff}");
                    }
                    if let Some(i) = clues.iter().position(|&c| c != 0) {
                        clues[i] = 0;
                    }
                }
            }
        }
        assert!(shared.known.len() > 100);
    }

    #[test]
    fn solver_grades_the_small_puzzle() {
        let (w, clues, given) = parts("3", SMALL);
        let mut grid = given.clone();
        assert_eq!(solver(w, &clues, &mut grid, DIFF_EASY, &mut Analyses::default()), DIFF_EASY);
        assert_eq!(grid, [1, 2, 3, 2, 3, 1, 3, 1, 2]);

        // Without clues there are twelve answers.
        let none = vec![0; 12];
        let mut grid = given.clone();
        assert_eq!(solver(w, &none, &mut grid, DIFF_UNREASONABLE, &mut Analyses::default()), DIFF_AMBIGUOUS);
        let mut grid = given.clone();
        assert_eq!(
            solver(w, &none, &mut grid, DIFF_EXTREME, &mut Analyses::default()),
            crate::latin::DIFF_UNFINISHED
        );

        // Facing clues of 3 want the tallest tower at both ends.
        let mut bad = none.clone();
        bad[0] = 3;
        bad[3] = 3;
        let mut grid = given.clone();
        assert_eq!(solver(w, &bad, &mut grid, DIFF_UNREASONABLE, &mut Analyses::default()), DIFF_IMPOSSIBLE);
    }

    #[test]
    fn facing_clues_place_the_tallest_tower() {
        // 2 above and 3 below a column of 4: the 4 is second from the
        // top.
        let mut clues = vec![0; 16];
        clues[1] = 2;
        clues[5] = 3;
        let mut ctx = SolverCtx {
            w: 4,
            started: false,
            clues: &clues,
            iscratch: vec![0; 4],
            dscratch: vec![0; 5],
            analyses: &mut Analyses::default(),
        };
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        assert_eq!(ctx.easy(&mut s), 1);
        assert_eq!(s.grid[4 + 1], 4);
        assert_eq!(s.grid.iter().filter(|&&g| g != 0).count(), 1);
        assert!(ctx.started);
    }

    #[test]
    fn a_clue_of_one_and_of_all_fill_their_lines() {
        // A clue of 4 on a line of 4 is 1, 2, 3, 4.
        let mut clues = vec![0; 16];
        clues[8] = 4; // left of the top row
        let mut grid = vec![0; 16];
        let ret = solver(4, &clues, &mut grid, DIFF_EASY, &mut Analyses::default());
        assert_eq!(ret, crate::latin::DIFF_UNFINISHED);
        assert_eq!(grid[..4], [1, 2, 3, 4]);
        assert!(grid[4..].iter().all(|&g| g == 0));

        // A clue of 1 has the 4 first.
        let mut clues = vec![0; 16];
        clues[2] = 1; // above the third column
        let mut grid = vec![0; 16];
        solver(4, &clues, &mut grid, DIFF_EASY, &mut Analyses::default());
        assert_eq!(grid[2], 4);
        assert_eq!(grid.iter().filter(|&&g| g != 0).count(), 1);

        // Both at once cannot be: the top row would end 3, 4.
        clues[8] = 4;
        let mut grid = vec![0; 16];
        assert_eq!(solver(4, &clues, &mut grid, DIFF_EASY, &mut Analyses::default()), DIFF_IMPOSSIBLE);
    }

    #[test]
    fn lines_of_sight_start_at_their_clues() {
        // Top clues look down, bottom up, left along, right back.
        assert_eq!(startstep(1, 4), (1, 4));
        assert_eq!(startstep(4 + 1, 4), (13, -4));
        assert_eq!(startstep(8 + 1, 4), (4, 1));
        assert_eq!(startstep(12 + 1, 4), (7, -1));
        // In the cube, columns and rows change places.
        assert_eq!(cstartstep(1, 4), startstep(9, 4));
        assert_eq!(cstartstep(13, 4), startstep(5, 4));
        assert_eq!(cluepos(1, 4), (1, -1));
        assert_eq!(cluepos(5, 4), (1, 4));
        assert_eq!(cluepos(9, 4), (-1, 1));
        assert_eq!(cluepos(13, 4), (4, 1));
        for i in 0..16 {
            let (x, y) = cluepos(i, 4);
            assert_eq!(clue_index(4, x, y), i);
        }
        assert_eq!(clue_index(4, 1, 1), -1);

        let grid = [1, 2, 3, 2, 3, 1, 3, 1, 2];
        let seen: Vec<i32> = (0..12).map(|i| visible(&grid, i, 3)).collect();
        assert_eq!(seen, [3, 2, 1, 1, 2, 2, 3, 2, 1, 1, 2, 2]);
    }

    // ---- The generator ----

    #[test]
    fn generated_puzzles_have_the_asked_difficulty() {
        for (p, diff) in
            [("4de", DIFF_EASY), ("5dh", DIFF_HARD), ("5dx", DIFF_EXTREME), ("5du", DIFF_UNREASONABLE)]
        {
            for seed in 0..5 {
                let (desc, aux) = rust_desc(p, &format!("diff{seed}"));
                let (w, clues, given) = parts(p, &desc);

                let mut grid = given.clone();
                assert_eq!(solver(w, &clues, &mut grid, diff, &mut Analyses::default()), diff, "{p} {desc}");
                // The answer is the one the generator started from.
                let answer: String = grid.iter().map(|&d| (b'0' + d) as char).collect();
                assert_eq!(aux, format!("S{answer}"));
                // And is a Latin square that shows what the clues say.
                assert!(crate::latin::latin_counts_ok(&grid, w as usize));
                for (i, &clue) in clues.iter().enumerate() {
                    assert!(clue == 0 || clue == visible(&grid, i as i32, w));
                }

                if diff > DIFF_EASY {
                    let mut grid = given.clone();
                    let ret = solver(w, &clues, &mut grid, diff - 1, &mut Analyses::default());
                    assert_eq!(ret, crate::latin::DIFF_UNFINISHED, "{p} {desc} is easier");
                }
            }
        }
    }

    #[test]
    fn easy_puzzles_keep_all_their_clues() {
        // Only above Easy are clues taken away; and up to 5 an Easy
        // puzzle needs no towers given.
        for (p, bare) in [("4de", true), ("5de", true), ("7de", false)] {
            for seed in 0..4 {
                let (desc, _) = rust_desc(p, &format!("easy{seed}"));
                let (_, clues, given) = parts(p, &desc);
                assert!(clues.iter().all(|&c| c != 0), "{desc}");
                if bare {
                    assert!(given.iter().all(|&g| g == 0), "{desc}");
                    assert!(!desc.contains(','));
                }
            }
        }
        let (desc, _) = rust_desc("6du", "sparse");
        let (_, clues, _) = parts("6du", &desc);
        assert!(clues.contains(&0));
    }

    #[test]
    fn the_smallest_grid_is_never_harder_than_hard() {
        for seed in 0..4 {
            let seed = format!("three{seed}");
            assert_eq!(rust_desc("3dx", &seed), rust_desc("3dh", &seed));
            assert_eq!(rust_desc("3du", &seed), rust_desc("3dh", &seed));
        }
    }

    // ---- Parameters and descriptions ----

    #[test]
    fn params_round_trip() {
        for (text, w, diff) in [
            ("4de", 4, DIFF_EASY),
            ("6dh", 6, DIFF_HARD),
            ("9dx", 9, DIFF_EXTREME),
            ("7du", 7, DIFF_UNREASONABLE),
        ] {
            let p = params(text);
            assert_eq!(p, Params { w, diff });
            assert_eq!(Towers::encode_params(&p, true), text);
            assert_eq!(Towers::encode_params(&p, false), &text[..1]);
        }
        // No difficulty keeps the one there was.
        let mut p = params("6du");
        Towers::decode_params(&mut p, b"4");
        assert_eq!(p, Params { w: 4, diff: DIFF_UNREASONABLE });
        // An unknown letter, or none, is a difficulty there is not.
        for text in ["5dq", "5d"] {
            let p = params(text);
            assert_eq!(p.diff, DIFFCOUNT + 1);
            assert_eq!(Towers::encode_params(&p, true), "5d");
            assert_eq!(Towers::validate_params(&p, true), Some(c"Unknown difficulty rating"));
        }
        assert_eq!(Towers::validate_params(&params("2"), true), Some(c"Grid size must be between 3 and 9"));
        assert_eq!(Towers::validate_params(&params("10"), true), Some(c"Grid size must be between 3 and 9"));
    }

    #[test]
    fn presets_are_valid() {
        let mut names = Vec::new();
        for i in 0.. {
            let Some((name, p)) = Towers::fetch_preset(i) else { break };
            assert_eq!(Towers::validate_params(&p, true), None, "{name}");
            names.push(name);
        }
        assert_eq!(names.len(), 7);
        assert_eq!(names[0], "4x4 Easy");
        assert_eq!(names[6], "6x6 Unreasonable");
        assert!(Towers::fetch_preset(-1).is_none());
        assert_eq!(Towers::default_params(), params("5de"));
    }

    #[test]
    fn config_round_trips() {
        let cfg = Towers::configure(&params("7dx"));
        assert_eq!(cfg.len(), 2);
        assert!(matches!(&cfg[0], ConfigItem::String { value, .. } if value == "7"));
        assert!(matches!(&cfg[1], ConfigItem::Choices { selected: 2, .. }));
    }

    #[test]
    fn descriptions_are_read_as_written() {
        let state = game_of("3", SMALL);
        assert_eq!(state.clues.clues, [3, 2, 1, 1, 2, 2, 3, 2, 1, 1, 2, 2]);
        assert!(state.grid.iter().all(|&g| g == 0));
        assert!(!state.completed && !state.cheated);

        // Missing clues are 0; letters skip squares; an underscore
        // parts two numbers.
        let state = game_of("3", &desc_of(&[0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1], "a1_2c3b"));
        assert_eq!(state.clues.clues, [0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1]);
        assert_eq!(state.grid, [0, 1, 2, 0, 0, 0, 3, 0, 0]);
        assert_eq!(state.clues.immutable, state.grid);
    }

    #[test]
    fn descriptions_run_empty_squares_together() {
        // More than 26 in a row take a second letter.
        for seed in 0..40 {
            let (desc, _) = rust_desc("9dh", &format!("long{seed}"));
            let Some((_, grid)) = desc.split_once(',') else { continue };
            if grid.contains('z') {
                let state = game_of("9dh", &desc);
                assert_eq!(state.grid.len(), 81);
                return;
            }
        }
        panic!("no long run of empty squares in forty puzzles");
    }

    #[test]
    fn the_keys_are_the_heights_and_two_more() {
        let (keys, arrows) = Towers::request_keys(&params("5"));
        let buttons: Vec<i32> = keys.iter().map(|k| k.button).collect();
        assert_eq!(
            buttons,
            [b'1' as i32, b'2' as i32, b'3' as i32, b'4' as i32, b'5' as i32, 8, b'M' as i32]
        );
        assert_eq!(keys[6].label.as_deref(), Some("Mark"));
        assert!(keys[..6].iter().all(|k| k.label.is_none()) && keys.iter().all(|k| !k.needs_arrows));
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT);
        assert_eq!(Towers::request_keys(&params("9")).0.len(), 11);
    }

    // ---- Playing ----

    #[test]
    fn moves_place_towers_and_finish_the_game() {
        let state = game_of("3", SMALL);
        let one = played(&state, "R0,0,1");
        assert_eq!(one.grid, [1, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert!(!one.completed);

        let mut s = one;
        for (i, c) in SMALL_ANSWER[1..].bytes().enumerate().skip(1) {
            assert!(!s.completed);
            s = played(&s, &format!("R{},{},{}", i % 3, i / 3, c - b'0'));
        }
        assert!(s.completed && !s.cheated);
        assert_eq!(Towers::status(&s), 1);

        // Once finished always finished, as in the C.
        let undone = played(&s, "R0,0,0");
        assert_eq!(undone.grid[0], 0);
        assert!(undone.completed);

        // The solver's move fills everything and says who did it.
        let solved = played(&played(&state, "P1,1,2"), SMALL_ANSWER);
        assert_eq!(solved.grid, [1, 2, 3, 2, 3, 1, 3, 1, 2]);
        assert!(solved.completed && solved.cheated);
        assert!(solved.pencil.iter().all(|&p| p == 0));
    }

    #[test]
    fn pencil_marks_toggle_and_go_when_a_tower_is_placed() {
        let state = game_of("3", SMALL);
        let s = played(&state, "P1,2,3");
        assert_eq!(s.pencil[2 * 3 + 1], 1 << 3);
        let s = played(&s, "P1,2,1");
        assert_eq!(s.pencil[2 * 3 + 1], (1 << 3) | (1 << 1));
        let s = played(&s, "P1,2,3");
        assert_eq!(s.pencil[2 * 3 + 1], 1 << 1);
        assert!(s.grid.iter().all(|&g| g == 0));

        // A tower clears them; and so does pencilling nothing.
        assert_eq!(played(&s, "R1,2,2").pencil[7], 0);
        assert_eq!(played(&s, "P1,2,0").pencil[7], 0);
        // (Which also takes the tower out of a filled square.)
        assert_eq!(played(&played(&s, "R1,2,2"), "P1,2,0").grid[7], 0);

        // Mark fills every empty square with every height, and leaves
        // the filled ones alone.
        let s = played(&played(&state, "R0,0,2"), "M");
        assert_eq!(s.pencil[0], 0);
        assert!(s.pencil[1..].iter().all(|&p| p == 0b1110));
        assert_eq!(s.grid[0], 2);
    }

    #[test]
    fn clues_are_ticked_off_and_back() {
        let state = game_of("3", "3/2/1/1/2/2/3/2/1/1/2/");
        for (mv, index) in [("D0,-1", 0), ("D2,3", 5), ("D-1,1", 7), ("D3,0", 9)] {
            let s = played(&state, mv);
            let done: Vec<usize> = (0..12).filter(|&i| s.clues_done[i]).collect();
            assert_eq!(done, [index], "{mv}");
            assert!(played(&s, mv).clues_done.iter().all(|&d| !d));
        }
        // Not where there is no clue, in the corners or in the grid.
        for mv in ["D3,2", "D-1,-1", "D3,3", "D1,1", "D0,-2", "D4,0"] {
            assert!(Towers::execute_move(&state, mv.as_bytes()).is_none(), "{mv}");
        }
    }

    #[test]
    fn bad_moves_are_refused() {
        let state = game_of("3", "3/2/1/1/2/2/3/2/1/1/2/2,a2g");
        for mv in [
            "",
            "X",
            "R3,0,1",
            "R0,3,1",
            "R-1,0,1",
            "R0,0,4",
            "R0,0,-1",
            "R0,0",
            "R0,0,",
            "R,0,1",
            "R0 ,0,1",
            "r0,0,1",
            // The tower that was given.
            "R1,0,3",
            "P1,0,1",
            "R1,0,0",
            // Solutions of the wrong length or with the wrong digits.
            "S",
            "S12323131",
            "S1232313122",
            "S123231310",
            "S123231314",
            "S12323131x",
            "D",
            "D0",
            "D0,",
        ] {
            assert!(Towers::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // What `sscanf` lets through, and anything after an M.
        for mv in ["R 0, 0, 1", "R0,0,1xyz", "R+0,+0,+1", "P0,0,03", "Mxyz", "D0,-1xyz", "D 0, -1"] {
            assert!(Towers::execute_move(&state, mv.as_bytes()).is_some(), "{mv:?}");
        }
    }

    #[test]
    fn errors_are_found_and_flagged() {
        let state = game_of("3", SMALL);
        let flagged = |s: &State| {
            let mut errors = vec![false; 25];
            let any = check_errors(s, Some(&mut errors));
            let at: Vec<(i32, i32)> =
                (0..25).filter(|&i| errors[i]).map(|i| (i as i32 % 5 - 1, i as i32 / 5 - 1)).collect();
            (any, at)
        };

        // An unfinished grid is an error with nothing to show for it.
        assert_eq!(flagged(&state), (true, vec![]));
        assert!(check_errors(&state, None));

        // Two the same in a row, and in a column.
        assert_eq!(flagged(&played(&played(&state, "R0,1,2"), "R2,1,2")), (true, vec![(0, 1), (2, 1)]));
        assert_eq!(flagged(&played(&played(&state, "R1,0,1"), "R1,2,1")), (true, vec![(1, 0), (1, 2)]));

        // A clue seen too often: from the right of the top row, 1 then
        // 2 are two already, and the clue is 1. And the clue above the
        // last column has its one tower seen, and it is not the tallest.
        let s = played(&played(&state, "R2,0,1"), "R1,0,2");
        assert_eq!(flagged(&s), (true, vec![(2, -1), (3, 0)]));
        // The tallest reached with too few seen: 3 first, from the left.
        let s = played(&state, "R0,0,3");
        assert_eq!(flagged(&s).1, [(0, -1), (-1, 0)]);
        // All that the clue allows seen, and the tallest still to come:
        // the middle column from the top wants two, and has 1 then 2.
        let s = played(&played(&state, "R1,0,1"), "R1,1,2");
        assert!(flagged(&s).1.contains(&(1, -1)));

        // The answer has none.
        assert_eq!(flagged(&played(&state, SMALL_ANSWER)), (false, vec![]));
    }

    #[test]
    fn solve_uses_the_answer_it_is_given_or_finds_one() {
        let state = game_of("3", SMALL);
        assert_eq!(Towers::solve(&state, &state, Some(b"S321")).unwrap(), "S321");
        assert_eq!(Towers::solve(&state, &state, None).unwrap(), SMALL_ANSWER);
        // Whatever the player has done so far.
        let wrong = played(&state, "R0,0,3");
        assert_eq!(Towers::solve(&state, &wrong, None).unwrap(), SMALL_ANSWER);

        let state = game_of("3", "///////////");
        assert_eq!(Towers::solve(&state, &state, None), Err(c"Multiple solutions exist for this puzzle"));
        let state = game_of("3", "3///3////////");
        assert_eq!(Towers::solve(&state, &state, None), Err(c"No solution exists for this puzzle"));
    }

    #[test]
    fn clicks_highlight_and_keys_fill() {
        let state = game_of("3", "3/2/1/1/2/2/3/2/1/1/2/,a2g");
        let ds = drawstate(3, 48);
        let mut ui = ui();
        ui.three_d = 0;
        // The middle of a square, flat.
        let at = |x: i32, y: i32| (54 + 48 * x + 24, 54 + 48 * y + 24);
        let click = |state: &State, ui: &mut Ui, x: i32, y: i32, b: i32| {
            let (px, py) = at(x, y);
            Towers::interpret_move(state, ui, Some(&ds), px, py, b)
        };
        let key = |state: &State, ui: &mut Ui, b: i32| Towers::interpret_move(state, ui, Some(&ds), 0, 0, b);

        // Left click: highlight; again: pencil; again: back.
        assert!(matches!(click(&state, &mut ui, 2, 1, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hpencil), (2, 1, true, false));
        assert_eq!(made(key(&state, &mut ui, b'3' as i32)), "R2,1,3");
        assert!(ui.hshow);
        assert!(matches!(click(&state, &mut ui, 2, 1, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hshow, ui.hpencil), (true, true));
        assert_eq!(made(key(&state, &mut ui, b'3' as i32)), "P2,1,3");
        assert!(matches!(click(&state, &mut ui, 2, 1, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hshow, ui.hpencil), (true, false));

        // Keys: heights up to the size; 0, backspace and the second
        // select clear.
        assert!(matches!(key(&state, &mut ui, b'4' as i32), Move::Unused));
        let filled = played(&state, "R2,1,3");
        assert_eq!(made(key(&filled, &mut ui, b'0' as i32)), "R2,1,0");
        assert_eq!(made(key(&filled, &mut ui, 8)), "R2,1,0");
        assert_eq!(made(key(&filled, &mut ui, ffi::CURSOR_SELECT2)), "R2,1,0");
        assert_eq!(made(key(&filled, &mut ui, b'1' as i32)), "R2,1,1");
        // The same again is nothing; nor is clearing an empty square.
        assert!(matches!(key(&filled, &mut ui, b'3' as i32), Move::Unused));
        assert!(matches!(key(&state, &mut ui, 8), Move::Unused));
        // But clearing takes pencil marks away.
        let marked = played(&state, "P2,1,3");
        assert_eq!(made(key(&marked, &mut ui, 8)), "R2,1,0");

        // In pencil mode, a filled square takes nothing, and clearing
        // is an ordinary clear.
        ui.hpencil = true;
        assert!(matches!(key(&filled, &mut ui, b'1' as i32), Move::Unused));
        assert_eq!(made(key(&marked, &mut ui, b'0' as i32)), "R2,1,0");
        assert_eq!(made(key(&marked, &mut ui, b'3' as i32)), "P2,1,3");
        ui.hpencil = false;

        // A given tower is not highlighted, and takes no keys even if
        // the cursor is put there.
        assert!(matches!(click(&state, &mut ui, 1, 0, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hshow), (1, 0, false));
        assert!(matches!(key(&state, &mut ui, b'1' as i32), Move::Unused));
        ui.hshow = true;
        assert!(matches!(key(&state, &mut ui, b'1' as i32), Move::Unused));
        ui.hshow = false;

        // Right click: pencil highlight on an empty square, off again
        // on the same one; never on a filled one.
        assert!(matches!(click(&state, &mut ui, 0, 2, ffi::RIGHT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hpencil), (0, 2, true, true));
        assert!(matches!(click(&state, &mut ui, 0, 2, ffi::RIGHT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hshow, ui.hpencil), (false, false));
        assert!(matches!(click(&filled, &mut ui, 2, 1, ffi::RIGHT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hshow, ui.hpencil), (false, false));
        assert_eq!((ui.hx, ui.hy), (0, 2));

        // A click on a clue ticks it; off the grid elsewhere drops the
        // highlight.
        assert_eq!(made(click(&state, &mut ui, 0, -1, ffi::LEFT_BUTTON)), "D0,-1");
        assert_eq!(made(click(&state, &mut ui, 3, 1, ffi::RIGHT_BUTTON)), "D3,1");
        ui.hshow = true;
        ui.hpencil = true;
        // (Where the description has no clue, bottom right.)
        assert!(matches!(click(&state, &mut ui, 3, 2, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hshow, ui.hpencil), (false, false));
        assert!(matches!(click(&state, &mut ui, -1, -1, ffi::LEFT_BUTTON), Move::UiUpdate));

        // With no highlight, the keys do nothing; M marks everything
        // either way.
        assert!(matches!(key(&state, &mut ui, b'1' as i32), Move::Unused));
        assert!(matches!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::Unused));
        assert_eq!(made(key(&state, &mut ui, b'M' as i32)), "M");
        assert_eq!(made(key(&state, &mut ui, b'm' as i32)), "M");
        assert!(matches!(key(&state, &mut ui, b'x' as i32), Move::Unused));
    }

    #[test]
    fn the_cursor_moves_and_switches_to_pencil() {
        let state = game_of("3", "3/2/1/1/2/2/3/2/1/1/2/");
        let ds = drawstate(3, 48);
        let mut ui = ui();
        let key = |ui: &mut Ui, b: i32| Towers::interpret_move(&state, ui, Some(&ds), 0, 0, b);

        assert!(matches!(key(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate));
        assert!(ui.hshow && ui.hcursor);
        key(&mut ui, ffi::CURSOR_RIGHT);
        key(&mut ui, ffi::CURSOR_RIGHT);
        let there = (ui.hx, ui.hy);
        // No going round the edge.
        key(&mut ui, ffi::CURSOR_RIGHT);
        key(&mut ui, ffi::CURSOR_RIGHT);
        key(&mut ui, ffi::CURSOR_RIGHT);
        assert_eq!((ui.hx, ui.hy), (2, there.1));

        assert_eq!(Towers::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"Pencil");
        assert!(matches!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert!(ui.hpencil);
        assert_eq!(Towers::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"Ink");
        assert_eq!(Towers::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"");
        assert_eq!(made(key(&mut ui, b'2' as i32)), format!("P2,{},2", ui.hy));

        // With shift or control, an arrow ticks the clue at that end of
        // the cursor's row or column, if there is one.
        ui.hx = 1;
        ui.hy = 2;
        assert_eq!(made(key(&mut ui, ffi::CURSOR_UP | ffi::MOD_SHFT)), "D1,-1");
        assert_eq!(made(key(&mut ui, ffi::CURSOR_DOWN | ffi::MOD_CTRL)), "D1,3");
        assert_eq!(made(key(&mut ui, ffi::CURSOR_LEFT | ffi::MOD_SHFT)), "D-1,2");
        assert!(matches!(key(&mut ui, ffi::CURSOR_RIGHT | ffi::MOD_SHFT), Move::Unused));
        assert_eq!((ui.hx, ui.hy), (1, 2));

        // The keypad's digits are digits.
        ui.hpencil = false;
        assert_eq!(made(key(&mut ui, b'3' as i32 | ffi::MOD_NUM_KEYPAD)), "R1,2,3");

        ui.hshow = false;
        assert_eq!(Towers::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"");
    }

    #[test]
    fn the_highlight_goes_after_an_entry_if_asked() {
        let state = game_of("3", SMALL);
        let ds = drawstate(3, 48);
        let mut ui = ui();
        ui.three_d = 0;
        ui.pencil_keep_highlight = false;
        ui.hshow = true;
        let key = |state: &State, ui: &mut Ui, b: i32| Towers::interpret_move(state, ui, Some(&ds), 0, 0, b);

        assert_eq!(made(key(&state, &mut ui, b'1' as i32)), "R0,0,1");
        assert!(!ui.hshow);
        // Even when the entry changes nothing.
        ui.hshow = true;
        assert!(matches!(key(&played(&state, "R0,0,1"), &mut ui, b'1' as i32), Move::UiUpdate));
        assert!(!ui.hshow);
        // Not when it is a keyboard cursor.
        ui.hshow = true;
        ui.hcursor = true;
        assert_eq!(made(key(&state, &mut ui, b'1' as i32)), "R0,0,1");
        assert!(ui.hshow);
        assert!(matches!(key(&played(&state, "R0,0,1"), &mut ui, b'1' as i32), Move::Unused));
    }

    #[test]
    fn clicks_land_on_the_tops_of_towers() {
        // In 3D a tower of 3 on a 3x3 grid is drawn 6 right and 12 up
        // from its square at tile size 48.
        let state = played(&game_of("3", SMALL), "R1,1,3");
        let ds = drawstate(3, 48);
        assert_eq!((ds.x_3d_disp(3, 3), ds.y_3d_disp(3, 3)), (6, 12));
        let (bx, by) = (ds.coord(1), ds.coord(1));
        let hit = |x: i32, y: i32, three_d: i32| {
            let mut ui = ui();
            ui.three_d = three_d;
            ui.hx = -1;
            assert!(matches!(
                Towers::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON),
                Move::UiUpdate
            ));
            (ui.hx, ui.hy)
        };

        // The middle of the square is the tower either way.
        assert_eq!(hit(bx + 24, by + 24, 1), (1, 1));
        assert_eq!(hit(bx + 24, by + 24, 0), (1, 1));
        // Just above the square: the top of the tower, where flat it is
        // the square above.
        assert_eq!(hit(bx + 24, by - 6, 1), (1, 1));
        assert_eq!(hit(bx + 24, by - 6, 0), (1, 0));
        // Just right of it: the tower again, or the square to the right.
        assert_eq!(hit(bx + 50, by + 10, 1), (1, 1));
        assert_eq!(hit(bx + 50, by + 10, 0), (2, 1));
        // The bottom strip of the square is in front of the tower's
        // top, on its side, and still counts as that square.
        assert_eq!(hit(bx + 3, by + 46, 1), (1, 1));
        // A square with no tower is where it looks.
        assert_eq!(hit(bx + 24, by + 48 + 24, 1), (1, 2));
        assert_eq!(hit(bx - 24, by + 24, 1), (0, 1));
    }

    #[test]
    fn text_format_shows_the_grid() {
        let state = played(&game_of("3", "3/2//1/2/2/3/2/1/1//2,a2g"), "R0,2,3");
        assert_eq!(
            Towers::text_format(&state),
            "   3 2  \n\n3    2    1\n2          \n1  3      2\n\n   1 2 2\n"
        );
    }

    #[test]
    fn preferences_round_trip() {
        let mut ui = ui();
        let prefs = Towers::get_prefs(&ui);
        assert!(matches!(
            &prefs[PREF_PENCIL_KEEP_HIGHLIGHT],
            ConfigItem::Boolean { kw: Some(kw), value: true, .. } if *kw == c"pencil-keep-highlight"
        ));
        assert!(matches!(
            &prefs[PREF_APPEARANCE],
            ConfigItem::Choices { kw: Some(kw), selected: 1, .. } if *kw == c"appearance"
        ));
        ui.three_d = 0;
        ui.pencil_keep_highlight = false;
        let prefs = Towers::get_prefs(&ui);
        assert!(matches!(&prefs[0], ConfigItem::Boolean { value: false, .. }));
        assert!(matches!(&prefs[1], ConfigItem::Choices { selected: 0, .. }));
    }

    #[test]
    fn only_an_honest_finish_flashes() {
        let state = game_of("3", SMALL);
        let mut ui = ui();
        let mut nearly = state.clone();
        for (i, c) in SMALL_ANSWER[1..].bytes().enumerate().skip(1) {
            nearly = played(&nearly, &format!("R{},{},{}", i % 3, i / 3, c - b'0'));
        }
        let done = played(&nearly, "R0,0,1");
        assert_eq!(Towers::flash_length(&nearly, &done, 1, &mut ui), FLASH_TIME);
        assert!(Towers::changed_state(&mut ui, Some(&nearly), &done));
        assert!(!Towers::changed_state(&mut ui, Some(&done), &done));
        assert!(!Towers::changed_state(&mut ui, None, &done));
        assert_eq!(Towers::flash_length(&done, &nearly, -1, &mut ui), 0.0);

        let solved = played(&nearly, SMALL_ANSWER);
        assert_eq!(Towers::flash_length(&nearly, &solved, 1, &mut ui), 0.0);
        assert!(!Towers::changed_state(&mut ui, Some(&nearly), &solved));
    }

    #[test]
    fn a_pencil_highlight_goes_when_its_square_is_filled() {
        let state = game_of("3", SMALL);
        let filled = played(&state, "R1,1,2");
        let mut ui = ui();
        ui.hx = 1;
        ui.hy = 1;
        ui.hshow = true;
        ui.hpencil = true;
        Towers::changed_state(&mut ui, Some(&state), &state);
        assert!(ui.hshow && ui.hpencil);
        Towers::changed_state(&mut ui, Some(&state), &filled);
        assert!(!ui.hshow && !ui.hpencil);
        // A keyboard cursor stays.
        ui.hshow = true;
        ui.hpencil = true;
        ui.hcursor = true;
        Towers::changed_state(&mut ui, Some(&state), &filled);
        assert!(ui.hshow && ui.hpencil);
    }

    #[test]
    fn sizes_follow_the_tile() {
        assert_eq!(Towers::compute_size(&params("5"), 48, None), (5 * 48 + 108, 5 * 48 + 108));
        assert_eq!(Towers::compute_size(&params("3"), 15, None), (45 + 32, 45 + 32));
        let ds = drawstate(3, 48);
        assert_eq!((ds.square_at(53), ds.square_at(54), ds.square_at(101), ds.square_at(102)), (-1, 0, 0, 1));
        assert_eq!((ds.square_at(6), ds.square_at(5), ds.square_at(0), ds.square_at(-50)), (-1, -1, -1, -2));
        let mut ui = ui();
        let state = game_of("3", SMALL);
        assert_eq!(Towers::cursor_location(&ui, &ds, &state, &params("3")), None);
        ui.hshow = true;
        ui.hx = 2;
        ui.hy = 1;
        assert_eq!(Towers::cursor_location(&ui, &ds, &state, &params("3")), Some((150, 102, 48, 48)));
    }
}
