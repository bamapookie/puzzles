//! Magnets: a port of `magnets.c`.
//!
//! The grid is covered in dominoes, each of which is either a magnet,
//! with a positive end and a negative end, or neutral. No two ends of
//! the same sign are side by side, and the numbers round the edge count
//! the ends of each sign in each row and column.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::laydomino::domino_layout;
use crate::random::RandomState;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;

const COL_BACKGROUND: i32 = 0;
const COL_HIGHLIGHT: i32 = 1;
const COL_LOWLIGHT: i32 = 2;
const COL_TEXT: i32 = 3;
const COL_ERROR: i32 = 4;
const COL_CURSOR: i32 = 5;
const COL_DONE: i32 = 6;
const COL_NEUTRAL: i32 = 7;
const COL_NEGATIVE: i32 = 8;
const COL_POSITIVE: i32 = 9;
const COL_NOT: i32 = 10;
const NCOLOURS: usize = 11;

// What a square holds. An empty square and a neutral one are told apart
// by `GS_SET`.
const EMPTY: i32 = 0;
const NEUTRAL: i32 = EMPTY;
const POSITIVE: i32 = 1;
const NEGATIVE: i32 = 2;

fn grid2char(g: i32) -> char {
    match g {
        0 => '.',
        1 => '+',
        2 => '-',
        _ => '?',
    }
}

fn char2grid(c: u8) -> i32 {
    match c {
        b'+' => POSITIVE,
        b'-' => NEGATIVE,
        _ => NEUTRAL,
    }
}

/// What the other end of a domino holds.
fn opposite(x: i32) -> i32 {
    (x * 2) % 3
}

const FLASH_TIME: f32 = 0.7;

const DIFF_EASY: i32 = 0;
const DIFF_TRICKY: i32 = 1;
const DIFFCOUNT: i32 = 2;
const DIFFNAMES: [&str; 2] = ["Easy", "Tricky"];
const DIFFCHARS: &[u8] = b"et";

/// The largest count a description has a character for.
const MAX_COUNT: i32 = 61;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    diff: i32,
    stripclues: bool,
}

const PRESETS: [(i32, i32, i32, bool); 8] = [
    (6, 5, DIFF_EASY, false),
    (6, 5, DIFF_TRICKY, false),
    (6, 5, DIFF_TRICKY, true),
    (8, 7, DIFF_EASY, false),
    (8, 7, DIFF_TRICKY, false),
    (8, 7, DIFF_TRICKY, true),
    (10, 9, DIFF_TRICKY, false),
    (10, 9, DIFF_TRICKY, true),
];
const DEFAULT_PRESET: usize = 2;

fn preset(i: usize) -> Params {
    let (w, h, diff, stripclues) = PRESETS[i];
    Params { w, h, diff, stripclues }
}

/// How long the C's way of making a puzzle is kept up before the other
/// is used: this many tries for a grid of `C_AREA` squares, and for
/// others in proportion to the seventh power of the area, inversely.
const C_TRIES: f64 = 16000.0;
const C_AREA: f64 = 196.0;

/// How many times `lay_outwards` is tried for a grid with some neutral
/// domino in it.
const OUTWARDS_TRIES: usize = 20;

/// Makes a puzzle: its description and its solution. Grids are filled in
/// until one is a puzzle of the difficulty asked for; after `tries` of
/// them, if there is such a number, they are filled in by
/// `lay_outwards`.
fn generate(params: &Params, rs: &mut RandomState, tries: Option<u64>) -> (String, String) {
    let mut new = State::new(params.w, params.h);
    let mut tried = 0;
    let aux = loop {
        let outwards = tries.is_some_and(|tries| tried >= tries);
        tried += 1;
        new.gen_game(rs, outwards);
        let aux = new.generate_aux();
        if new.check_difficulty(params, rs) {
            break aux;
        }
    };
    (new.generate_desc(), aux)
}

/// What does not change in the course of a game.
#[derive(Clone)]
struct Common {
    /// For each square, the other square of its domino, or itself.
    dominoes: Vec<i32>,
    /// For each row, how many squares are neutral, positive and
    /// negative, or -1 where the number is not given.
    rowcount: Vec<i32>,
    /// The same for each column.
    colcount: Vec<i32>,
}

const GS_ERROR: u32 = 1;
const GS_SET: u32 = 2;
const GS_NOTPOSITIVE: u32 = 4;
const GS_NOTNEGATIVE: u32 = 8;
const GS_NOTNEUTRAL: u32 = 16;
const GS_MARK: u32 = 32;
const GS_NOTMASK: u32 = GS_NOTPOSITIVE | GS_NOTNEGATIVE | GS_NOTNEUTRAL;

fn notflag(w: i32) -> u32 {
    match w {
        NEUTRAL => GS_NOTNEUTRAL,
        POSITIVE => GS_NOTPOSITIVE,
        NEGATIVE => GS_NOTNEGATIVE,
        _ => 0,
    }
}

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    wh: i32,
    grid: Vec<i32>,
    flags: Vec<u32>,
    solved: bool,
    completed: bool,
    numbered: bool,
    /// The numbers the player has greyed out, clockwise from the top
    /// left.
    counts_done: Vec<bool>,
    common: Rc<Common>,
}

/// The character for a number in a description, as far as there is one.
fn n2c(num: i32) -> char {
    if num == -1 {
        '.'
    } else if num < 10 {
        (b'0' + num as u8) as char
    } else if num < 10 + 26 {
        (b'a' + (num - 10) as u8) as char
    } else {
        // (Past `Z` this is no letter, and `c2n` does not take it:
        // `validate_params` keeps such numbers from arising.)
        (b'A' as i32 + num - 10 - 26) as u8 as char
    }
}

fn c2n(c: u8) -> i32 {
    match c {
        b'0'..=b'9' => (c - b'0') as i32,
        b'a'..=b'z' => (c - b'a') as i32 + 10,
        b'A'..=b'Z' => (c - b'A') as i32 + 10 + 26,
        _ => -1,
    }
}

const TOO_SHORT: &CStr = c"Game description too short";
const BAD_CHAR: &CStr = c"Invalid character in game description";

/// Reads the `n` numbers of one side of the grid, and the comma after
/// them, into every third place of `array` from `off`.
fn readrow<'a>(desc: &'a [u8], n: i32, array: &mut [i32], off: i32) -> Result<&'a [u8], &'static CStr> {
    let bad = |c: Option<&u8>| if c.is_none() { TOO_SHORT } else { BAD_CHAR };
    let mut desc = desc;
    for i in 0..n as usize {
        let c = desc.first();
        let num = match c {
            None => return Err(bad(c)),
            Some(b'.') => -1,
            Some(&c) => c2n(c),
        };
        if c != Some(&b'.') && num < 0 {
            return Err(bad(c));
        }
        desc = &desc[1..];
        array[i * 3 + off as usize] = num;
    }
    let c = desc.first();
    if c != Some(&b',') {
        return Err(bad(c));
    }
    Ok(&desc[1..])
}

/// A row or a column, for the solver to go along.
#[derive(Clone, Copy)]
struct RowCol {
    /// Its first square, and the step to the next.
    i: i32,
    di: i32,
    /// How many squares.
    n: i32,
    column: bool,
    num: i32,
}

impl RowCol {
    fn squares(self) -> impl Iterator<Item = usize> {
        (0..self.n).map(move |j| (self.i + j * self.di) as usize)
    }
}

/// A rule of the solver that is tried on one row or column, given how
/// many of its squares are set to each kind.
type Rule = fn(&mut State, RowCol, &mut [i32; 4]) -> i32;

const DX: [i32; 4] = [-1, 1, 0, 0];
const DY: [i32; 4] = [0, 0, -1, 1];

impl State {
    fn new(w: i32, h: i32) -> State {
        let wh = w * h;
        State {
            w,
            h,
            wh,
            grid: vec![EMPTY; wh as usize],
            flags: vec![0; wh as usize],
            solved: false,
            completed: false,
            numbered: false,
            counts_done: vec![false; ((h + w) * 2) as usize],
            common: Rc::new(Common {
                dominoes: (0..wh).collect(),
                rowcount: vec![0; (h * 3) as usize],
                colcount: vec![0; (w * 3) as usize],
            }),
        }
    }

    /// The layout and numbers, while the game is still being made and
    /// no other state shares them.
    fn common_mut(&mut self) -> &mut Common {
        Rc::get_mut(&mut self.common).expect("the layout is shared")
    }

    fn clear(&mut self) {
        self.solved = false;
        self.completed = false;
        self.numbered = false;
        self.counts_done.fill(false);
        self.grid.fill(EMPTY);
        self.flags.fill(0);
        let wh = self.wh;
        let common = self.common_mut();
        common.rowcount.fill(0);
        common.colcount.fill(0);
        common.dominoes = (0..wh).collect();
    }

    fn ingrid(&self, x: i32, y: i32) -> bool {
        x >= 0 && x < self.w && y >= 0 && y < self.h
    }

    fn possible(&self, i: usize, which: i32) -> bool {
        self.flags[i] & notflag(which) == 0
    }

    /// `new_game_int`: the game a description describes, or what is
    /// wrong with it.
    fn from_desc(params: &Params, desc: &[u8]) -> Result<State, &'static CStr> {
        let mut state = State::new(params.w, params.h);
        let (w, h) = (state.w, state.h);
        let common = Rc::get_mut(&mut state.common).unwrap();

        // The numbers along the top, down the left, along the bottom and
        // down the right.
        let desc = readrow(desc, w, &mut common.colcount, POSITIVE)?;
        let desc = readrow(desc, h, &mut common.rowcount, POSITIVE)?;
        let desc = readrow(desc, w, &mut common.colcount, NEGATIVE)?;
        let mut desc = readrow(desc, h, &mut common.rowcount, NEGATIVE)?;

        // How many are neutral follows where both are given. A square
        // that is not part of a domino counts as neutral for good.
        for (count, across, what) in [
            (&mut common.colcount, h, c"Column counts inconsistent"),
            (&mut common.rowcount, w, c"Row counts inconsistent"),
        ] {
            for line in count.chunks_mut(3) {
                if line[POSITIVE as usize] < 0 || line[NEGATIVE as usize] < 0 {
                    line[NEUTRAL as usize] = -1;
                } else {
                    line[NEUTRAL as usize] = across - line[POSITIVE as usize] - line[NEGATIVE as usize];
                    if line[NEUTRAL as usize] < 0 {
                        return Err(what);
                    }
                }
            }
        }

        for idx in 0..state.wh {
            let other = loop {
                let c = desc.first().copied();
                desc = desc.get(1..).unwrap_or(&[]);
                match c {
                    Some(b'L') => break idx + 1,
                    Some(b'R') => break idx - 1,
                    Some(b'T') => break idx + w,
                    Some(b'B') => break idx - w,
                    Some(b'*') => break idx,
                    Some(b',') => {} // A spacer.
                    None => return Err(TOO_SHORT),
                    Some(_) => return Err(BAD_CHAR),
                }
            };
            common.dominoes[idx as usize] = other;
        }

        // Each end of a domino must point at the other.
        for idx in 0..state.wh {
            let other = common.dominoes[idx as usize];
            if other < 0
                || other >= state.wh
                || (other % w != idx % w && other / w != idx / w)
                || common.dominoes[other as usize] != idx
            {
                return Err(c"Domino descriptions inconsistent");
            }
            if other == idx {
                state.grid[idx as usize] = NEUTRAL;
                state.flags[idx as usize] |= GS_SET;
            }
        }
        state.numbered = true;
        Ok(state)
    }

    fn generate_desc(&self) -> String {
        let (w, h) = (self.w, self.h);
        let common = &self.common;
        let mut desc = String::new();
        for which in [POSITIVE, NEGATIVE] {
            for x in 0..w {
                desc.push(n2c(common.colcount[(x * 3 + which) as usize]));
            }
            desc.push(',');
            for y in 0..h {
                desc.push(n2c(common.rowcount[(y * 3 + which) as usize]));
            }
            desc.push(',');
        }
        for idx in 0..self.wh {
            let other = common.dominoes[idx as usize];
            desc.push(if other == idx {
                '*'
            } else if other == idx + 1 {
                'L'
            } else if other == idx - 1 {
                'R'
            } else if other == idx + w {
                'T'
            } else if other == idx - w {
                'B'
            } else {
                panic!("mad domino orientation")
            });
        }
        desc
    }

    fn rowcol(&self, num: i32, column: bool) -> RowCol {
        if column {
            RowCol { i: num, di: self.w, n: self.h, column, num }
        } else {
            RowCol { i: num * self.w, di: 1, n: self.w, column, num }
        }
    }

    /// The numbers that row or column is to have of each kind.
    fn targets(&self, rc: RowCol) -> [i32; 3] {
        let counts = if rc.column { &self.common.colcount } else { &self.common.rowcount };
        let at = rc.num as usize * 3;
        [counts[at], counts[at + 1], counts[at + 2]]
    }

    /// How many squares of a row or column hold `which`, or with
    /// `which` below 0, how many hold nothing yet.
    fn count_rowcol(&self, num: i32, column: bool, which: i32) -> i32 {
        self.rowcol(num, column)
            .squares()
            .filter(|&i| {
                if which < 0 {
                    self.grid[i] == EMPTY && self.flags[i] & GS_SET == 0
                } else {
                    self.grid[i] == which
                }
            })
            .count() as i32
    }

    /// 1 if the grid is finished and right, -1 if something in it is
    /// wrong, and 0 otherwise. Marks the ends that are beside one of
    /// the same sign.
    fn check_completion(&mut self) -> i32 {
        let (w, h) = (self.w, self.h);
        let mut wrong = false;
        let mut incomplete = false;

        for which in [POSITIVE, NEGATIVE] {
            for (n, column) in [(w, true), (h, false)] {
                for i in 0..n {
                    let target = self.targets(self.rowcol(i, column))[which as usize];
                    if target == -1 {
                        continue; // No number to go by.
                    }
                    let count = self.count_rowcol(i, column, which);
                    incomplete |= count < target;
                    wrong |= count > target;
                }
            }
        }

        // Every domino filled in, and no two ends alike side by side.
        for flags in self.flags.iter_mut() {
            *flags &= !GS_ERROR;
        }
        for x in 0..w {
            for y in 0..h {
                let idx = (y * w + x) as usize;
                if self.common.dominoes[idx] == idx as i32 {
                    continue;
                }
                if self.flags[idx] & GS_SET == 0 {
                    incomplete = true;
                }
                let which = self.grid[idx];
                if which != NEUTRAL {
                    for (xx, yy) in [(x, y - 1), (x, y + 1), (x - 1, y), (x + 1, y)] {
                        if self.ingrid(xx, yy) && self.grid[(yy * w + xx) as usize] == which {
                            wrong = true;
                            self.flags[(yy * w + xx) as usize] |= GS_ERROR;
                            self.flags[idx] |= GS_ERROR;
                        }
                    }
                }
            }
        }
        if wrong {
            -1
        } else if incomplete {
            0
        } else {
            1
        }
    }

    // ---- The solver ----
    //
    // Each step returns a number below 0 if it found the puzzle to be
    // impossible, and otherwise how much it did.

    fn solve_clearflags(&mut self) {
        for i in 0..self.wh as usize {
            self.flags[i] &= !GS_NOTMASK;
            if self.common.dominoes[i] != i as i32 {
                self.flags[i] &= !GS_SET;
            }
        }
    }

    /// Notes that square `i` cannot be `which`, and so that the other
    /// end of its domino cannot be the opposite.
    fn solve_unflag(&mut self, i: usize, which: i32) -> i32 {
        let ii = self.common.dominoes[i] as usize;
        if ii == i {
            return 0;
        }

        if self.flags[i] & GS_SET != 0 && self.grid[i] == which {
            return -1;
        }
        if self.flags[ii] & GS_SET != 0 && self.grid[ii] == opposite(which) {
            return -1;
        }
        let mut ret = 0;
        if self.possible(i, which) {
            self.flags[i] |= notflag(which);
            ret += 1;
        }
        if self.possible(ii, opposite(which)) {
            self.flags[ii] |= notflag(opposite(which));
            ret += 1;
        }
        ret
    }

    fn solve_unflag_surrounds(&mut self, i: usize, which: i32) -> i32 {
        let (x, y) = (i as i32 % self.w, i as i32 / self.w);
        for j in 0..4 {
            let (xx, yy) = (x + DX[j], y + DY[j]);
            if !self.ingrid(xx, yy) {
                continue;
            }
            if self.solve_unflag((yy * self.w + xx) as usize, which) < 0 {
                return -1;
            }
        }
        0
    }

    /// Makes square `i` hold `which` and the other end of its domino the
    /// opposite, and rules the same signs out of the squares beside
    /// them.
    fn solve_set(&mut self, i: usize, which: i32) -> i32 {
        let ii = self.common.dominoes[i] as usize;

        if self.flags[i] & GS_SET != 0 {
            return if self.grid[i] == which { 0 } else { -1 };
        }
        if self.flags[ii] & GS_SET != 0 && self.grid[ii] != opposite(which) {
            return -1;
        }
        if !self.possible(i, which) || !self.possible(ii, opposite(which)) {
            return -1;
        }

        if which != NEUTRAL {
            if self.solve_unflag_surrounds(i, which) < 0 {
                return -1;
            }
            if self.solve_unflag_surrounds(ii, opposite(which)) < 0 {
                return -1;
            }
        }

        self.grid[i] = which;
        self.grid[ii] = opposite(which);
        self.flags[i] |= GS_SET;
        self.flags[ii] |= GS_SET;
        1
    }

    /// How many squares of a row or column are set to each kind, and
    /// how many of the rest could still be each.
    fn solve_counts(&self, rc: RowCol) -> ([i32; 4], [i32; 4]) {
        let mut counts = [0; 4];
        let mut unset = [0; 4];
        for i in rc.squares() {
            if self.flags[i] & GS_SET != 0 {
                counts[self.grid[i] as usize] += 1;
            } else {
                for which in 0..=2 {
                    if self.possible(i, which) {
                        unset[which as usize] += 1;
                    }
                }
            }
        }
        (counts, unset)
    }

    /// A row or column that has all it is to have of one kind can have
    /// no more, and one that needs every square that could still be of
    /// a kind has them all.
    fn solve_checkfull(&mut self, rc: RowCol, _counts: &mut [i32; 4]) -> i32 {
        assert!(self.numbered);
        let mut didsth = 0;
        // (Counted once, not again after each kind.)
        let (counts, unset) = self.solve_counts(rc);
        let targets = self.targets(rc);

        for which in 0..=2 {
            let target = targets[which as usize];
            if target == -1 {
                continue;
            }
            if target < counts[which as usize] {
                return -1;
            }
            if target == counts[which as usize] {
                for i in rc.squares() {
                    if self.flags[i] & GS_SET != 0 || !self.possible(i, which) {
                        continue;
                    }
                    if self.solve_unflag(i, which) < 0 {
                        return -1;
                    }
                    didsth = 1;
                }
            } else if target - counts[which as usize] == unset[which as usize] {
                for i in rc.squares() {
                    if self.flags[i] & GS_SET != 0 || !self.possible(i, which) {
                        continue;
                    }
                    if self.solve_set(i, which) < 0 {
                        return -1;
                    }
                    didsth = 1;
                }
            }
        }
        didsth
    }

    /// Sets what is already on the grid, as the solver sets things.
    fn solve_startflags(&mut self) -> i32 {
        for x in 0..self.w {
            for y in 0..self.h {
                let i = (y * self.w + x) as usize;
                if self.common.dominoes[i] == i as i32 {
                    continue;
                }
                if (self.grid[i] != NEUTRAL || self.flags[i] & GS_SET != 0)
                    && self.solve_set(i, self.grid[i]) < 0
                {
                    return -1;
                }
            }
        }
        0
    }

    /// Tries a rule on every column and then every row.
    fn solve_rowcols(&mut self, rule: Rule) -> i32 {
        let mut didsth = 0;
        for (n, column) in [(self.w, true), (self.h, false)] {
            for num in 0..n {
                let rc = self.rowcol(num, column);
                let (mut counts, _) = self.solve_counts(rc);
                let ret = rule(self, rc, &mut counts);
                if ret < 0 {
                    return ret;
                }
                didsth += ret;
            }
        }
        didsth
    }

    /// A square with two kinds ruled out is the third.
    fn solve_force(&mut self) -> i32 {
        let mut didsth = 0;
        for i in 0..self.wh as usize {
            if self.flags[i] & GS_SET != 0 || self.common.dominoes[i] == i as i32 {
                continue;
            }
            let f = self.flags[i] & GS_NOTMASK;
            let which = if f == GS_NOTPOSITIVE | GS_NOTNEGATIVE {
                NEUTRAL
            } else if f == GS_NOTPOSITIVE | GS_NOTNEUTRAL {
                NEGATIVE
            } else if f == GS_NOTNEGATIVE | GS_NOTNEUTRAL {
                POSITIVE
            } else {
                continue;
            };
            if self.solve_set(i, which) < 0 {
                return -1;
            }
            didsth = 1;
        }
        didsth
    }

    /// A domino neither end of which can be positive, or neither
    /// negative, is neutral.
    fn solve_neither(&mut self) -> i32 {
        let mut didsth = 0;
        for i in 0..self.wh as usize {
            if self.flags[i] & GS_SET != 0 {
                continue;
            }
            let j = self.common.dominoes[i] as usize;
            if i == j {
                continue;
            }
            if (self.flags[i] & GS_NOTPOSITIVE != 0 && self.flags[j] & GS_NOTPOSITIVE != 0)
                || (self.flags[i] & GS_NOTNEGATIVE != 0 && self.flags[j] & GS_NOTNEGATIVE != 0)
            {
                if self.solve_set(i, NEUTRAL) < 0 {
                    return -1;
                }
                didsth = 1;
            }
        }
        didsth
    }

    /// A domino that lies along the row or column and is known to be a
    /// magnet gives it one of each sign, whichever way round. If that
    /// fills a sign's number, the other squares have none of it.
    fn solve_advancedfull(&mut self, rc: RowCol, counts: &mut [i32; 4]) -> i32 {
        let targets = self.targets(rc);
        let (pos, neg) = (POSITIVE as usize, NEGATIVE as usize);

        if targets[pos] == -1 && targets[neg] == -1 {
            return 0;
        }
        if targets[pos] >= 0
            && counts[pos] == targets[pos]
            && targets[neg] >= 0
            && counts[neg] == targets[neg]
        {
            return 0; // Both are full already.
        }

        for i in rc.squares() {
            self.flags[i] &= !GS_MARK;
        }
        let mut nfound = 0;
        for i in rc.squares() {
            if self.flags[i] & GS_SET != 0 {
                continue;
            }
            if self.common.dominoes[i] != i as i32 + rc.di {
                continue;
            }
            let other = i + rc.di as usize;
            if self.flags[i] & GS_NOTMASK != GS_NOTNEUTRAL || self.flags[other] & GS_NOTMASK != GS_NOTNEUTRAL
            {
                continue;
            }
            self.flags[i] |= GS_MARK;
            self.flags[other] |= GS_MARK;
            nfound += 1;
        }
        if nfound == 0 {
            return 0;
        }

        counts[pos] += nfound;
        counts[neg] += nfound;
        let clearpos = targets[pos] >= 0 && counts[pos] == targets[pos];
        let clearneg = targets[neg] >= 0 && counts[neg] == targets[neg];
        if !clearpos && !clearneg {
            return 0;
        }

        let mut ret = 0;
        for i in rc.squares() {
            if self.flags[i] & (GS_SET | GS_MARK) != 0 {
                continue;
            }
            if clearpos && self.flags[i] & GS_NOTPOSITIVE == 0 {
                if self.solve_unflag(i, POSITIVE) < 0 {
                    return -1;
                }
                ret += 1;
            }
            if clearneg && self.flags[i] & GS_NOTNEGATIVE == 0 {
                if self.solve_unflag(i, NEGATIVE) < 0 {
                    return -1;
                }
                ret += 1;
            }
        }
        ret
    }

    /// With one neutral square still to place in a row or column, no
    /// domino that lies along it is neutral.
    fn solve_nonneutral(&mut self, rc: RowCol, counts: &mut [i32; 4]) -> i32 {
        if self.targets(rc)[NEUTRAL as usize] != counts[NEUTRAL as usize] + 1 {
            return 0;
        }
        let mut ret = 0;
        for i in rc.squares() {
            if self.flags[i] & GS_SET != 0 || self.common.dominoes[i] != i as i32 + rc.di {
                continue;
            }
            if self.flags[i] & GS_NOTNEUTRAL == 0 {
                if self.solve_unflag(i, NEUTRAL) < 0 {
                    return -1;
                }
                ret += 1;
            }
        }
        ret
    }

    /// Where every square left is a magnet's, one more of one sign than
    /// of the other is wanted, and just one run of squares left is of
    /// odd length, that run begins (and ends) with the sign of which
    /// there is one more.
    fn solve_oddlength(&mut self, rc: RowCol, counts: &mut [i32; 4]) -> i32 {
        let targets = self.targets(rc);
        if targets[NEUTRAL as usize] != counts[NEUTRAL as usize] {
            return 0;
        }
        let tpos = targets[POSITIVE as usize] - counts[POSITIVE as usize];
        let tneg = targets[NEGATIVE as usize] - counts[NEGATIVE as usize];
        let extra = if tpos == tneg + 1 {
            POSITIVE
        } else if tneg == tpos + 1 {
            NEGATIVE
        } else {
            return 0;
        };

        let mut start = usize::MAX;
        let mut length = 0;
        let mut startodd = None;
        let mut inempty = false;
        for i in rc.squares() {
            if self.flags[i] & GS_SET != 0 {
                if inempty {
                    if length % 2 != 0 {
                        if startodd.is_some() {
                            return 0; // Two of them.
                        }
                        startodd = Some(start);
                    }
                    inempty = false;
                }
            } else if inempty {
                length += 1;
            } else {
                start = i;
                length = 1;
                inempty = true;
            }
        }
        if inempty && length % 2 != 0 {
            if startodd.is_some() {
                return 0;
            }
            startodd = Some(start);
        }
        startodd.map_or(0, |start| self.solve_set(start, extra))
    }

    /// If as many of one sign are still wanted in a row or column as
    /// there are dominoes with a square left in it, none of those
    /// squares is neutral.
    fn solve_countdominoes_neutral(&mut self, rc: RowCol, counts: &mut [i32; 4]) -> i32 {
        let targets = self.targets(rc);
        let (pos, neg) = (POSITIVE as usize, NEGATIVE as usize);
        if targets[pos] == -1 && targets[neg] == -1 {
            return 0;
        }

        let mut ndom = 0;
        for i in rc.squares() {
            if self.flags[i] & GS_SET != 0 {
                continue;
            }
            assert!(self.grid[i] == EMPTY);
            // Not squares on their own, nor the second of a domino.
            let other = self.common.dominoes[i];
            if other == i as i32 || other == i as i32 - rc.di {
                continue;
            }
            ndom += 1;
        }

        let nonn = (targets[pos] != -1 && targets[pos] - counts[pos] == ndom)
            || (targets[neg] != -1 && targets[neg] - counts[neg] == ndom);
        if !nonn {
            return 0;
        }

        let mut ret = 0;
        for i in rc.squares() {
            if self.flags[i] & GS_SET != 0 {
                continue;
            }
            if self.flags[i] & GS_NOTNEUTRAL == 0 {
                if self.solve_unflag(i, NEUTRAL) < 0 {
                    return -1;
                }
                ret += 1;
            }
        }
        ret
    }

    /// How many squares of the domino that begins at `i`, of those in
    /// this row or column, could be `which`.
    fn solve_domino_count(&self, rc: RowCol, i: usize, which: i32) -> i32 {
        let other = self.common.dominoes[i];
        if other == i as i32 || other == i as i32 - rc.di {
            return 0;
        }
        if self.flags[i] & GS_SET != 0 {
            return 0;
        }
        let mut nposs = 0;
        if self.possible(i, which) {
            nposs += 1;
        }
        if other == i as i32 + rc.di && self.possible(i + rc.di as usize, which) {
            nposs += 1;
        }
        nposs
    }

    /// If as many of a sign are still wanted as there are dominoes that
    /// could hold one, each of those dominoes holds one; and where only
    /// one of its squares could, that square does.
    fn solve_countdominoes_nonneutral(&mut self, rc: RowCol, counts: &mut [i32; 4]) -> i32 {
        let targets = self.targets(rc);
        let mut didsth = 0;
        // (The C does not start the count again for the second sign.)
        let mut ndom = 0;

        for which in [POSITIVE, NEGATIVE] {
            if targets[which as usize] == -1 {
                continue;
            }
            for i in rc.squares() {
                if self.solve_domino_count(rc, i, which) > 0 {
                    ndom += 1;
                }
            }
            if targets[which as usize] - counts[which as usize] != ndom {
                continue;
            }
            for i in rc.squares() {
                if self.solve_domino_count(rc, i, which) == 1 {
                    let toset = if self.possible(i, which) {
                        i
                    } else {
                        assert!(self.common.dominoes[i] == i as i32 + rc.di);
                        assert!(self.possible(i + rc.di as usize, which));
                        i + rc.di as usize
                    };
                    if self.solve_set(toset, which) < 0 {
                        return -1;
                    }
                    didsth += 1;
                }
            }
        }
        didsth
    }

    /// Solves as far as the rules of that difficulty go, from what is
    /// on the grid. Returns as `check_completion` does.
    fn solve_state(&mut self, diff: i32) -> i32 {
        self.solve_clearflags();
        if self.solve_startflags() < 0 {
            return -1;
        }

        // The first two are all that Easy has.
        const RULES: [Rule; 6] = [
            State::solve_checkfull,
            State::solve_oddlength,
            State::solve_advancedfull,
            State::solve_nonneutral,
            State::solve_countdominoes_neutral,
            State::solve_countdominoes_nonneutral,
        ];
        let rules = if diff < DIFF_TRICKY { &RULES[..2] } else { &RULES[..] };

        'again: loop {
            for step in [State::solve_force, State::solve_neither] {
                let ret = step(self);
                if ret > 0 {
                    continue 'again;
                }
                if ret < 0 {
                    return -1;
                }
            }
            for &rule in rules {
                let ret = self.solve_rowcols(rule);
                if ret < 0 {
                    return -1;
                }
                if ret > 0 {
                    continue 'again;
                }
            }
            break;
        }
        self.check_completion()
    }

    /// The moves that take one state to another.
    fn diff(&self, dst: &State, issolve: bool) -> String {
        let mut ret = String::new();
        if issolve {
            ret.push_str("S;");
        }
        for x in 0..dst.w {
            for y in 0..dst.h {
                let i = (y * dst.w + x) as usize;
                if self.common.dominoes[i] == i as i32 {
                    continue;
                }
                if self.grid[i] != dst.grid[i] || (self.flags[i] & GS_SET) != (dst.flags[i] & GS_SET) {
                    let c = if dst.grid[i] == EMPTY && dst.flags[i] & GS_SET == 0 {
                        ' '
                    } else {
                        grid2char(dst.grid[i])
                    };
                    ret.push_str(&format!("{c}{x},{y};"));
                }
            }
        }
        ret
    }

    /// The first two rules, which need no numbers: 1 if they fill the
    /// grid, 0 if not, -1 if they find it impossible.
    fn solve_unnumbered(&mut self) -> i32 {
        'again: loop {
            for step in [State::solve_force, State::solve_neither] {
                let ret = step(self);
                if ret > 0 {
                    continue 'again;
                }
                if ret < 0 {
                    return -1;
                }
            }
            break;
        }
        if self.flags.iter().any(|&f| f & GS_SET == 0) {
            0
        } else {
            1
        }
    }

    /// Fills the dominoes in, in random order: a few neutral, then
    /// magnets wherever one will go. (More neutral ones than that make
    /// puzzles that cannot be solved; fewer, puzzles that are too
    /// easy.)
    fn lay_dominoes(&mut self, rs: &mut RandomState, scratch: &mut [i32]) -> i32 {
        let wh = self.wh as usize;
        for i in 0..wh {
            scratch[i] = i as i32;
            self.grid[i] = EMPTY;
            self.flags[i] = if self.common.dominoes[i] == i as i32 { GS_SET } else { 0 };
        }
        rs.shuffle(scratch);

        let n_initial_neutral = if wh > 100 { 5 } else { wh / 10 };
        let mut ret = 0;

        for n in 0..wh {
            let i = scratch[n] as usize;
            if self.flags[i] & GS_SET != 0 {
                continue; // Laid already.
            }

            // A neutral domino can go anywhere.
            assert!(self.flags[i] & GS_NOTNEUTRAL == 0);

            ret = if n < n_initial_neutral {
                self.solve_set(i, NEUTRAL)
            } else if self.flags[i] & GS_NOTPOSITIVE == 0 {
                self.solve_set(i, POSITIVE)
            } else if self.flags[i] & GS_NOTNEGATIVE == 0 {
                self.solve_set(i, NEGATIVE)
            } else {
                self.solve_set(i, NEUTRAL)
            };
            if ret == 0 {
                ret = -1;
                break;
            }

            ret = self.solve_unnumbered();
            if ret != 0 {
                break;
            }
        }
        ret
    }

    /// Fills the dominoes in another way, for grids too large for the
    /// puzzles `lay_dominoes` makes to be ones the solver can do.
    ///
    /// Filled in random order, as there, neighbouring magnets start out
    /// of step with one another all over the grid, and wherever two
    /// patches that are out of step meet there have to be neutral
    /// dominoes between them: a tenth of a large grid is neutral, the
    /// numbers no longer say where, and the solver cannot begin. Here
    /// the same choice is made at each square (positive if it can be,
    /// then negative, then neutral), but in order of distance from a
    /// few squares picked at random, so that the magnets grow outwards
    /// from those in step, and the only neutral dominoes are where
    /// what grew from one meets what grew from another. Returns how
    /// many squares are neutral dominoes.
    fn lay_outwards(&mut self, rs: &mut RandomState, starts: usize) -> usize {
        let wh = self.wh as usize;
        let w = self.w;
        for i in 0..wh {
            self.grid[i] = EMPTY;
            self.flags[i] = if self.common.dominoes[i] == i as i32 { GS_SET } else { 0 };
        }
        let mut order: Vec<i32> = (0..wh as i32).collect();
        rs.shuffle(&mut order);

        let mut reached = vec![false; wh];
        let mut queue: Vec<usize> = Vec::with_capacity(wh);
        for &i in &order[..starts.min(wh)] {
            reached[i as usize] = true;
            queue.push(i as usize);
        }
        let mut neutral = 0;
        let mut at = 0;
        while at < queue.len() {
            let i = queue[at];
            at += 1;
            if self.flags[i] & GS_SET == 0 {
                let which = if self.flags[i] & GS_NOTPOSITIVE == 0 {
                    POSITIVE
                } else if self.flags[i] & GS_NOTNEGATIVE == 0 {
                    NEGATIVE
                } else {
                    neutral += 2;
                    NEUTRAL
                };
                let ret = self.solve_set(i, which);
                debug_assert!(ret == 1);
            }
            let (x, y) = (i as i32 % w, i as i32 / w);
            for j in 0..4 {
                let (xx, yy) = (x + DX[j], y + DY[j]);
                if self.ingrid(xx, yy) && !reached[(yy * w + xx) as usize] {
                    reached[(yy * w + xx) as usize] = true;
                    queue.push((yy * w + xx) as usize);
                }
            }
        }
        neutral
    }

    /// Lays out dominoes, fills them in, and counts the rows and
    /// columns. With `outwards` they are filled in by `lay_outwards`.
    fn gen_game(&mut self, rs: &mut RandomState, outwards: bool) {
        let mut scratch = vec![0; self.wh as usize];

        self.clear();
        let (w, h) = (self.w, self.h);
        self.common_mut().dominoes = domino_layout(w, h, rs);

        if outwards {
            // From two, three or four squares; and not all in step if
            // that can be helped, which would leave no neutral domino
            // to find. (On the smallest grids it cannot.)
            for _ in 0..OUTWARDS_TRIES {
                let starts = 2 + rs.upto(3) as usize;
                if self.lay_outwards(rs, starts) != 0 {
                    break;
                }
            }
        } else {
            while self.lay_dominoes(rs, &mut scratch) == -1 {}
        }

        let grid = core::mem::take(&mut self.grid);
        let common = self.common_mut();
        common.colcount.fill(0);
        common.rowcount.fill(0);
        for x in 0..w {
            for y in 0..h {
                let val = grid[(y * w + x) as usize];
                common.colcount[(x * 3 + val) as usize] += 1;
                common.rowcount[(y * 3 + val) as usize] += 1;
            }
        }
        self.grid = grid;
        self.numbered = true;
    }

    fn generate_aux(&self) -> String {
        self.grid.iter().map(|&g| grid2char(g)).collect()
    }

    /// Whether the puzzle is of the difficulty asked for. With
    /// `stripclues`, also takes away every number it can be solved
    /// without.
    fn check_difficulty(&mut self, params: &Params, rs: &mut RandomState) -> bool {
        self.grid.fill(EMPTY);

        if params.diff > DIFF_EASY && self.solve_state(params.diff - 1) > 0 {
            return false; // Too easy.
        }
        if self.solve_state(params.diff) <= 0 {
            return false;
        }
        if !params.stripclues {
            return true;
        }

        let grid_correct = self.grid.clone();
        let (w, h) = (self.w, self.h);

        let slen = w * 2 + h * 2;
        let mut scratch: Vec<i32> = (0..slen).collect();
        rs.shuffle(&mut scratch);

        // Each number in turn is taken away, and put back if the puzzle
        // cannot then be solved.
        for &clue in &scratch {
            let mut num = clue;
            let which = if num < w + h {
                POSITIVE
            } else {
                num -= w + h;
                NEGATIVE
            } as usize;
            let column = num < w;
            if !column {
                num -= w;
            }
            let at = num as usize * 3;

            let common = self.common_mut();
            let counts = if column { &mut common.colcount } else { &mut common.rowcount };
            let target = counts[at + which];
            let targetn = counts[at + NEUTRAL as usize];
            counts[at + which] = -1;
            counts[at + NEUTRAL as usize] = -1;

            self.grid.fill(EMPTY);
            let ret = self.solve_state(params.diff);
            assert!(ret != -1);

            if ret == 0 || self.grid != grid_correct {
                let common = self.common_mut();
                let counts = if column { &mut common.colcount } else { &mut common.rowcount };
                counts[at + which] = target;
                counts[at + NEUTRAL as usize] = targetn;
            }
        }
        true
    }

    fn is_clue(&self, x: i32, y: i32) -> bool {
        let (w, h) = (self.w, self.h);
        ((x == -1 || x == w) && y >= 0 && y < h) || ((y == -1 || y == h) && x >= 0 && x < w)
    }

    /// Where a number round the edge comes, counting clockwise from the
    /// top left.
    fn clue_index(&self, x: i32, y: i32) -> i32 {
        let (w, h) = (self.w, self.h);
        if y == -1 {
            x
        } else if x == w {
            w + y
        } else if y == h {
            2 * w + h - x - 1
        } else if x == -1 {
            2 * (w + h) - y - 1
        } else {
            -1
        }
    }

    /// The colour for the number of `which` in a row or column.
    fn count_colour(&self, column: bool, which: i32, index: i32, target: i32) -> i32 {
        let count = self.count_rowcol(index, column, which);
        if count > target || (count < target && self.count_rowcol(index, column, -1) == 0) {
            return COL_ERROR;
        }
        let idx = if column {
            self.clue_index(index, if which == POSITIVE { -1 } else { self.h })
        } else {
            self.clue_index(if which == POSITIVE { -1 } else { self.w }, index)
        };
        if self.counts_done[idx as usize] {
            COL_DONE
        } else {
            COL_TEXT
        }
    }
}

pub struct Ui {
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
}

pub struct DrawState {
    tilesize: i32,
    started: bool,
    w: i32,
    h: i32,
    what: Vec<u32>,
    colwhat: Vec<i32>,
    rowwhat: Vec<i32>,
}

const DS_WHICH_MASK: u32 = 0xf;
const DS_ERROR: u32 = 0x10;
const DS_CURSOR: u32 = 0x20;
const DS_SET: u32 = 0x40;
const DS_NOTPOS: u32 = 0x80;
const DS_NOTNEG: u32 = 0x100;
const DS_NOTNEU: u32 = 0x200;
const DS_FLASH: u32 = 0x400;

fn border(tilesize: i32) -> i32 {
    tilesize / 8
}

impl DrawState {
    fn coord(&self, x: i32) -> i32 {
        (x + 1) * self.tilesize + border(self.tilesize)
    }

    fn fromcoord(&self, x: i32) -> i32 {
        (x - border(self.tilesize)) / self.tilesize - 1
    }

    /// The number at the end of a row or column, on a square of its
    /// own.
    fn draw_num(&self, dr: &mut Drawing, column: bool, which: i32, idx: i32, colbg: i32, col: i32, num: i32) {
        if num < 0 {
            return;
        }
        let ts = self.tilesize;
        let buf = format!("{num}");
        let tsz = if buf.len() == 1 { 7 * ts / 10 } else { (9 * ts / 10) / buf.len() as i32 };

        let (mut cx, mut cy) = (border(ts), border(ts));
        if column {
            cx += ts * (idx + 1);
            if which == NEGATIVE {
                cy += ts * (self.h + 1);
            }
        } else {
            if which == NEGATIVE {
                cx += ts * (self.w + 1);
            }
            cy += ts * (idx + 1);
        }

        dr.rect(cx, cy, ts, ts, colbg);
        dr.text(
            cx + ts / 2,
            cy + ts / 2,
            ffi::FONT_VARIABLE,
            tsz,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            col,
            &buf,
        );
        dr.update(cx, cy, ts, ts);
    }

    /// A plus or a minus, a cross for a neutral square, or a question
    /// mark for one that is not neutral.
    fn draw_sym(&self, dr: &mut Drawing, x: i32, y: i32, which: i32, col: i32) {
        let ts = self.tilesize;
        let (ccx, ccy) = (self.coord(x) + ts / 2, self.coord(y) + ts / 2);
        let roff = ts / 4;
        let rsz = 2 * roff + 1;
        let soff = ts / 16;
        let ssz = 2 * soff + 1;

        if which == POSITIVE || which == NEGATIVE {
            dr.rect(ccx - roff, ccy - soff, rsz, ssz, col);
            if which == POSITIVE {
                dr.rect(ccx - soff, ccy - roff, ssz, rsz, col);
            }
        } else if col == COL_NOT {
            dr.text(
                ccx,
                ccy,
                ffi::FONT_VARIABLE,
                7 * ts / 10,
                ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                col,
                "?",
            );
        } else {
            dr.line(ccx - roff, ccy - roff, ccx + roff, ccy + roff, col);
            dr.line(ccx + roff, ccy - roff, ccx - roff, ccy + roff, col);
        }
    }

    /// One square's half of its domino, `perc` percent of full size, in
    /// colour `bg`, with the symbol for `which` on it if `fg` is not
    /// -1.
    #[allow(clippy::too_many_arguments)]
    fn draw_tile_col(
        &self,
        dr: &mut Drawing,
        dominoes: &[i32],
        x: i32,
        y: i32,
        which: i32,
        bg: i32,
        fg: i32,
        perc: i32,
    ) {
        #[derive(PartialEq)]
        enum Type {
            L,
            R,
            T,
            B,
        }
        let ts = self.tilesize;
        let (cx, cy) = (self.coord(x), self.coord(y));

        // The gap round it is a sixteenth of a square at full size and
        // half a square at none.
        let gutter = (ts / 16) + ((100 - perc) * (7 * ts / 16)) / 100;
        let radius = (perc * (ts / 8)) / 100;
        let coffset = gutter + radius;

        let i = y * self.w + x;
        let other = dominoes[i as usize];
        let kind = if other == i {
            return;
        } else if other == i + 1 {
            Type::L
        } else if other == i - 1 {
            Type::R
        } else if other == i + self.w {
            Type::T
        } else if other == i - self.w {
            Type::B
        } else {
            panic!("mad domino orientation")
        };

        // Round corners at the end that is not joined on.
        if kind == Type::L || kind == Type::T {
            dr.circle(cx + coffset, cy + coffset, radius, bg, bg);
        }
        if kind == Type::R || kind == Type::T {
            dr.circle(cx + ts - 1 - coffset, cy + coffset, radius, bg, bg);
        }
        if kind == Type::L || kind == Type::B {
            dr.circle(cx + coffset, cy + ts - 1 - coffset, radius, bg, bg);
        }
        if kind == Type::R || kind == Type::B {
            dr.circle(cx + ts - 1 - coffset, cy + ts - 1 - coffset, radius, bg, bg);
        }

        for i in 0..2 {
            let (a, b) = if i != 0 { (gutter, coffset) } else { (coffset, gutter) };
            let (mut x1, mut y1) = (cx + a, cy + b);
            let (mut x2, mut y2) = (cx + ts - 1 - a, cy + ts - 1 - b);
            match kind {
                Type::L => x2 = cx + ts,
                Type::R => x1 = cx,
                Type::T => y2 = cy + ts,
                Type::B => y1 = cy,
            }
            dr.rect(x1, y1, x2 - x1 + 1, y2 - y1 + 1, bg);
        }

        if fg != -1 {
            self.draw_sym(dr, x, y, which, fg);
        }
    }

    fn draw_tile(&self, dr: &mut Drawing, dominoes: &[i32], x: i32, y: i32, flags: u32) {
        let ts = self.tilesize;
        let (cx, cy) = (self.coord(x), self.coord(y));
        let mut which = (flags & DS_WHICH_MASK) as i32;
        let flags = flags & !DS_WHICH_MASK;
        let mut perc = 100;

        dr.rect(cx, cy, ts, ts, COL_BACKGROUND);

        let bg = if flags & DS_CURSOR != 0 {
            COL_CURSOR
        } else if which == POSITIVE {
            COL_POSITIVE
        } else if which == NEGATIVE {
            COL_NEGATIVE
        } else if flags & DS_SET != 0 {
            COL_NEUTRAL
        } else {
            COL_LOWLIGHT
        };

        let fg;
        if which == EMPTY && flags & DS_SET == 0 {
            // Nothing is drawn unless something is ruled out.
            let mut notwhich = -1;
            if flags & DS_NOTPOS != 0 {
                notwhich = POSITIVE;
            }
            if flags & DS_NOTNEG != 0 {
                notwhich = NEGATIVE;
            }
            if flags & DS_NOTNEU != 0 {
                notwhich = NEUTRAL;
            }
            if notwhich != -1 {
                which = notwhich;
                fg = COL_NOT;
            } else {
                fg = -1;
            }
        } else {
            fg = if flags & DS_ERROR != 0 {
                COL_ERROR
            } else if flags & DS_CURSOR != 0 {
                COL_TEXT
            } else {
                COL_BACKGROUND
            };
        }

        dr.rect(cx, cy, ts, ts, COL_BACKGROUND);

        if flags & DS_FLASH != 0 {
            self.draw_tile_col(dr, dominoes, x, y, which, COL_HIGHLIGHT, -1, perc);
            perc = 3 * perc / 4;
        }
        self.draw_tile_col(dr, dominoes, x, y, which, bg, fg, perc);

        dr.update(cx, cy, ts, ts);
    }
}

pub struct Magnets;

impl Game for Magnets {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Magnets";
    const WINHELP_TOPIC: &'static CStr = c"games.magnets";
    const HTMLHELP_TOPIC: &'static CStr = c"magnets";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        preset(DEFAULT_PRESET)
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let i = usize::try_from(i).ok().filter(|&i| i < PRESETS.len())?;
        let p = preset(i);
        let name = format!(
            "{}x{} {}{}",
            p.w,
            p.h,
            DIFFNAMES[p.diff as usize],
            if p.stripclues { ", strip clues" } else { "" }
        );
        Some((name, p))
    }

    fn decode_params(ret: &mut Params, string: &[u8]) {
        let mut s = string;
        ret.w = atoi(s);
        ret.h = ret.w;
        s = &s[digits(s)..];
        if s.first() == Some(&b'x') {
            s = &s[1..];
            ret.h = atoi(s);
            s = &s[digits(s)..];
        }

        ret.diff = DIFF_EASY;
        if s.first() == Some(&b'd') {
            s = &s[1..];
            for (i, &c) in DIFFCHARS.iter().enumerate() {
                if s.first() == Some(&c) {
                    ret.diff = i as i32;
                }
            }
            if !s.is_empty() {
                s = &s[1..];
            }
        }

        ret.stripclues = s.first() == Some(&b'S');
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut buf = format!("{}x{}", params.w, params.h);
        if full {
            buf.push('d');
            buf.push(DIFFCHARS[params.diff as usize] as char);
            if params.stripclues {
                buf.push('S');
            }
        }
        buf
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Tricky",
                kws: None,
                selected: params.diff,
            },
            ConfigItem::Boolean { name: c"Strip clues", kw: None, value: params.stripclues },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            diff: cfg.choice(2),
            stripclues: cfg.boolean(3),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 2 {
            return Some(c"Width must be at least two");
        }
        if params.h < 2 {
            return Some(c"Height must be at least two");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        // A row can have a sign in every other square, and there are
        // characters for the numbers up to 61. (The C has no such
        // check.)
        if params.w > 2 * MAX_COUNT || params.h > 2 * MAX_COUNT {
            return Some(c"Width and height must be at most 122");
        }
        if params.diff >= DIFF_TRICKY {
            if params.w < 5 && params.h < 5 {
                return Some(c"Either width or height must be at least five for Tricky");
            }
        } else if params.w < 3 && params.h < 3 {
            return Some(c"Either width or height must be at least three");
        }
        if params.diff < 0 || params.diff >= DIFFCOUNT {
            return Some(c"Unknown difficulty level");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        // The C fills grids in until one is a puzzle its solver can do,
        // and fewer and fewer are as they get larger: one in 25 at 10x9,
        // one in 5,000 at 14x14, one in 40,000 at 17x17, and none was
        // found in 25,000 at 20x20. So here, unless the original way is
        // asked for, it is tried only so many times (16,000 at 14x14,
        // 1,000 at 17x17, 100 at 20x20).
        let tries = (!original_generators()).then(|| {
            let r = C_AREA / (params.w as f64 * params.h as f64);
            ((C_TRIES * r * r * r * r * r * r * r) as u64).max(1)
        });
        let (desc, aux) = generate(params, rs, tries);
        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        State::from_desc(params, desc).err()
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        State::from_desc(params, desc).expect("new_game failed to unpick")
    }

    fn solve(orig: &State, curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let mut solved = curr.clone();

        if let Some(aux) = aux.filter(|aux| aux.len() == orig.wh as usize) {
            for (i, &c) in aux.iter().enumerate() {
                solved.grid[i] = char2grid(c);
                solved.flags[i] |= GS_SET;
            }
            return Ok(curr.diff(&solved, true));
        }

        if solved.solve_state(DIFFCOUNT) > 0 {
            return Ok(curr.diff(&solved, true));
        }
        let mut solved = orig.clone();
        let ret = solved.solve_state(DIFFCOUNT);
        if ret > 0 {
            return Ok(curr.diff(&solved, true));
        }
        Err(if ret < 0 { c"Puzzle is impossible." } else { c"Unable to solve puzzle." })
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w, state.h);
        let common = &state.common;
        let mut ret = String::new();
        let hborder = |ret: &mut String| {
            ret.push_str(" +");
            for _ in 0..w * 2 - 1 {
                ret.push('-');
            }
            ret.push_str("+\n");
        };

        // The numbers of positive ends along the top.
        ret.push('+');
        for x in 0..w {
            ret.push(' ');
            ret.push(n2c(common.colcount[(x * 3 + POSITIVE) as usize]));
        }
        ret.push('\n');
        hborder(&mut ret);

        for y in 0..h {
            ret.push(n2c(common.rowcount[(y * 3 + POSITIVE) as usize]));
            ret.push('|');
            for x in 0..w {
                let i = y * w + x;
                let iu = i as usize;
                ret.push(if common.dominoes[iu] == i {
                    '#'
                } else if state.grid[iu] == POSITIVE {
                    '+'
                } else if state.grid[iu] == NEGATIVE {
                    '-'
                } else if state.flags[iu] & GS_SET != 0 {
                    '*'
                } else {
                    ' '
                });
                if x < w - 1 {
                    ret.push(if common.dominoes[iu] == i + 1 { ' ' } else { '|' });
                }
            }
            ret.push('|');
            ret.push(n2c(common.rowcount[(y * 3 + NEGATIVE) as usize]));
            ret.push('\n');

            if y < h - 1 {
                ret.push_str(" |");
                for x in 0..w {
                    let i = y * w + x;
                    ret.push(if common.dominoes[i as usize] == i + w { ' ' } else { '-' });
                    if x < w - 1 {
                        ret.push('+');
                    }
                }
                ret.push_str("|\n");
            }
        }
        hborder(&mut ret);

        // And of negative ends along the bottom.
        ret.push(' ');
        for x in 0..w {
            ret.push(' ');
            ret.push(n2c(common.colcount[(x * 3 + NEGATIVE) as usize]));
        }
        ret.push_str(" -\n");
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: this reads an environment variable.
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 };
        Ui { cur_x: 0, cur_y: 0, cur_visible: visible }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        let finished = old.is_some_and(|old| !old.completed) && new.completed;
        if finished {
            ui.cur_visible = false;
        }
        finished && !new.solved
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button != ffi::CURSOR_SELECT && button != ffi::CURSOR_SELECT2 {
            return c"";
        }
        if !ui.cur_visible {
            return c"";
        }
        let idx = (ui.cur_y * state.w + ui.cur_x) as usize;
        let set = state.flags[idx] & GS_SET != 0;
        if button == ffi::CURSOR_SELECT {
            if state.grid[idx] == NEUTRAL && set {
                return c"";
            }
            match state.grid[idx] {
                EMPTY => c"+",
                POSITIVE => c"-",
                NEGATIVE => c"Clear",
                _ => c"",
            }
        } else if state.grid[idx] != NEUTRAL {
            c""
        } else if set {
            c"?"
        } else if state.flags[idx] & GS_NOTNEUTRAL != 0 {
            c"Clear"
        } else {
            c"X"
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
        let mut nullret = Move::Unused;
        let mouse = button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON;
        let (mut gx, mut gy) = ds.map_or((-2, -2), |ds| (ds.fromcoord(x), ds.fromcoord(y)));
        let magnet;

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            return move_cursor(
                button,
                &mut ui.cur_x,
                &mut ui.cur_y,
                state.w,
                state.h,
                false,
                Some(&mut ui.cur_visible),
            );
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            magnet = button == ffi::CURSOR_SELECT;
            gx = ui.cur_x;
            gy = ui.cur_y;
        } else if state.ingrid(gx, gy) && mouse {
            if ui.cur_visible {
                ui.cur_visible = false;
                nullret = Move::UiUpdate;
            }
            magnet = button == ffi::LEFT_BUTTON;
        } else if mouse && state.is_clue(gx, gy) {
            return Move::Make(format!("D{gx},{gy}"));
        } else {
            return Move::Unused;
        }

        let idx = (gy * state.w + gx) as usize;
        if state.common.dominoes[idx] == idx as i32 {
            return nullret;
        }
        let curr = state.grid[idx];
        let set = state.flags[idx] & GS_SET != 0;

        let movech = if magnet {
            // Empty, positive, negative, and empty again.
            if curr == NEUTRAL && set {
                return nullret; // Not from neutral.
            }
            match curr {
                EMPTY => '+',
                POSITIVE => '-',
                _ => ' ',
            }
        } else {
            // Empty, neutral, not neutral, and empty again.
            if curr != NEUTRAL {
                return nullret; // Not from a magnet.
            }
            if set {
                '?'
            } else if state.flags[idx] & GS_NOTNEUTRAL != 0 {
                ' '
            } else {
                '.'
            }
        };

        Move::Make(format!("{movech}{gx},{gy}"))
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let mut mv = mv;

        if mv.is_empty() {
            return None;
        }
        while let Some((&c, rest)) = mv.split_first() {
            mv = rest;
            if c == b'S' {
                ret.solved = true;
            } else if matches!(c, b'+' | b'-' | b'.' | b' ' | b'?') {
                let (x, rest) = scan_int(mv)?;
                let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                mv = rest;
                if !state.ingrid(x, y) {
                    return None;
                }

                let idx = (y * state.w + x) as usize;
                let idx2 = state.common.dominoes[idx] as usize;
                if idx == idx2 {
                    return None;
                }

                ret.flags[idx] &= !GS_NOTMASK;
                ret.flags[idx2] &= !GS_NOTMASK;

                if c == b' ' || c == b'?' {
                    ret.grid[idx] = EMPTY;
                    ret.grid[idx2] = EMPTY;
                    ret.flags[idx] &= !GS_SET;
                    ret.flags[idx2] &= !GS_SET;
                    if c == b'?' {
                        ret.flags[idx] |= GS_NOTNEUTRAL;
                        ret.flags[idx2] |= GS_NOTNEUTRAL;
                    }
                } else {
                    ret.grid[idx] = char2grid(c);
                    ret.grid[idx2] = opposite(char2grid(c));
                    ret.flags[idx] |= GS_SET;
                    ret.flags[idx2] |= GS_SET;
                }
            } else if c == b'D' {
                let (x, rest) = scan_int(mv)?;
                let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                mv = rest;
                if !ret.is_clue(x, y) {
                    return None;
                }
                let idx = ret.clue_index(x, y) as usize;
                ret.counts_done[idx] ^= true;
            } else {
                return None;
            }

            if mv.first() == Some(&b';') {
                mv = &mv[1..];
            } else if !mv.is_empty() {
                return None;
            }
        }
        if ret.check_completion() == 1 {
            ret.completed = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (tilesize * (params.w + 2) + 2 * border(tilesize), tilesize * (params.h + 2) + 2 * border(tilesize))
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let at = |c: i32, i: usize| c as usize * 3 + i;

        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);

        for i in 0..3 {
            ret[at(COL_TEXT, i)] = 0.0;
            ret[at(COL_NEGATIVE, i)] = 0.0;
            ret[at(COL_CURSOR, i)] = 0.9;
            ret[at(COL_DONE, i)] = ret[at(COL_BACKGROUND, i)] / 1.5;
        }
        for (colour, rgb) in [
            (COL_POSITIVE, [0.8, 0.0, 0.0]),
            (COL_NEUTRAL, [0.10, 0.60, 0.10]),
            (COL_ERROR, [1.0, 0.0, 0.0]),
            (COL_NOT, [0.2, 0.2, 1.0]),
        ] {
            for i in 0..3 {
                ret[at(colour, i)] = rgb[i];
            }
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            tilesize: 0,
            started: false,
            w: state.w,
            h: state.h,
            what: vec![0; state.wh as usize],
            colwhat: vec![0; (state.w * 3) as usize],
            rowwhat: vec![0; (state.h * 3) as usize],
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
        let (w, h) = (state.w, state.h);
        let flash = (flash_time * 5.0 / FLASH_TIME) as i32 % 2 != 0;

        if !ds.started {
            // A plus and a minus in two corners, for which numbers are
            // which.
            ds.draw_sym(dr, -1, -1, POSITIVE, COL_TEXT);
            ds.draw_sym(dr, state.w, state.h, NEGATIVE, COL_TEXT);
            let ts = ds.tilesize;
            dr.update(0, 0, ts * (ds.w + 2) + 2 * border(ts), ts * (ds.h + 2) + 2 * border(ts));
        }

        for y in 0..h {
            for x in 0..w {
                let idx = (y * w + x) as usize;
                let flags = state.flags[idx];
                let mut c = state.grid[idx] as u32;

                for (flag, bit) in [
                    (GS_ERROR, DS_ERROR),
                    (GS_SET, DS_SET),
                    (GS_NOTPOSITIVE, DS_NOTPOS),
                    (GS_NOTNEGATIVE, DS_NOTNEG),
                    (GS_NOTNEUTRAL, DS_NOTNEU),
                ] {
                    if flags & flag != 0 {
                        c |= bit;
                    }
                }
                if x == ui.cur_x && y == ui.cur_y && ui.cur_visible {
                    c |= DS_CURSOR;
                }
                if flash {
                    c |= DS_FLASH;
                }

                if ds.what[idx] != c || !ds.started {
                    ds.draw_tile(dr, &state.common.dominoes, x, y, c);
                    ds.what[idx] = c;
                }
            }
        }

        // The numbers round the edge.
        for which in [POSITIVE, NEGATIVE] {
            for i in 0..w {
                let index = (i * 3 + which) as usize;
                let target = state.common.colcount[index];
                let colour = state.count_colour(true, which, i, target);
                if colour != ds.colwhat[index] || !ds.started {
                    ds.draw_num(dr, true, which, i, COL_BACKGROUND, colour, target);
                    ds.colwhat[index] = colour;
                }
            }
            for i in 0..h {
                let index = (i * 3 + which) as usize;
                let target = state.common.rowcount[index];
                let colour = state.count_colour(false, which, i, target);
                if colour != ds.rowwhat[index] || !ds.started {
                    ds.draw_num(dr, false, which, i, COL_BACKGROUND, colour, target);
                    ds.rowwhat[index] = colour;
                }
            }
        }

        ds.started = true;
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !old.solved && !new.solved {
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

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, phrase};
    let (w, h) = (state.w, state.h);
    let ts = ds.tilesize;
    board.grid(h, w);
    for i in 0..state.wh {
        let (x, y) = (i % w, i / w);
        let (v, f) = (state.grid[i as usize], state.flags[i as usize]);
        let other = state.common.dominoes[i as usize];
        let contents = match v {
            POSITIVE => "plus",
            NEGATIVE => "minus",
            _ if other == i => "neutral, fixed",
            _ if f & GS_SET != 0 => "neutral",
            _ => "empty",
        };
        // Where the other half of its domino is.
        let half = match other - i {
            1 => "pairs with right",
            -1 => "pairs with left",
            0 => "",
            d if d > 0 => "pairs with below",
            _ => "pairs with above",
        };
        let text = phrase(&[
            contents,
            if f & GS_NOTNEUTRAL != 0 { "not neutral" } else { "" },
            if f & GS_NOTPOSITIVE != 0 { "not plus" } else { "" },
            if f & GS_NOTNEGATIVE != 0 { "not minus" } else { "" },
            half,
            if f & GS_ERROR != 0 { "conflict" } else { "" },
        ]);
        // A touch goes from empty to plus to minus and back; a long
        // press goes from empty to neutral to not neutral and back.
        board.square(y, x, (ds.coord(x), ds.coord(y)), ts, text);
    }
    // The numbers round the edge: pluses above and to the left, minuses
    // below and to the right.
    let mut clue = |x: i32, y: i32, n: i32, what: &str| {
        if n < 0 {
            return;
        }
        let idx = state.clue_index(x, y);
        let done = state.counts_done[idx as usize];
        let text = phrase(&[&format!("{what}, {n}"), if done { "ticked off" } else { "" }]);
        let item = board.heading(w * h + idx, (ds.coord(x), ds.coord(y), ts, ts), text);
        let middle = item.middle();
        item.action(if done { "Untick" } else { "Tick off" }, click(middle, ffi::LEFT_BUTTON).to_vec());
    };
    for x in 0..w {
        clue(x, -1, state.common.colcount[(x * 3 + POSITIVE) as usize], &format!("column {}, pluses", x + 1));
        clue(x, h, state.common.colcount[(x * 3 + NEGATIVE) as usize], &format!("column {}, minuses", x + 1));
    }
    for y in 0..h {
        clue(-1, y, state.common.rowcount[(y * 3 + POSITIVE) as usize], &format!("row {}, pluses", y + 1));
        clue(w, y, state.common.rowcount[(y * 3 + NEGATIVE) as usize], &format!("row {}, minuses", y + 1));
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Magnets", State, DrawState, Ui, describe);

crate::export_game!(magnets, Magnets);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_magnets: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_magnets) }
    }

    fn params(text: &str) -> Params {
        let mut p = Magnets::default_params();
        Magnets::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Magnets::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Magnets::new_desc(&p, &mut rs, false);
        assert_eq!(Magnets::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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

    /// The board as text after the C has made some moves on a new game,
    /// each followed by whether it is finished; or which move it
    /// refused.
    fn c_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<(String, i32)>, usize> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mut state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut out = Vec::new();
            let mut refused = None;
            let text = |state| {
                let t = g.text_format.unwrap()(state);
                let text = CStr::from_ptr(t).to_str().unwrap().into();
                free(t as *mut c_void);
                (text, g.status.unwrap()(state))
            };
            out.push(text(state));
            for (k, mv) in moves.iter().enumerate() {
                let mv = alloc::ffi::CString::new(*mv).unwrap();
                let next = g.execute_move.unwrap()(state, mv.as_ptr());
                if next.is_null() {
                    refused = Some(k);
                    break;
                }
                g.free_game.unwrap()(state);
                state = next;
                out.push(text(state));
            }
            g.free_game.unwrap()(state);
            refused.map_or(Ok(out), Err)
        })
    }

    /// The same from the Rust.
    fn rust_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<(String, i32)>, usize> {
        let mut state = game(p, desc);
        let text = |state: &State| (Magnets::text_format(state), Magnets::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Magnets::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(text(&state));
        }
        Ok(out)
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
        (make(c()), make(&magnets))
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Magnets::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Magnets::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Magnets::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// A 3x2 board by hand: three upright dominoes, the first a magnet
    /// with its positive end up, the second the other way up, the third
    /// neutral.
    const SMALL: (&str, &str) = ("3x2", "110,11,110,11,TTTBBB");
    const SMALL_AUX: &str = "+-.-+.";

    #[test]
    fn matches_c_on_presets() {
        for i in 0..PRESETS.len() {
            let p = Magnets::encode_params(&preset(i), true);
            for seed in 0..3 {
                compare(c(), &magnets, Some(&p), &format!("preset{i}-{seed}"), seed, 300, "");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in
            ["3x2de", "2x3de", "3x3de", "5x2dt", "2x5dtS", "5x5dtS", "7x4deS", "9x9dt", "12x10deS", "4x11dt"]
        {
            for seed in 0..3 {
                compare(c(), &magnets, Some(p), &format!("other{seed}"), seed, 250, "");
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("3x2de", 4),
            ("2x3deS", 4),
            ("3x3de", 6),
            ("3x3deS", 6),
            ("5x1", 1),
            ("5x2dt", 4),
            ("2x5dtS", 4),
            ("5x5de", 4),
            ("5x5dt", 4),
            ("5x5dtS", 4),
            ("6x5deS", 4),
            ("7x7dtS", 3),
            ("8x7dt", 3),
            ("10x9dtS", 3),
            ("9x11de", 2),
            ("13x13deS", 2),
            ("15x12dtS", 2),
            ("4x30de", 2),
        ] {
            if Magnets::validate_params(&params(p), true).is_some() {
                assert!(c_validate_params(p, true).is_some(), "{p}");
                continue;
            }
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
            "6x5dt",
            "6x5",
            "6",
            "2x2",
            "2x3",
            "3x2de",
            "1x9",
            "9x1",
            "0x0",
            "-3x4",
            "4x4dt",
            "4x5dt",
            "5x4dtS",
            "4x4de",
            "3x3dx",
            "3x3d",
            "7x7dtS",
            "7x7S",
            "7x7dS",
            "122x122",
            "123x4",
            "4x123",
            "122x5dt",
            "46341x46341",
            "2147483647x2",
            "2x2147483647",
            "100000x100000",
        ] {
            for full in [false, true] {
                let ours =
                    Magnets::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
            // And the text of the parameters themselves.
            for full in [false, true] {
                let theirs: String = with_c_params(p, |cp| unsafe {
                    let t = c().0.encode_params.unwrap()(cp, full);
                    let out = CStr::from_ptr(t).to_str().unwrap().into();
                    free(t as *mut c_void);
                    out
                });
                assert_eq!(Magnets::encode_params(&params(p), full), theirs, "{p}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        for (p, desc) in [
            SMALL,
            ("3x2", "110,11,110,11,TTT,BBB"),
            ("3x2", "110,11,110,11,,,TTTBBB,"),
            ("3x2", "110,11,110,11,TTTBBBjunk"),
            ("3x2", "110,11,110,11,TTTBB"),
            ("3x2", "110,11,110,11,TTTBB,"),
            ("3x2", "110,11,110,11,"),
            ("3x2", "110,11,110,11"),
            ("3x2", "110,11,110,1"),
            ("3x2", "110,11,110"),
            ("3x2", "11,11,110,11,TTTBBB"),
            ("3x2", "1100,11,110,11,TTTBBB"),
            ("3x2", ""),
            ("3x2", "...,..,...,..,TTTBBB"),
            ("3x2", "1.0,.1,.10,1.,TTTBBB"),
            ("3x2", "110,11,110,11,LR*LR*"),
            ("3x2", "110,11,110,11,******"),
            ("3x2", "110,11,110,11,LLLRRR"),
            ("3x2", "110,11,110,11,RLTTBB"),
            ("3x2", "110,11,110,11,BBBTTT"),
            ("3x2", "110,11,110,11,TTTBBL"),
            ("3x2", "110,11,110,11,TTLBBR"),
            ("3x2", "110,11,110,11,LRTLRB"),
            ("3x2", "110,11,110,11,TTxBBB"),
            ("3x2", "1 0,11,110,11,TTTBBB"),
            ("3x2", "1-0,11,110,11,TTTBBB"),
            ("3x2", "220,11,220,11,TTTBBB"),
            ("3x2", "110,22,110,22,TTTBBB"),
            ("3x2", "110,z1,110,11,TTTBBB"),
            ("3x2", "110,Z1,110,1Z,TTTBBB"),
            ("3x2", "110,11,110,11;TTTBBB"),
            ("3x3", "111,111,111,111,TLRBTT*BB"),
            ("3x3", "111,111,111,111,TLRBTTLRB"),
        ] {
            let ours =
                Magnets::validate_desc(&params(p), desc.as_bytes()).map(|e| e.to_str().unwrap().into());
            assert_eq!(ours, c_validate_desc(p, desc.as_bytes()), "{p}:{desc}");
        }
    }

    #[test]
    fn every_move_is_taken_or_refused_as_by_the_c() {
        let mut boards: Vec<(String, String)> = vec![
            (SMALL.0.into(), SMALL.1.into()),
            ("3x3".into(), "111,111,111,111,TLRBTT*BB".into()),
            ("3x2".into(), "1.0,.1,.10,1.,TTTBBB".into()),
        ];
        for p in ["3x3de", "5x5dtS", "4x6de", "6x5dt"] {
            for seed in 0..2 {
                boards.push((p.into(), rust_desc(p, &format!("moves{seed}")).0));
            }
        }
        for (p, desc) in &boards {
            let start = game(p, desc);
            let (w, h) = (start.w, start.h);
            let mut all: Vec<String> = vec!["".into(), "S".into(), "S;".into(), "Sjunk".into(), ";".into()];
            for y in -1..=h {
                for x in -1..=w {
                    for c in ['+', '-', '.', ' ', '?', 'D', 'x'] {
                        all.push(format!("{c}{x},{y}"));
                    }
                }
            }
            all.extend(
                [
                    "+0,0;-1,0",
                    "+0,0;",
                    "+0,0;;",
                    "+ 0, 0",
                    "+0,0junk",
                    "+0",
                    "+0,",
                    "+,0",
                    "D-1,0;D0,-1;S",
                    "S;+0,0;D0,-1",
                    "D-1,-1",
                    "D0,0",
                    "+99,0",
                    "+0,99",
                    "++0,0",
                    "+-0,0",
                    "+0,-0",
                    "+00,+0",
                ]
                .map(String::from),
            );

            // A game played by taking, at each step, the first moves
            // that are accepted, from a different place in the list.
            let mut line: Vec<String> = Vec::new();
            let mut state = start.clone();
            for step in 0..14usize {
                let refs: Vec<&str> = line.iter().map(String::as_str).collect();
                for mv in &all {
                    let mut with = refs.clone();
                    with.push(mv);
                    assert_eq!(rust_play(p, desc, &with), c_play(p, desc, &with), "{p}:{desc} {with:?}");
                }
                let n = all.len();
                let Some(mv) = (0..n).map(|k| &all[(k + step * 37 + 5) % n]).find(|mv| {
                    !mv.starts_with('S') && Magnets::execute_move(&state, mv.as_bytes()).is_some()
                }) else {
                    break;
                };
                state = played(&state, mv);
                line.push(mv.clone());
            }
        }
    }

    #[test]
    fn solving_gives_the_generated_solution() {
        for p in ["5x5de", "6x5dt", "6x5dtS", "8x7dtS", "3x3de", "10x9dtS"] {
            for seed in 0..3 {
                let (desc, aux) = rust_desc(p, &format!("solve{seed}"));
                let start = game(p, &desc);
                // From the solution kept with the game, and worked out.
                for aux_given in [Some(aux.as_bytes()), None] {
                    let mv = Magnets::solve(&start, &start, aux_given).unwrap();
                    let solved = played(&start, &mv);
                    assert!(solved.completed && solved.solved, "{p}:{desc}");
                    assert_eq!(solved.generate_aux(), aux, "{p}:{desc}");
                    assert_eq!(rust_play(p, &desc, &[&mv]), c_play(p, &desc, &[&mv]));
                }
                // From part of the way there, and from a wrong start.
                let first = aux.bytes().position(|c| c != b'.').unwrap() as i32;
                let (x, y) = (first % start.w, first / start.w);
                let right = played(&start, &format!("{}{x},{y}", aux.as_bytes()[first as usize] as char));
                let wrong = played(&start, &format!(".{x},{y}"));
                for from in [&right, &wrong] {
                    let mv = Magnets::solve(&start, from, None).unwrap();
                    assert_eq!(played(from, &mv).generate_aux(), aux, "{p}:{desc}");
                }
            }
        }
    }

    #[test]
    fn solve_matches_c_in_sessions() {
        for (p, desc) in [
            SMALL,
            ("3x2", "1.0,.1,.10,1.,TTTBBB"),
            ("3x2", "...,..,...,..,TTTBBB"),
            ("3x2", "110,11,110,11,LRTLRB"),
        ] {
            let (mut theirs, mut ours) = sessions_with_desc(p, desc);
            for s in [&mut theirs, &mut ours] {
                s.solve();
                s.key(0, 0, ffi::CURSOR_SELECT);
                s.key(0, 0, ffi::CURSOR_SELECT);
                s.solve();
            }
            assert_same(&format!("{p}:{desc}"), &theirs.transcript(), &ours.transcript());
        }
    }

    #[test]
    fn solve_says_what_it_cannot_do() {
        // Without numbers there is nothing to go on.
        let s = game("3x2", "...,..,...,..,TTTBBB");
        assert_eq!(Magnets::solve(&s, &s, None), Err(c"Unable to solve puzzle."));
        // Three positive ends cannot go in one row.
        let s = game("3x2", "111,30,111,03,TTTBBB");
        assert_eq!(Magnets::solve(&s, &s, None), Err(c"Puzzle is impossible."));
        // A solution of the wrong length is not used.
        let (desc, aux) = rust_desc("5x5de", "short");
        let s = game("5x5de", &desc);
        let mv = Magnets::solve(&s, &s, Some(b"+-")).unwrap();
        assert_eq!(played(&s, &mv).generate_aux(), aux);
    }

    #[test]
    fn the_small_board_reads_and_plays() {
        let s = game(SMALL.0, SMALL.1);
        assert_eq!(s.common.dominoes, [3, 4, 5, 0, 1, 2]);
        assert_eq!(s.common.colcount, [0, 1, 1, 0, 1, 1, 2, 0, 0]);
        assert_eq!(s.common.rowcount, [1, 1, 1, 1, 1, 1]);
        assert_eq!(s.generate_desc(), SMALL.1);
        assert_eq!(
            Magnets::text_format(&s),
            "+ 1 1 0\n +-----+\n1| | | |1\n | + + |\n1| | | |1\n +-----+\n  1 1 0 -\n"
        );

        // A magnet goes in both ends at once.
        let a = played(&s, "+0,0");
        assert_eq!((a.grid[0], a.grid[3]), (POSITIVE, NEGATIVE));
        assert!(!a.completed);
        // The same sign beside it is an error on both.
        let bad = played(&a, "+1,0");
        assert!(bad.flags[0] & GS_ERROR != 0 && bad.flags[1] & GS_ERROR != 0);
        assert!(bad.flags[3] & GS_ERROR != 0 && bad.flags[4] & GS_ERROR != 0);
        // The right way round, and it is finished without the neutral
        // one being marked.
        let b = played(&a, "-1,0");
        assert!(!b.completed);
        let done = played(&b, ".2,1");
        assert!(done.completed && !done.solved);
        assert_eq!(done.generate_aux(), SMALL_AUX);
        assert_eq!(
            Magnets::text_format(&done),
            "+ 1 1 0\n +-----+\n1|+|-|*|1\n | + + |\n1|-|+|*|1\n +-----+\n  1 1 0 -\n"
        );
        // Not neutral, and cleared.
        let q = played(&done, "?2,0");
        assert!(q.flags[2] & GS_NOTNEUTRAL != 0 && q.flags[5] & GS_NOTNEUTRAL != 0);
        assert!(q.flags[2] & GS_SET == 0);
        let clear = played(&q, " 2,1");
        assert_eq!(clear.flags[2] & (GS_SET | GS_NOTMASK), 0);
    }

    #[test]
    fn squares_on_their_own_are_neutral_for_good() {
        let s = game("3x3", "111,111,111,111,TLRBTT*BB");
        assert_eq!(s.common.dominoes[6], 6);
        assert!(s.flags[6] & GS_SET != 0);
        assert_eq!(Magnets::execute_move(&s, b"+0,2").map(|_| ()), None);
        assert!(Magnets::text_format(&s).contains('#'));
    }

    #[test]
    fn numbers_are_greyed_and_counted_clockwise() {
        let s = game(SMALL.0, SMALL.1);
        assert_eq!(
            [(0, -1), (2, -1), (3, 0), (3, 1), (2, 2), (0, 2), (-1, 1), (-1, 0)]
                .map(|(x, y)| s.clue_index(x, y)),
            [0, 2, 3, 4, 5, 7, 8, 9]
        );
        assert!(!s.is_clue(-1, -1) && !s.is_clue(3, 2) && !s.is_clue(0, 0) && s.is_clue(3, 1));
        assert_eq!(s.count_colour(true, POSITIVE, 0, 1), COL_TEXT);
        let done = played(&s, "D0,-1");
        assert!(done.counts_done[0]);
        assert_eq!(done.count_colour(true, POSITIVE, 0, 1), COL_DONE);
        assert_eq!(done.count_colour(true, NEGATIVE, 0, 1), COL_TEXT);
        assert!(!played(&done, "D0,-1").counts_done[0]);
        // Too many is an error, and so is too few with no room left.
        let over = played(&played(&s, "+0,0"), "-0,0");
        assert_eq!(over.count_colour(true, POSITIVE, 0, 1), COL_TEXT);
        let third = played(&s, "+2,0");
        assert_eq!(third.count_colour(true, POSITIVE, 2, 0), COL_ERROR);
        let none = played(&s, ".0,0");
        assert_eq!(none.count_colour(true, POSITIVE, 0, 1), COL_ERROR);
    }

    #[test]
    fn opposite_and_characters() {
        assert_eq!([0, 1, 2].map(opposite), [0, 2, 1]);
        assert_eq!([0, 1, 2, 3].map(grid2char), ['.', '+', '-', '?']);
        assert_eq!([-1, 0, 9, 10, 35, 36, 61].map(n2c), ['.', '0', '9', 'a', 'z', 'A', 'Z']);
        for n in 0..=MAX_COUNT {
            assert_eq!(c2n(n2c(n) as u8), n);
        }
        assert_eq!(c2n(b'.'), -1);
    }

    #[test]
    fn params_round_trip() {
        for i in 0..PRESETS.len() {
            let p = preset(i);
            assert_eq!(params(&Magnets::encode_params(&p, true)), p);
            let (name, fetched) = Magnets::fetch_preset(i as i32).unwrap();
            assert_eq!(fetched, p);
            assert!(name.starts_with(&format!("{}x{}", p.w, p.h)));
            assert_eq!(Magnets::validate_params(&p, true), None);
        }
        assert_eq!(Magnets::fetch_preset(2).unwrap().0, "6x5 Tricky, strip clues");
        assert_eq!(Magnets::fetch_preset(0).unwrap().0, "6x5 Easy");
        assert!(Magnets::fetch_preset(8).is_none() && Magnets::fetch_preset(-1).is_none());
        assert_eq!(Magnets::encode_params(&params("7x4dtS"), false), "7x4");
        assert_eq!(params("9"), Params { w: 9, h: 9, diff: DIFF_EASY, stripclues: false });
    }

    #[test]
    fn stripped_puzzles_have_numbers_missing_and_still_solve() {
        let mut missing = 0;
        for seed in 0..4 {
            let (desc, aux) = rust_desc("8x7dtS", &format!("strip{seed}"));
            missing += desc.split(',').take(4).map(|side| side.matches('.').count()).sum::<usize>();
            let mut s = game("8x7dtS", &desc);
            assert_eq!(s.solve_state(DIFF_TRICKY), 1);
            assert_eq!(s.generate_aux(), aux);
        }
        assert!(missing > 8, "{missing}");
        // And without stripping there are none.
        assert!(!rust_desc("8x7dt", "full").0.contains('.'));
    }

    #[test]
    fn tricky_puzzles_need_the_tricky_rules() {
        for seed in 0..4 {
            let (desc, _) = rust_desc("6x5dt", &format!("tricky{seed}"));
            assert!(game("6x5dt", &desc).solve_state(DIFF_EASY) <= 0, "{desc}");
            assert_eq!(game("6x5dt", &desc).solve_state(DIFF_TRICKY), 1, "{desc}");
        }
    }

    fn ui() -> Ui {
        Ui { cur_x: 0, cur_y: 0, cur_visible: false }
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        DrawState {
            tilesize,
            started: false,
            w: state.w,
            h: state.h,
            what: vec![0; state.wh as usize],
            colwhat: vec![0; (state.w * 3) as usize],
            rowwhat: vec![0; (state.h * 3) as usize],
        }
    }

    #[test]
    fn clicks_cycle_a_square_and_grey_a_number() {
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 32);
        let mut ui = ui();
        // The grid starts a square and a border in.
        let at = |x: i32| ds.coord(x) + 16;
        assert_eq!((ds.fromcoord(at(0)), ds.fromcoord(at(2)), ds.fromcoord(at(-1))), (0, 2, -1));
        let click = |s: &State, ui: &mut Ui, x: i32, y: i32, b: i32| {
            Magnets::interpret_move(s, ui, Some(&ds), at(x), at(y), b)
        };

        assert_eq!(click(&s, &mut ui, 1, 0, ffi::LEFT_BUTTON), Move::Make("+1,0".into()));
        let plus = played(&s, "+1,0");
        assert_eq!(click(&plus, &mut ui, 1, 0, ffi::LEFT_BUTTON), Move::Make("-1,0".into()));
        // The other end of the same domino is negative already.
        assert_eq!(click(&plus, &mut ui, 1, 1, ffi::LEFT_BUTTON), Move::Make(" 1,1".into()));
        assert_eq!(click(&plus, &mut ui, 1, 0, ffi::RIGHT_BUTTON), Move::Unused);

        assert_eq!(click(&s, &mut ui, 1, 0, ffi::RIGHT_BUTTON), Move::Make(".1,0".into()));
        let neutral = played(&s, ".1,0");
        assert_eq!(click(&neutral, &mut ui, 1, 0, ffi::RIGHT_BUTTON), Move::Make("?1,0".into()));
        assert_eq!(click(&neutral, &mut ui, 1, 0, ffi::LEFT_BUTTON), Move::Unused);
        let not = played(&neutral, "?1,0");
        assert_eq!(click(&not, &mut ui, 1, 0, ffi::RIGHT_BUTTON), Move::Make(" 1,0".into()));
        assert_eq!(click(&not, &mut ui, 1, 0, ffi::LEFT_BUTTON), Move::Make("+1,0".into()));

        // Numbers, but not the corners.
        assert_eq!(click(&s, &mut ui, 1, -1, ffi::LEFT_BUTTON), Move::Make("D1,-1".into()));
        assert_eq!(click(&s, &mut ui, 3, 1, ffi::RIGHT_BUTTON), Move::Make("D3,1".into()));
        assert_eq!(click(&s, &mut ui, -1, -1, ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!(click(&s, &mut ui, 3, 2, ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!(click(&s, &mut ui, 1, 0, ffi::MIDDLE_BUTTON), Move::Unused);

        // A click hides the cursor, which is an update even where the
        // click does nothing.
        ui.cur_visible = true;
        assert_eq!(click(&plus, &mut ui, 1, 0, ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert!(!ui.cur_visible);
    }

    #[test]
    fn the_cursor_does_what_clicks_do() {
        let s = game(SMALL.0, SMALL.1);
        let mut ui = ui();
        let key = |s: &State, ui: &mut Ui, b: i32| Magnets::interpret_move(s, ui, None, 0, 0, b);

        assert_eq!(Magnets::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"");
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible);
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 1));

        assert_eq!(Magnets::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"+");
        assert_eq!(Magnets::current_key_label(&ui, &s, ffi::CURSOR_SELECT2), c"X");
        assert_eq!(Magnets::current_key_label(&ui, &s, b'x' as i32), c"");
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_SELECT), Move::Make("+1,1".into()));
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_SELECT2), Move::Make(".1,1".into()));

        let plus = played(&s, "+1,1");
        assert_eq!(Magnets::current_key_label(&ui, &plus, ffi::CURSOR_SELECT), c"-");
        assert_eq!(Magnets::current_key_label(&ui, &plus, ffi::CURSOR_SELECT2), c"");
        let minus = played(&plus, "-1,1");
        assert_eq!(Magnets::current_key_label(&ui, &minus, ffi::CURSOR_SELECT), c"Clear");
        assert_eq!(key(&minus, &mut ui, ffi::CURSOR_SELECT), Move::Make(" 1,1".into()));
        let neutral = played(&s, ".1,1");
        assert_eq!(Magnets::current_key_label(&ui, &neutral, ffi::CURSOR_SELECT), c"");
        assert_eq!(Magnets::current_key_label(&ui, &neutral, ffi::CURSOR_SELECT2), c"?");
        let not = played(&neutral, "?1,1");
        assert_eq!(Magnets::current_key_label(&ui, &not, ffi::CURSOR_SELECT2), c"Clear");
        assert_eq!(key(&s, &mut ui, b'x' as i32), Move::Unused);

        let ds = drawstate(&s, 32);
        assert_eq!(Magnets::cursor_location(&ui, &ds, &s, &params(SMALL.0)), Some((68, 68, 32, 32)));
        Magnets::set_cursor_visibility(&mut ui, false);
        assert_eq!(Magnets::cursor_location(&ui, &ds, &s, &params(SMALL.0)), None);
    }

    #[test]
    fn finishing_flashes_and_hides_the_cursor_unless_solved_for_you() {
        let s = game(SMALL.0, SMALL.1);
        let nearly = played(&s, "+0,0;-1,0");
        let done = played(&nearly, ".2,0");
        let mut ui = ui();
        ui.cur_visible = true;
        assert_eq!(Magnets::flash_length(&nearly, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Magnets::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert!(!Magnets::changed_state(&mut ui, Some(&s), &nearly));
        assert!(ui.cur_visible);
        assert!(Magnets::changed_state(&mut ui, Some(&nearly), &done));
        assert!(!ui.cur_visible);

        let mv = Magnets::solve(&s, &nearly, Some(SMALL_AUX.as_bytes())).unwrap();
        assert_eq!(mv, "S;.2,0;.2,1;");
        let solved = played(&nearly, &mv);
        assert!(solved.completed && solved.solved);
        assert_eq!(Magnets::flash_length(&nearly, &solved, 1, &mut ui), 0.0);
        assert!(!Magnets::changed_state(&mut ui, Some(&nearly), &solved));
        assert_eq!(Magnets::status(&solved), 1);
        assert_eq!(Magnets::status(&nearly), 0);
        assert_eq!(Magnets::compute_size(&params("6x5"), 32, None), (32 * 8 + 8, 32 * 7 + 8));
    }

    /// A grid filled in outwards is a legal one: every domino a magnet
    /// or neutral, no two like ends side by side, and some but not many
    /// neutral.
    #[test]
    fn grids_filled_outwards_are_legal() {
        for (w, h) in [(2, 2), (3, 2), (3, 3), (5, 5), (8, 7), (20, 20), (41, 33), (100, 100)] {
            for seed in 0..4 {
                let mut rs = RandomState::new(format!("out{w}x{h}{seed}").as_bytes());
                let mut s = State::new(w, h);
                s.gen_game(&mut rs, true);
                let mut neutral = 0;
                for i in 0..(w * h) as usize {
                    let other = s.common.dominoes[i] as usize;
                    assert!(s.flags[i] & GS_SET != 0);
                    assert_eq!(s.grid[other], if other == i { NEUTRAL } else { opposite(s.grid[i]) });
                    neutral += (other != i && s.grid[i] == NEUTRAL) as i32;
                    let (x, y) = (i as i32 % w, i as i32 / w);
                    if s.grid[i] != NEUTRAL {
                        assert!(x + 1 == w || s.grid[i + 1] != s.grid[i], "{w}x{h} {seed}");
                        assert!(y + 1 == h || s.grid[i + w as usize] != s.grid[i], "{w}x{h} {seed}");
                    }
                }
                assert!(neutral > 0 || w * h < 20, "{w}x{h} {seed}");
                assert!(neutral * 4 <= w * h + 12, "{w}x{h} {seed}: {neutral}");
                // The numbers are those of the grid.
                for x in 0..w {
                    for which in 0..3 {
                        assert_eq!(
                            s.common.colcount[(x * 3 + which) as usize],
                            s.count_rowcol(x, true, which)
                        );
                    }
                }
            }
        }
    }

    /// A puzzle made the other way is of the difficulty asked for, has
    /// the solution that goes with it, and is one the C takes.
    #[test]
    fn puzzles_made_the_other_way_are_good() {
        for (p, seeds) in [
            ("3x3de", 3),
            ("6x5de", 3),
            ("6x5dt", 3),
            ("8x7dtS", 3),
            ("9x9deS", 2),
            ("16x16dt", 2),
            ("20x20de", 2),
            ("25x20dtS", 1),
            ("40x40de", 1),
        ] {
            for seed in 0..seeds {
                let pr = params(p);
                let mut rs = RandomState::new(format!("other{seed}").as_bytes());
                let (desc, aux) = generate(&pr, &mut rs, Some(0));
                assert_eq!(c_validate_desc(p, desc.as_bytes()), None, "{p} {desc}");
                let start = game(p, &desc);
                let mut s = start.clone();
                assert_eq!(s.solve_state(pr.diff), 1, "{p} {desc}");
                assert_eq!(s.generate_aux(), aux, "{p} {desc}");
                if pr.diff > DIFF_EASY {
                    assert!(start.clone().solve_state(pr.diff - 1) <= 0, "{p} {desc}");
                }
                assert_eq!(
                    desc.split(',').take(4).any(|side| side.contains('.')),
                    pr.stripclues,
                    "{p} {desc}"
                );
                // Some of it is neutral.
                assert!(aux.contains('.'), "{p} {desc}");

                // And the C takes the solution for one.
                let mv = Magnets::solve(&start, &start, None).unwrap();
                let theirs = c_play(p, &desc, &[&mv]);
                assert_eq!(rust_play(p, &desc, &[&mv]), theirs, "{p} {desc}");
                assert_eq!(theirs.unwrap()[1].1, 1, "{p} {desc}");
            }
        }
    }

    #[test]
    fn large_puzzles_are_made_without_the_tries_the_c_needs() {
        for p in ["24x24dt", "60x45deS"] {
            let (desc, aux) = with_original_generators(false, || rust_desc(p, "large"));
            let mut s = game(p, &desc);
            assert_eq!(s.solve_state(params(p).diff), 1);
            assert_eq!(s.generate_aux(), aux);
        }
    }

    #[test]
    fn the_original_generator_can_be_asked_for() {
        // Where the C's way does not take long the puzzle is the C's
        // either way.
        for (p, seed) in [("6x5dtS", "a"), ("10x9dt", "b"), ("12x12de", "c")] {
            let original = with_original_generators(true, || rust_desc(p, seed));
            assert_eq!(original, c_desc(p, seed));
            assert_eq!(with_original_generators(false, || rust_desc(p, seed)), original);
        }
        with_original_generators(true, || compare(c(), &magnets, Some("8x7dt"), "original", 3, 100, ""));
        // It is no part of a game's parameters.
        assert_eq!(Magnets::configure(&params("40x40")).len(), 4);
        assert_eq!(Magnets::encode_params(&params("40x40dtS"), true), "40x40dtS");
    }
}
