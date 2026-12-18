//! Unruly: fill the grid with black and white so that every row and
//! column is half of each and no three in a line are the same.
//!
//! Ported from `unruly.c` in Simon Tatham's Portable Puzzle Collection.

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
const COL_EMPTY: i32 = 2;
const COL_0: i32 = 3;
const COL_0_HIGHLIGHT: i32 = 4;
const COL_0_LOWLIGHT: i32 = 5;
const COL_1: i32 = 6;
const COL_1_HIGHLIGHT: i32 = 7;
const COL_1_LOWLIGHT: i32 = 8;
const COL_CURSOR: i32 = 9;
const COL_ERROR: i32 = 10;
const NCOLOURS: usize = 11;

const DIFF_TRIVIAL: i32 = 0;
const DIFF_EASY: i32 = 1;
const DIFF_NORMAL: i32 = 2;
const DIFFCOUNT: i32 = 3;
const DIFF_NAMES: [&str; 3] = ["Trivial", "Easy", "Normal"];
const DIFF_CHARS: &[u8; 3] = b"ten";

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    /// The width and the height, both even.
    w2: i32,
    h2: i32,
    /// Whether no two rows and no two columns may be the same.
    unique: bool,
    diff: i32,
}

const PRESETS: [Params; 7] = [
    Params { w2: 8, h2: 8, unique: false, diff: DIFF_TRIVIAL },
    Params { w2: 8, h2: 8, unique: false, diff: DIFF_EASY },
    Params { w2: 8, h2: 8, unique: false, diff: DIFF_NORMAL },
    Params { w2: 10, h2: 10, unique: false, diff: DIFF_EASY },
    Params { w2: 10, h2: 10, unique: false, diff: DIFF_NORMAL },
    Params { w2: 14, h2: 14, unique: false, diff: DIFF_EASY },
    Params { w2: 14, h2: 14, unique: false, diff: DIFF_NORMAL },
];

// What a square holds. `BOGUS` is put in for a moment by one of the
// solver's rules to keep squares from being filled.
const EMPTY: u8 = 0;
const N_ONE: u8 = 1;
const N_ZERO: u8 = 2;
const BOGUS: u8 = 3;

// What is wrong with a square, and what else is to be drawn on it.
const FE_HOR_ROW_LEFT: i32 = 0x0001;
const FE_HOR_ROW_MID: i32 = 0x0003;
const FE_HOR_ROW_RIGHT: i32 = 0x0002;
const FE_VER_ROW_TOP: i32 = 0x0004;
const FE_VER_ROW_MID: i32 = 0x000C;
const FE_VER_ROW_BOTTOM: i32 = 0x0008;
const FE_COUNT: i32 = 0x0010;
const FE_ROW_MATCH: i32 = 0x0020;
const FE_COL_MATCH: i32 = 0x0040;
const FF_ONE: i32 = 0x0080;
const FF_ZERO: i32 = 0x0100;
const FF_CURSOR: i32 = 0x0200;
const FF_FLASH1: i32 = 0x0400;
const FF_FLASH2: i32 = 0x0800;
const FF_IMMUTABLE: i32 = 0x1000;

#[derive(Clone)]
pub struct State {
    w2: i32,
    h2: i32,
    unique: bool,
    grid: Vec<u8>,
    /// The squares the puzzle came with, which stay as they are.
    immutable: Rc<Vec<bool>>,
    completed: bool,
    cheated: bool,
}

/// How many squares of one colour each row and each column has.
#[derive(Clone)]
struct Counts {
    rows: Vec<i32>,
    cols: Vec<i32>,
}

impl Counts {
    /// The counts along the lines that run the given way.
    fn along(&self, horizontal: bool) -> &[i32] {
        if horizontal {
            &self.rows
        } else {
            &self.cols
        }
    }
}

#[derive(Clone)]
struct Scratch {
    ones: Counts,
    zeros: Counts,
}

impl Scratch {
    fn new(w2: i32, h2: i32, grid: &[u8]) -> Scratch {
        let (w, h) = (w2 as usize, h2 as usize);
        let blank = Counts { rows: vec![0; h], cols: vec![0; w] };
        let mut ret = Scratch { ones: blank.clone(), zeros: blank };
        for y in 0..h {
            for x in 0..w {
                match grid[y * w + x] {
                    N_ONE => {
                        ret.ones.rows[y] += 1;
                        ret.ones.cols[x] += 1;
                    }
                    N_ZERO => {
                        ret.zeros.rows[y] += 1;
                        ret.zeros.cols[x] += 1;
                    }
                    _ => {}
                }
            }
        }
        ret
    }

    /// The counts of the given colour.
    fn of(&mut self, colour: u8) -> &mut Counts {
        if colour == N_ONE {
            &mut self.ones
        } else {
            &mut self.zeros
        }
    }
}

/// A set of squares, to go through in order.
#[derive(Clone)]
struct Marks(Vec<u64>);

impl Marks {
    fn new(len: usize, full: bool) -> Marks {
        let mut ret = Marks(vec![if full { !0 } else { 0 }; len.div_ceil(64)]);
        if full && !len.is_multiple_of(64) {
            *ret.0.last_mut().unwrap() = (1 << (len % 64)) - 1;
        }
        ret
    }

    fn set(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }

    fn has(&self, i: usize) -> bool {
        self.0[i / 64] & (1 << (i % 64)) != 0
    }

    fn clear(&mut self, i: usize) {
        self.0[i / 64] &= !(1 << (i % 64));
    }

    /// The first square in the set at or after `from`.
    fn next(&self, from: usize) -> Option<usize> {
        let mut word = from / 64;
        let mut bits = *self.0.get(word)? & (!0 << (from % 64));
        loop {
            if bits != 0 {
                return Some(word * 64 + bits.trailing_zeros() as usize);
            }
            word += 1;
            bits = *self.0.get(word)?;
        }
    }
}

/// The puzzle as the solver sees it.
///
/// The C looks for two of a colour with a gap beside or between them by
/// going over the whole grid four times, and does so again from the top
/// every time any rule finds anything. Whether there is anything to find
/// at a square depends only on it and the two either side, so this keeps
/// note of the squares where one of those three has changed since it
/// last looked (`near`, one set for each of the four goes) and looks
/// only there, in the same order. The other rules ask about whole rows
/// and columns, and what they find depends only on what is in the line,
/// so likewise each keeps note of the lines that have changed since it
/// last looked (`lines`). What is found, and the order it is found in,
/// are the same. That matters: the generator runs the solver on grids
/// that may have gone wrong, where a different order would give a
/// different grid.
struct Board {
    w2: i32,
    h2: i32,
    unique: bool,
    grid: Vec<u8>,
    scratch: Scratch,
    near: [Marks; 4],
    /// For each rule about lines, each colour it fills with and each
    /// way the lines run, the lines to look at: see `line_set`.
    lines: [Marks; 16],
}

const RULE_SINGLE_GAP: usize = 0;
const RULE_COMPLETE: usize = 1;
const RULE_NEAR_COMPLETE: usize = 2;
const RULE_UNIQUE: usize = 3;

/// Which of `Board::lines` a rule uses.
fn line_set(rule: usize, horizontal: bool, fill: u8) -> usize {
    rule * 4 + (fill == N_ONE) as usize * 2 + !horizontal as usize
}

impl Board {
    fn new(w2: i32, h2: i32, unique: bool, grid: &[u8]) -> Board {
        let marks = Marks::new(grid.len(), true);
        Board {
            w2,
            h2,
            unique,
            grid: grid.to_vec(),
            scratch: Scratch::new(w2, h2, grid),
            near: core::array::from_fn(|_| marks.clone()),
            lines: Board::all_lines(w2, h2),
        }
    }

    fn all_lines(w2: i32, h2: i32) -> [Marks; 16] {
        core::array::from_fn(|set| Marks::new(if set % 2 == 0 { h2 } else { w2 } as usize, true))
    }

    /// Starts again from another grid of the same size.
    fn reset(&mut self, grid: &[u8]) {
        self.grid.copy_from_slice(grid);
        self.scratch = Scratch::new(self.w2, self.h2, grid);
        let marks = Marks::new(grid.len(), true);
        self.near = core::array::from_fn(|_| marks.clone());
        self.lines = Board::all_lines(self.w2, self.h2);
    }

    /// Fills in an empty square.
    fn put(&mut self, i: usize, colour: u8) {
        let w = self.w2 as usize;
        self.grid[i] = colour;
        let counts = self.scratch.of(colour);
        counts.rows[i / w] += 1;
        counts.cols[i % w] += 1;

        // It may make a pair with a gap, along its row or its column,
        // seen from itself or from the square either side.
        let (x, y) = (i % w, i / w);
        let (lo, hi) = (x.max(2) - 1, (x + 1).min(w - 2));
        for cx in lo..=hi {
            self.near[0].set(y * w + cx);
            self.near[1].set(y * w + cx);
        }
        let h = self.h2 as usize;
        let (lo, hi) = (y.max(2) - 1, (y + 1).min(h - 2));
        for cy in lo..=hi {
            self.near[2].set(cy * w + x);
            self.near[3].set(cy * w + x);
        }

        // And its row and its column have changed.
        for pair in self.lines.chunks_exact_mut(2) {
            pair[0].set(y);
            pair[1].set(x);
        }
    }

    /// Two of `check` with a gap beside or between them: the gap is
    /// `block`, the other colour.
    fn check_threes(&mut self, which: usize, horizontal: bool, check: u8, block: u8) -> i32 {
        let (w, h) = (self.w2 as usize, self.h2 as usize);
        let step = if horizontal { 1 } else { w };
        let mut ret = 0;

        let mut from = 0;
        while let Some(i2) = self.near[which].next(from) {
            from = i2 + 1;
            self.near[which].clear(i2);

            // Only squares with one on each side along the line.
            let (x, y) = (i2 % w, i2 / w);
            if horizontal && (x == 0 || x == w - 1) || !horizontal && (y == 0 || y == h - 1) {
                continue;
            }
            let (i1, i3) = (i2 - step, i2 + step);

            if self.grid[i1] == check && self.grid[i2] == check && self.grid[i3] == EMPTY {
                ret += 1;
                self.put(i3, block);
            }
            if self.grid[i1] == check && self.grid[i2] == EMPTY && self.grid[i3] == check {
                ret += 1;
                self.put(i2, block);
            }
            if self.grid[i1] == EMPTY && self.grid[i2] == check && self.grid[i3] == check {
                ret += 1;
                self.put(i1, block);
            }
        }

        ret
    }

    fn check_all_threes(&mut self) -> i32 {
        let mut ret = 0;
        ret += self.check_threes(0, true, N_ONE, N_ZERO);
        ret += self.check_threes(1, true, N_ZERO, N_ONE);
        ret += self.check_threes(2, false, N_ONE, N_ZERO);
        ret += self.check_threes(3, false, N_ZERO, N_ONE);
        ret
    }

    /// A line with all its `check` and another with all but one, in the
    /// same places: where the first has its last, the second must have
    /// `block`, or the two would be the same.
    fn check_uniques(&mut self, horizontal: bool, check: u8, block: u8) -> i32 {
        let (w2, h2) = (self.w2 as usize, self.h2 as usize);
        let (rmult, cmult) = if horizontal { (w2, 1) } else { (1, w2) };
        let (nr, nc) = if horizontal { (h2, w2) } else { (w2, h2) };
        let max = (nc / 2) as i32;
        let mut ret = 0;

        // What comes of a pair of lines depends on where they have
        // `check`, and on whether the square in question is still empty.
        // This fills squares only with the other colour, so a pair that
        // had nothing to give last time has nothing now unless one of
        // its lines has changed since.
        let set = line_set(RULE_UNIQUE, horizontal, block);
        if self.lines[set].next(0).is_none() {
            return 0;
        }
        let changed = core::mem::replace(&mut self.lines[set], Marks::new(nr, false));

        for r in 0..nr {
            if self.scratch.of(check).along(horizontal)[r] != max {
                continue;
            }
            for r2 in 0..nr {
                if self.scratch.of(check).along(horizontal)[r2] != max - 1 {
                    continue;
                }
                if !changed.has(r) && !changed.has(r2) {
                    continue;
                }

                let mut nmatch = 0;
                let mut nonmatch = None;
                for c in 0..nc {
                    if self.grid[r * rmult + c * cmult] == check {
                        if self.grid[r2 * rmult + c * cmult] == check {
                            nmatch += 1;
                        } else {
                            nonmatch = Some(c);
                        }
                    }
                }

                if nmatch == max - 1 {
                    let i1 =
                        r2 * rmult + nonmatch.expect("a line one short has a square to differ in") * cmult;
                    if self.grid[i1] == block {
                        continue;
                    }
                    assert!(self.grid[i1] == EMPTY);
                    self.put(i1, block);
                    ret += 1;
                }
            }
        }

        ret
    }

    fn check_all_uniques(&mut self) -> i32 {
        let mut ret = 0;
        ret += self.check_uniques(true, N_ONE, N_ZERO);
        ret += self.check_uniques(true, N_ZERO, N_ONE);
        ret += self.check_uniques(false, N_ONE, N_ZERO);
        ret += self.check_uniques(false, N_ZERO, N_ONE);
        ret
    }

    /// Fills every empty square of a line with `fill`.
    fn fill_row(&mut self, i: usize, horizontal: bool, fill: u8) -> i32 {
        let (w2, h2) = (self.w2 as usize, self.h2 as usize);
        let mut ret = 0;

        for j in 0..if horizontal { w2 } else { h2 } {
            let p = if horizontal { i * w2 + j } else { j * w2 + i };
            if self.grid[p] == EMPTY {
                ret += 1;
                self.put(p, fill);
            }
        }

        ret
    }

    /// The count along a line of the colour that is not `fill`, and of
    /// `fill`.
    fn line_counts(&self, i: usize, horizontal: bool, fill: u8) -> (i32, i32) {
        let (ones, zeros) = (self.scratch.ones.along(horizontal)[i], self.scratch.zeros.along(horizontal)[i]);
        if fill == N_ZERO {
            (ones, zeros)
        } else {
            (zeros, ones)
        }
    }

    /// A line with all of one colour and one square left: that square is
    /// `fill`, the other colour.
    fn check_single_gap(&mut self, horizontal: bool, fill: u8) -> i32 {
        let target = if horizontal { self.w2 } else { self.h2 } / 2;
        let set = line_set(RULE_SINGLE_GAP, horizontal, fill);
        let mut ret = 0;

        let mut from = 0;
        while let Some(i) = self.lines[set].next(from) {
            from = i + 1;
            self.lines[set].clear(i);

            let (complete, other) = self.line_counts(i, horizontal, fill);
            if complete == target && other == target - 1 {
                ret += self.fill_row(i, horizontal, fill);
            }
        }

        ret
    }

    fn check_all_single_gap(&mut self) -> i32 {
        let mut ret = 0;
        ret += self.check_single_gap(true, N_ZERO);
        ret += self.check_single_gap(false, N_ZERO);
        ret += self.check_single_gap(true, N_ONE);
        ret += self.check_single_gap(false, N_ONE);
        ret
    }

    /// A line with all of one colour: the rest of it is `fill`.
    fn check_complete_nums(&mut self, horizontal: bool, fill: u8) -> i32 {
        let target = if horizontal { self.w2 } else { self.h2 } / 2;
        let set = line_set(RULE_COMPLETE, horizontal, fill);
        let mut ret = 0;

        let mut from = 0;
        while let Some(i) = self.lines[set].next(from) {
            from = i + 1;
            self.lines[set].clear(i);

            let (complete, other) = self.line_counts(i, horizontal, fill);
            if complete == target && other < target {
                ret += self.fill_row(i, horizontal, fill);
            }
        }

        ret
    }

    fn check_all_complete_nums(&mut self) -> i32 {
        let mut ret = 0;
        ret += self.check_complete_nums(true, N_ZERO);
        ret += self.check_complete_nums(false, N_ZERO);
        ret += self.check_complete_nums(true, N_ONE);
        ret += self.check_complete_nums(false, N_ONE);
        ret
    }

    /// Whether a line has all but one of the colour that is not `fill`,
    /// and at least two of `fill` still to come.
    fn nearly(&self, i: usize, horizontal: bool, fill: u8) -> bool {
        let half = if horizontal { self.w2 } else { self.h2 } / 2;
        let (complete, other) = self.line_counts(i, horizontal, fill);
        !(complete < half - 1 || other > half - 2)
    }

    /// In such a line, if three squares in a row would be all `fill`
    /// once the one went elsewhere, the one goes among those three, and
    /// every other empty square of the line is `fill`.
    fn check_near_complete(&mut self, horizontal: bool, fill: u8) -> i32 {
        let (w2, h2) = (self.w2 as usize, self.h2 as usize);
        let step = if horizontal { 1 } else { w2 };
        let len = if horizontal { w2 } else { h2 };
        let set = line_set(RULE_NEAR_COMPLETE, horizontal, fill);
        let mut ret = 0;

        // The C goes row by row whichever way the lines run. Nothing
        // done in one column touches what is asked of another, so going
        // column by column for columns comes to the same.
        let mut from = 0;
        while let Some(i) = self.lines[set].next(from) {
            from = i + 1;
            self.lines[set].clear(i);

            // Filling the line can stop it from being such a one. The C
            // asks again at every square of a column, but of a row only
            // at the start.
            if !self.nearly(i, horizontal, fill) {
                continue;
            }

            let start = if horizontal { i * w2 } else { i };
            for j in 1..len - 1 {
                if !horizontal && !self.nearly(i, horizontal, fill) {
                    break;
                }

                let i2 = start + j * step;
                let (i1, i3) = (i2 - step, i2 + step);
                let (g1, g2, g3) = (self.grid[i1], self.grid[i2], self.grid[i3]);

                // The squares of the three to keep from being filled.
                let held: &[usize] = if g1 == fill && g2 == EMPTY && g3 == EMPTY {
                    &[i2, i3]
                } else if g1 == EMPTY && g2 == fill && g3 == EMPTY {
                    &[i1, i3]
                } else if g1 == EMPTY && g2 == EMPTY && g3 == fill {
                    &[i1, i2]
                } else if g1 == EMPTY && g2 == EMPTY && g3 == EMPTY {
                    &[i1, i2, i3]
                } else {
                    continue;
                };

                for &sq in held {
                    self.grid[sq] = BOGUS;
                }
                ret += self.fill_row(i, horizontal, fill);
                for &sq in held {
                    self.grid[sq] = EMPTY;
                }
            }
        }

        ret
    }

    fn check_all_near_complete(&mut self) -> i32 {
        let mut ret = 0;
        ret += self.check_near_complete(true, N_ZERO);
        ret += self.check_near_complete(false, N_ZERO);
        ret += self.check_near_complete(true, N_ONE);
        ret += self.check_near_complete(false, N_ONE);
        ret
    }

    /// Fills in what the rules up to difficulty `diff` can, each rule
    /// being tried only when those before it find nothing. Returns the
    /// hardest rule that was needed, or -1 for none.
    fn solve(&mut self, diff: i32) -> i32 {
        let mut maxdiff = -1;

        loop {
            if self.check_all_threes() != 0 {
                maxdiff = maxdiff.max(DIFF_TRIVIAL);
                continue;
            }

            if self.check_all_single_gap() != 0 {
                maxdiff = maxdiff.max(DIFF_TRIVIAL);
                continue;
            }

            if diff < DIFF_EASY {
                break;
            }

            if self.check_all_complete_nums() != 0 {
                maxdiff = maxdiff.max(DIFF_EASY);
                continue;
            }

            if self.unique && self.check_all_uniques() != 0 {
                maxdiff = maxdiff.max(DIFF_EASY);
                continue;
            }

            if diff < DIFF_NORMAL {
                break;
            }

            if self.check_all_near_complete() != 0 {
                maxdiff = maxdiff.max(DIFF_NORMAL);
                continue;
            }

            break;
        }

        maxdiff
    }
}

/// Counts the threes of `check` in a line, marking them in `errors`.
fn validate_rows(
    w2: i32,
    h2: i32,
    grid: &[u8],
    horizontal: bool,
    check: u8,
    mut errors: Option<&mut [i32]>,
) -> i32 {
    let dx = if horizontal { 1 } else { 0 };
    let dy = 1 - dx;
    let mut ret = 0;

    let (err1, err2, err3) = if horizontal {
        (FE_HOR_ROW_LEFT, FE_HOR_ROW_MID, FE_HOR_ROW_RIGHT)
    } else {
        (FE_VER_ROW_TOP, FE_VER_ROW_MID, FE_VER_ROW_BOTTOM)
    };

    for y in dy..h2 - dy {
        for x in dx..w2 - dx {
            let i1 = ((y - dy) * w2 + (x - dx)) as usize;
            let i2 = (y * w2 + x) as usize;
            let i3 = ((y + dy) * w2 + (x + dx)) as usize;

            if grid[i1] == check && grid[i2] == check && grid[i3] == check {
                ret += 1;
                if let Some(errors) = errors.as_deref_mut() {
                    errors[i1] |= err1;
                    errors[i2] |= err2;
                    errors[i3] |= err3;
                }
            }
        }
    }

    ret
}

/// Counts the pairs of full lines that are the same, marking them.
fn validate_unique(w2: i32, h2: i32, grid: &[u8], horizontal: bool, mut errors: Option<&mut [i32]>) -> i32 {
    let (w2, h2) = (w2 as usize, h2 as usize);
    let (rmult, cmult) = if horizontal { (w2, 1) } else { (1, w2) };
    let (nr, nc) = if horizontal { (h2, w2) } else { (w2, h2) };
    let err = if horizontal { FE_ROW_MATCH } else { FE_COL_MATCH };
    let mut ret = 0;

    for r in 0..nr {
        if (0..nc).any(|c| grid[r * rmult + c * cmult] == EMPTY) {
            continue;
        }

        for r2 in r + 1..nr {
            if (0..nc).all(|c| grid[r * rmult + c * cmult] == grid[r2 * rmult + c * cmult]) {
                if let Some(errors) = errors.as_deref_mut() {
                    for c in 0..nc {
                        errors[r * rmult + c * cmult] |= err;
                        errors[r2 * rmult + c * cmult] |= err;
                    }
                }
                ret += 1;
            }
        }
    }

    ret
}

/// -1 if there is a three in a line anywhere, or (when lines must
/// differ) two the same; 0 if not.
fn validate_all_rows(w2: i32, h2: i32, unique: bool, grid: &[u8], mut errors: Option<&mut [i32]>) -> i32 {
    let mut errcount = 0;

    errcount += validate_rows(w2, h2, grid, true, N_ONE, errors.as_deref_mut());
    errcount += validate_rows(w2, h2, grid, false, N_ONE, errors.as_deref_mut());
    errcount += validate_rows(w2, h2, grid, true, N_ZERO, errors.as_deref_mut());
    errcount += validate_rows(w2, h2, grid, false, N_ZERO, errors.as_deref_mut());

    if unique {
        errcount += validate_unique(w2, h2, grid, true, errors.as_deref_mut());
        errcount += validate_unique(w2, h2, grid, false, errors);
    }

    if errcount != 0 {
        -1
    } else {
        0
    }
}

/// -1 if some line has too many of a colour, 1 if none has but some has
/// too few, 0 if every line is exactly half and half. `errors` gets a
/// flag for too many: ones by row, zeros by row, ones by column, zeros
/// by column.
fn validate_counts(w2: i32, h2: i32, scratch: &Scratch, mut errors: Option<&mut [bool]>) -> i32 {
    let (w, h) = (w2 / 2, h2 / 2);
    let (w2, h2) = (w2 as usize, h2 as usize);
    let mut below = false;
    let mut above = false;

    let mut check = |count: i32, half: i32, slot: usize| {
        if count < half {
            below = true;
        }
        if count > half {
            above = true;
        }
        if let Some(errors) = errors.as_deref_mut() {
            errors[slot] = count > half;
        }
    };

    for i in 0..w2 {
        check(scratch.ones.cols[i], h, 2 * h2 + i);
        check(scratch.zeros.cols[i], h, 2 * h2 + w2 + i);
    }
    for i in 0..h2 {
        check(scratch.ones.rows[i], w, i);
        check(scratch.zeros.rows[i], w, h2 + i);
    }

    if above {
        -1
    } else if below {
        1
    } else {
        0
    }
}

/// Fills an empty grid at random: squares in a random order, each given
/// a random colour unless the solver has got to it first. Returns the
/// grid if what comes out is a valid one, which it often is not.
fn fill_game(w2: i32, h2: i32, unique: bool, rs: &mut RandomState) -> Option<Vec<u8>> {
    let s = (w2 * h2) as usize;
    let mut board = Board::new(w2, h2, unique, &vec![EMPTY; s]);

    let mut spaces: Vec<i32> = (0..s as i32).collect();
    rs.shuffle(&mut spaces);

    for &i in &spaces {
        let i = i as usize;
        if board.grid[i] != EMPTY {
            continue;
        }

        board.put(i, if rs.upto(2) != 0 { N_ONE } else { N_ZERO });
        board.solve(DIFFCOUNT);
    }

    let valid = validate_all_rows(w2, h2, unique, &board.grid, None) == 0
        && validate_counts(w2, h2, &board.scratch, None) == 0;
    valid.then_some(board.grid)
}

pub struct Ui {
    cx: i32,
    cy: i32,
    cursor: bool,
}

pub struct DrawState {
    tilesize: i32,
    started: bool,
    gridfs: Vec<i32>,
    rowfs: Vec<bool>,
    grid: Vec<i32>,
}

impl DrawState {
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.tilesize / 2
    }
}

const FLASH_FRAME: f32 = 0.12;
const FLASH_TIME: f32 = FLASH_FRAME * 3.0;

/// A red frame, for three in a line.
fn draw_err_rectangle(dr: &mut Drawing, x: i32, y: i32, w: i32, h: i32, tilesize: i32) {
    let thick = tilesize / 10;
    let margin = tilesize / 20;

    dr.rect(x + margin, y + margin, w - 2 * margin, thick, COL_ERROR);
    dr.rect(x + margin, y + margin, thick, h - 2 * margin, COL_ERROR);
    dr.rect(x + margin, y + h - margin - thick, w - 2 * margin, thick, COL_ERROR);
    dr.rect(x + w - margin - thick, y + margin, thick, h - 2 * margin, COL_ERROR);
}

fn draw_tile(dr: &mut Drawing, x: i32, y: i32, tilesize: i32, tile: i32) {
    dr.clip(x, y, tilesize, tilesize);

    // The square itself.
    dr.rect(x, y, tilesize, tilesize, COL_GRID);

    let mut val = if tile & FF_ZERO != 0 {
        COL_0
    } else if tile & FF_ONE != 0 {
        COL_1
    } else {
        COL_EMPTY
    };
    let coloured = val == COL_0 || val == COL_1;

    if tile & (FF_FLASH1 | FF_FLASH2) != 0 && coloured {
        val += if tile & FF_FLASH1 != 0 { 1 } else { 2 };
    }

    dr.rect(x, y, tilesize - 1, tilesize - 1, val);

    // A bevel on the squares the puzzle came with.
    if (val == COL_0 || val == COL_1) && tile & FF_IMMUTABLE != 0 {
        let inset = tilesize / 6;
        let len = tilesize - 2 * inset - 2;
        dr.rect(x + inset, y + inset, len, 2, val + 2);
        dr.rect(x + inset, y + inset, 2, len, val + 2);
        dr.rect(x + inset + 1, y + tilesize - inset - 2, len, 2, val + 1);
        dr.rect(x + tilesize - inset - 2, y + inset + 1, 2, len, val + 1);
    }

    // Three in a line. The frame runs on into the next square, where
    // the clip cuts it.
    if tile & (FE_HOR_ROW_LEFT | FE_HOR_ROW_RIGHT) != 0 {
        let (mut left, mut right) = (x, x + tilesize - 1);
        if tile & FE_HOR_ROW_LEFT != 0 {
            right += tilesize / 2;
        }
        if tile & FE_HOR_ROW_RIGHT != 0 {
            left -= tilesize / 2;
        }
        draw_err_rectangle(dr, left, y, right - left, tilesize - 1, tilesize);
    }
    if tile & (FE_VER_ROW_TOP | FE_VER_ROW_BOTTOM) != 0 {
        let (mut top, mut bottom) = (y, y + tilesize - 1);
        if tile & FE_VER_ROW_TOP != 0 {
            bottom += tilesize / 2;
        }
        if tile & FE_VER_ROW_BOTTOM != 0 {
            top -= tilesize / 2;
        }
        draw_err_rectangle(dr, x, top, tilesize - 1, bottom - top, tilesize);
    }

    // Too many of this colour in the row or column.
    if tile & FE_COUNT != 0 {
        dr.text(
            x + tilesize / 2,
            y + tilesize / 2,
            ffi::FONT_VARIABLE,
            tilesize / 2,
            ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
            COL_ERROR,
            "!",
        );
    }

    // A row or column the same as another.
    if tile & FE_ROW_MATCH != 0 {
        dr.rect(x, y + tilesize / 2 - tilesize / 12, tilesize, 2 * (tilesize / 12), COL_ERROR);
    }
    if tile & FE_COL_MATCH != 0 {
        dr.rect(x + tilesize / 2 - tilesize / 12, y, 2 * (tilesize / 12), tilesize, COL_ERROR);
    }

    if tile & FF_CURSOR != 0 {
        let t = tilesize / 12;
        dr.rect(x, y, t, tilesize - 1, COL_CURSOR);
        dr.rect(x, y, tilesize - 1, t, COL_CURSOR);
        dr.rect(x + tilesize - 1 - t, y, t, tilesize - 1, COL_CURSOR);
        dr.rect(x, y + tilesize - 1 - t, tilesize - 1, t, COL_CURSOR);
    }

    dr.unclip();
    dr.update(x, y, tilesize, tilesize);
}

pub struct Unruly;

impl Game for Unruly {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Unruly";
    const WINHELP_TOPIC: &'static CStr = c"games.unruly";
    const HTMLHELP_TOPIC: &'static CStr = c"unruly";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[0].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{} {}", p.w2, p.h2, DIFF_NAMES[p.diff as usize]), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;

        params.unique = false;

        params.w2 = atoi(p);
        p = &p[digits(p)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.h2 = atoi(p);
            p = &p[digits(p)..];
        } else {
            params.h2 = params.w2;
        }

        if let Some(rest) = p.strip_prefix(b"u") {
            p = rest;
            params.unique = true;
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
        let mut buf = format!("{}x{}", params.w2, params.h2);
        if params.unique {
            buf.push('u');
        }
        if full {
            buf.push('d');
            // (The C reads off the end of its table for a difficulty
            // there is not; here that is left as the bare `d`.)
            if let Some(&c) = usize::try_from(params.diff).ok().and_then(|d| DIFF_CHARS.get(d)) {
                buf.push(c as char);
            }
        }
        buf
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w2) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h2) },
            ConfigItem::Boolean { name: c"Unique rows and columns", kw: None, value: params.unique },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Trivial:Easy:Normal",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w2: atoi(cfg.string(0)),
            h2: atoi(cfg.string(1)),
            unique: cfg.boolean(2),
            diff: cfg.choice(3),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w2 & 1 != 0 || params.h2 & 1 != 0 {
            return Some(c"Width and height must both be even");
        }
        if params.w2 < 6 || params.h2 < 6 {
            return Some(c"Width and height must be at least 6");
        }
        if params.w2 > i32::MAX / params.h2 {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.unique {
            // How many rows of 2n squares there are with n of each
            // colour and no three in a line the same (OEIS A177790). A
            // grid cannot have more rows than that and all different.
            const A177790: [i64; 24] = [
                1, 2, 6, 14, 34, 84, 208, 518, 1296, 3254, 8196, 20700, 52404, 132942, 337878, 860142,
                2192902, 5598144, 14308378, 36610970, 93770358, 240390602, 616787116, 1583765724,
            ];
            let limit = 2 * A177790.len() as i32;
            if params.w2 < limit && params.h2 as i64 > A177790[(params.w2 / 2) as usize] {
                return Some(c"Puzzle is too tall for unique-rows mode");
            }
            if params.h2 < limit && params.w2 as i64 > A177790[(params.h2 / 2) as usize] {
                return Some(c"Puzzle is too long for unique-rows mode");
            }
        }
        if params.diff >= DIFFCOUNT {
            return Some(c"Unknown difficulty rating");
        }

        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w2, h2, unique) = (params.w2, params.h2, params.unique);
        let s = (w2 * h2) as usize;

        let mut solver = Board::new(w2, h2, unique, &vec![EMPTY; s]);

        let grid = loop {
            // A full valid grid, by trying until one comes out.
            let mut grid = loop {
                if let Some(grid) = fill_game(w2, h2, unique, rs) {
                    break grid;
                }
            };

            // Empty the squares, in a random order, that the solver can
            // fill in again.
            let mut spaces: Vec<i32> = (0..s as i32).collect();
            rs.shuffle(&mut spaces);

            for &i in &spaces {
                let i = i as usize;
                let c = grid[i];
                grid[i] = EMPTY;

                solver.reset(&grid);
                solver.solve(params.diff);

                if validate_counts(w2, h2, &solver.scratch, None) != 0 {
                    grid[i] = c;
                }
            }

            // It must not be easier than was asked for.
            if params.diff > 0 {
                solver.reset(&grid);
                solver.solve(params.diff - 1);
                if validate_counts(w2, h2, &solver.scratch, None) > 0 {
                    break grid;
                }
            } else {
                break grid;
            }
        };

        // A letter for each filled square, and one more for the end of
        // the grid: lower case for white and upper for black, `a` if it
        // comes straight after the last and later letters for the empty
        // squares between. `z` is 25 empty squares and no more.
        let mut desc = String::with_capacity(s + 1);
        let mut run = 0u32;
        for i in 0..=s {
            if i == s || grid[i] == N_ZERO {
                while run > 24 {
                    desc.push('z');
                    run -= 25;
                }
                desc.push((b'a' + run as u8) as char);
                run = 0;
            } else if grid[i] == N_ONE {
                while run > 24 {
                    desc.push('Z');
                    run -= 25;
                }
                desc.push((b'A' + run as u8) as char);
                run = 0;
            } else {
                run += 1;
            }
        }

        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let s = params.w2 as i64 * params.h2 as i64;
        let mut pos = 0i64;

        for &c in desc {
            pos += match c {
                b'a'..=b'y' => 1 + (c - b'a') as i64,
                b'A'..=b'Y' => 1 + (c - b'A') as i64,
                b'z' | b'Z' => 25,
                _ => return Some(c"Description contains invalid characters"),
            };
        }

        if pos < s + 1 {
            return Some(c"Description too short");
        }
        if pos > s + 1 {
            return Some(c"Description too long");
        }

        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w2, h2) = (params.w2, params.h2);
        let s = (w2 * h2) as usize;
        let mut grid = vec![EMPTY; s];
        let mut immutable = vec![false; s];

        let mut pos = 0usize;
        for &c in desc {
            let (skip, colour) = match c {
                b'a'..=b'y' => ((c - b'a') as usize, N_ZERO),
                b'A'..=b'Y' => ((c - b'A') as usize, N_ONE),
                b'z' | b'Z' => {
                    pos += 25;
                    continue;
                }
                _ => continue,
            };
            pos += skip;
            if pos < s {
                grid[pos] = colour;
                immutable[pos] = true;
            }
            pos += 1;
        }

        State {
            w2,
            h2,
            unique: params.unique,
            grid,
            immutable: Rc::new(immutable),
            completed: false,
            cheated: false,
        }
    }

    fn solve(orig: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let (w2, h2) = (orig.w2, orig.h2);
        let mut board = Board::new(w2, h2, orig.unique, &orig.grid);
        board.solve(DIFFCOUNT);
        let grid = &board.grid;

        let mut result = validate_counts(w2, h2, &board.scratch, None);
        if validate_all_rows(w2, h2, orig.unique, grid, None) == -1 {
            result = -1;
        }

        match result {
            0 => {
                let mut ret = String::with_capacity(grid.len() + 1);
                ret.push('S');
                ret.extend(grid.iter().map(|&c| if c == N_ONE { '1' } else { '0' }));
                Ok(ret)
            }
            1 => Err(c"No solution found."),
            _ => Err(c"Puzzle is invalid."),
        }
    }

    fn text_format(state: &State) -> String {
        let (w2, h2) = (state.w2 as usize, state.h2 as usize);
        let mut ret = String::with_capacity((w2 * 2 + 1) * h2);

        for y in 0..h2 {
            for x in 0..w2 {
                ret.push(match state.grid[y * w2 + x] {
                    N_ONE => '1',
                    N_ZERO => '0',
                    _ => '.',
                });
                ret.push(' ');
            }
            ret.push('\n');
        }

        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            cx: 0,
            cy: 0,
            // SAFETY: reads an environment variable.
            cursor: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 },
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cursor = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        let i = (ui.cy * state.w2 + ui.cx) as usize;

        if ui.cursor && (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) {
            if state.immutable[i] {
                return c"";
            }
            let first = button == ffi::CURSOR_SELECT;
            return match state.grid[i] {
                EMPTY => {
                    if first {
                        c"Black"
                    } else {
                        c"White"
                    }
                }
                N_ONE => {
                    if first {
                        c"White"
                    } else {
                        c"Empty"
                    }
                }
                N_ZERO => {
                    if first {
                        c"Empty"
                    } else {
                        c"Black"
                    }
                }
                _ => c"",
            };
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
        let (mut hx, mut hy) = (ui.cx, ui.cy);
        let (w2, h2) = (state.w2, state.h2);
        // What to answer when a press changes nothing on the board:
        // whether it at least hid the cursor.
        let mut hid_cursor = false;

        let button = button & !ffi::MOD_MASK;
        let mouse = button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON || button == ffi::MIDDLE_BUTTON;

        if mouse {
            let Some(ts) = ds.map(|ds| ds.tilesize).filter(|&ts| ts > 0) else {
                return Move::Unused;
            };
            let (gx, gy) = ((ox - ts / 2) / ts, (oy - ts / 2) / ts);

            if ox >= ts / 2 && gx < w2 && oy >= ts / 2 && gy < h2 {
                hx = gx;
                hy = gy;
                // The cursor follows the finger, so that the keys act on
                // the square last touched.
                ui.cx = gx;
                ui.cy = gy;
                if ui.cursor {
                    ui.cursor = false;
                    hid_cursor = true;
                }
            } else {
                return Move::Unused;
            }
        }
        let nullret = |hid: bool| if hid { Move::UiUpdate } else { Move::NoEffect };

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            return move_cursor(button, &mut ui.cx, &mut ui.cy, w2, h2, false, Some(&mut ui.cursor));
        }

        let key = |c: u8| button == c as i32;
        if (ui.cursor
            && (button == ffi::CURSOR_SELECT
                || button == ffi::CURSOR_SELECT2
                || key(8)
                || key(b'0')
                || key(b'1')
                || key(b'2')))
            || mouse
        {
            let at = (hy * w2 + hx) as usize;
            if state.immutable[at] {
                return nullret(hid_cursor);
            }

            let i = state.grid[at];
            let c = if key(b'0') || key(b'2') {
                N_ZERO
            } else if key(b'1') {
                N_ONE
            } else if button == ffi::MIDDLE_BUTTON {
                EMPTY
            } else if button == ffi::CURSOR_SELECT2 || button == ffi::RIGHT_BUTTON {
                // Empty, white, black and round again.
                match i {
                    EMPTY => N_ZERO,
                    N_ZERO => N_ONE,
                    _ => EMPTY,
                }
            } else if button == ffi::CURSOR_SELECT || button == ffi::LEFT_BUTTON {
                // Empty, black, white and round again.
                match i {
                    EMPTY => N_ONE,
                    N_ONE => N_ZERO,
                    _ => EMPTY,
                }
            } else {
                EMPTY // backspace
            };

            if i == c {
                return nullret(hid_cursor);
            }

            let c = match c {
                N_ZERO => '0',
                N_ONE => '1',
                _ => '-',
            };
            return Move::Make(format!("P{c},{hx},{hy}"));
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let (w2, h2) = (state.w2, state.h2);
        let s = (w2 * h2) as usize;

        if let Some(p) = mv.strip_prefix(b"S") {
            // The whole grid, a digit for each square.
            if p.len() < s || p[..s].iter().any(|&c| c != b'0' && c != b'1') {
                return None;
            }
            let mut ret = state.clone();
            for (g, &c) in ret.grid.iter_mut().zip(p) {
                *g = if c == b'1' { N_ONE } else { N_ZERO };
            }
            ret.completed = true;
            ret.cheated = true;
            return Some(ret);
        }

        // `P`, what to put (`-` for nothing), and where.
        let p = mv.strip_prefix(b"P")?;
        let (&c, p) = p.split_first()?;
        let (x, p) = scan_int(p.strip_prefix(b",")?)?;
        let (y, _) = scan_int(p.strip_prefix(b",")?)?;
        if x < 0 || x >= w2 || y < 0 || y >= h2 || !matches!(c, b'-' | b'0' | b'1') {
            return None;
        }

        let i = (y * w2 + x) as usize;
        if state.immutable[i] {
            return None;
        }

        let mut ret = state.clone();
        ret.grid[i] = match c {
            b'1' => N_ONE,
            b'0' => N_ZERO,
            _ => EMPTY,
        };

        if !ret.completed
            && validate_counts(w2, h2, &Scratch::new(w2, h2, &ret.grid), None) == 0
            && validate_all_rows(w2, h2, ret.unique, &ret.grid, None) == 0
        {
            ret.completed = true;
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (tilesize * (params.w2 + 1), tilesize * (params.h2 + 1))
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];

        ret[COL_BACKGROUND as usize * 3..][..3].copy_from_slice(&fe.default_colour());

        let mut grey =
            |colour: i32, level: f32| ret[colour as usize * 3..colour as usize * 3 + 3].fill(level);
        grey(COL_1, 0.23);
        grey(COL_1_HIGHLIGHT, 0.6);
        grey(COL_1_LOWLIGHT, 0.0);
        grey(COL_0, 0.95);
        grey(COL_0_HIGHLIGHT, 1.0);
        grey(COL_0_LOWLIGHT, 0.9);
        grey(COL_EMPTY, 0.5);
        grey(COL_GRID, 0.3);

        fe.mkhighlight_specific(&mut ret, COL_0, COL_0_HIGHLIGHT, COL_0_LOWLIGHT);
        fe.mkhighlight_specific(&mut ret, COL_1, COL_1_HIGHLIGHT, COL_1_LOWLIGHT);

        ret[COL_ERROR as usize * 3..COL_ERROR as usize * 3 + 3].copy_from_slice(&[1.0, 0.0, 0.0]);
        ret[COL_CURSOR as usize * 3..COL_CURSOR as usize * 3 + 3].copy_from_slice(&[0.0, 0.7, 0.0]);

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let (w2, h2) = (state.w2 as usize, state.h2 as usize);
        DrawState {
            tilesize: 0,
            started: false,
            gridfs: vec![0; w2 * h2],
            rowfs: vec![false; 2 * (w2 + h2)],
            grid: vec![-1; w2 * h2],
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
        let (w2, h2) = (state.w2, state.h2);
        let ts = ds.tilesize;

        if !ds.started {
            // The outer edge of the grid.
            dr.rect(
                ds.coord(0) - ts / 10,
                ds.coord(0) - ts / 10,
                ts * w2 + 2 * (ts / 10) - 1,
                ts * h2 + 2 * (ts / 10) - 1,
                COL_GRID,
            );
            dr.update(0, 0, ts * (w2 + 1), ts * (h2 + 1));
            ds.started = true;
        }

        let flash = if flash_time > 0.0 {
            if (flash_time / FLASH_FRAME) as i32 == 1 {
                FF_FLASH2
            } else {
                FF_FLASH1
            }
        } else {
            0
        };

        ds.gridfs.fill(0);
        validate_all_rows(w2, h2, state.unique, &state.grid, Some(&mut ds.gridfs));
        ds.rowfs.fill(false);
        validate_counts(w2, h2, &Scratch::new(w2, h2, &state.grid), Some(&mut ds.rowfs));

        let (wu, hu) = (w2 as usize, h2 as usize);
        for y in 0..hu {
            for x in 0..wu {
                let i = y * wu + x;
                let mut tile = ds.gridfs[i];

                if state.grid[i] == N_ONE {
                    tile |= FF_ONE;
                    if ds.rowfs[y] || ds.rowfs[2 * hu + x] {
                        tile |= FE_COUNT;
                    }
                } else if state.grid[i] == N_ZERO {
                    tile |= FF_ZERO;
                    if ds.rowfs[hu + y] || ds.rowfs[2 * hu + wu + x] {
                        tile |= FE_COUNT;
                    }
                }

                tile |= flash;

                if state.immutable[i] {
                    tile |= FF_IMMUTABLE;
                }

                if ui.cursor && ui.cx == x as i32 && ui.cy == y as i32 {
                    tile |= FF_CURSOR;
                }

                if ds.grid[i] != tile {
                    ds.grid[i] = tile;
                    draw_tile(dr, ds.coord(x as i32), ds.coord(y as i32), ts, tile);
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
        ui.cursor.then(|| (ds.coord(ui.cx), ds.coord(ui.cy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, phrase, three_way};
    let (w, h) = (state.w2, state.h2);
    board.grid(h, w);
    for y in 0..h {
        for x in 0..w {
            let i = (y * w + x) as usize;
            let (v, given) = (state.grid[i], state.immutable[i]);
            let colour = match v {
                N_ONE => "black",
                N_ZERO => "white",
                _ => "empty",
            };
            // What is wrong with it is what was last drawn: three in a
            // line, or too many of a colour in its row or column.
            let drawn = ds.gridfs.get(i).copied().unwrap_or(0);
            let text = phrase(&[
                if given { "given" } else { "" },
                colour,
                if drawn & (FE_HOR_ROW_MID | FE_VER_ROW_TOP | FE_VER_ROW_BOTTOM) != 0 {
                    "three in a line"
                } else {
                    ""
                },
                if drawn & FE_COUNT != 0 { "too many in its line" } else { "" },
                if drawn & (FE_ROW_MATCH | FE_COL_MATCH) != 0 { "line repeated" } else { "" },
            ]);
            let item = board.square(y, x, (ds.coord(x), ds.coord(y)), ds.tilesize, text);
            if given {
                continue;
            }
            match v {
                N_ONE => three_way(item, 1, "black", "white", false),
                N_ZERO => three_way(item, 2, "black", "white", false),
                _ => three_way(item, 0, "black", "white", false),
            }
            // The middle button empties it whatever it is; that does
            // for "Unmark" from either colour, in place of the above.
            if v != EMPTY {
                let middle = item.middle();
                item.actions.retain(|a| a.name != "Unmark");
                item.action("Unmark", click(middle, ffi::MIDDLE_BUTTON).to_vec());
            }
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Unruly", State, DrawState, Ui, describe);

crate::export_game!(unruly, Unruly);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_unruly: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_unruly) }
    }

    const KEYS: &str = "012\u{8}";

    fn params(text: &str) -> Params {
        let mut p = Unruly::default_params();
        Unruly::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Unruly::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Unruly::new_desc(&p, &mut rs, false);
        assert_eq!(Unruly::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
        (make(c()), make(&unruly))
    }

    /// A grid from rows of `1`, `0` and `.`.
    fn grid_of(rows: &[&str]) -> Vec<u8> {
        rows.iter()
            .flat_map(|row| row.bytes())
            .map(|c| match c {
                b'1' => N_ONE,
                b'0' => N_ZERO,
                _ => EMPTY,
            })
            .collect()
    }

    /// The description of a grid, as the generator writes it.
    fn desc_of(rows: &[&str]) -> String {
        let mut desc = String::new();
        let mut run = 0u8;
        for c in rows.iter().flat_map(|row| row.bytes()).chain(*b"0") {
            if c == b'.' {
                run += 1;
                continue;
            }
            while run > 24 {
                desc.push(if c == b'1' { 'Z' } else { 'z' });
                run -= 25;
            }
            desc.push((if c == b'1' { b'A' } else { b'a' } + run) as char);
            run = 0;
        }
        desc
    }

    fn game_of(p: &str, rows: &[&str]) -> State {
        let p = params(p);
        let desc = desc_of(rows);
        assert_eq!(Unruly::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Unruly::new_game(&p, desc.as_bytes())
    }

    fn show(w2: usize, grid: &[u8]) -> Vec<String> {
        grid.chunks(w2)
            .map(|row| {
                row.iter()
                    .map(|&c| match c {
                        N_ONE => '1',
                        N_ZERO => '0',
                        EMPTY => '.',
                        _ => '?',
                    })
                    .collect()
            })
            .collect()
    }

    /// The solver's answer for a grid.
    fn solved(unique: bool, diff: i32, rows: &[&str]) -> (Vec<String>, i32) {
        let (w2, h2) = (rows[0].len() as i32, rows.len() as i32);
        let mut board = Board::new(w2, h2, unique, &grid_of(rows));
        let max = board.solve(diff);
        (show(w2 as usize, &board.grid), max)
    }

    fn played(state: &State, mv: &str) -> State {
        Unruly::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            _ => panic!("no move made"),
        }
    }

    // ---- The solver as the C has it, to check the quicker one against ----

    mod plain {
        use super::super::*;

        fn put(w: usize, grid: &mut [u8], sc: &mut Scratch, i: usize, colour: u8) {
            grid[i] = colour;
            let counts = sc.of(colour);
            counts.rows[i / w] += 1;
            counts.cols[i % w] += 1;
        }

        fn threes(
            w2: usize,
            h2: usize,
            grid: &mut [u8],
            sc: &mut Scratch,
            horizontal: bool,
            check: u8,
            block: u8,
        ) -> i32 {
            let (dx, dy) = if horizontal { (1, 0) } else { (0, 1) };
            let mut ret = 0;
            for y in dy..h2 - dy {
                for x in dx..w2 - dx {
                    let i1 = (y - dy) * w2 + (x - dx);
                    let i2 = y * w2 + x;
                    let i3 = (y + dy) * w2 + (x + dx);
                    if grid[i1] == check && grid[i2] == check && grid[i3] == EMPTY {
                        ret += 1;
                        put(w2, grid, sc, i3, block);
                    }
                    if grid[i1] == check && grid[i2] == EMPTY && grid[i3] == check {
                        ret += 1;
                        put(w2, grid, sc, i2, block);
                    }
                    if grid[i1] == EMPTY && grid[i2] == check && grid[i3] == check {
                        ret += 1;
                        put(w2, grid, sc, i1, block);
                    }
                }
            }
            ret
        }

        fn fill_row(
            w2: usize,
            h2: usize,
            grid: &mut [u8],
            sc: &mut Scratch,
            i: usize,
            horizontal: bool,
            fill: u8,
        ) -> i32 {
            let mut ret = 0;
            for j in 0..if horizontal { w2 } else { h2 } {
                let p = if horizontal { i * w2 + j } else { j * w2 + i };
                if grid[p] == EMPTY {
                    ret += 1;
                    put(w2, grid, sc, p, fill);
                }
            }
            ret
        }

        fn counts(sc: &Scratch, i: usize, horizontal: bool, fill: u8) -> (i32, i32) {
            let (ones, zeros) = (sc.ones.along(horizontal)[i], sc.zeros.along(horizontal)[i]);
            if fill == N_ZERO {
                (ones, zeros)
            } else {
                (zeros, ones)
            }
        }

        /// The rules that fill a line when its counts say so: with
        /// `exact`, when one square is left.
        fn by_count(
            w2: usize,
            h2: usize,
            grid: &mut [u8],
            sc: &mut Scratch,
            horizontal: bool,
            fill: u8,
            exact: bool,
        ) -> i32 {
            let target = (if horizontal { w2 } else { h2 } / 2) as i32;
            let mut ret = 0;
            for i in 0..if horizontal { h2 } else { w2 } {
                let (complete, other) = counts(sc, i, horizontal, fill);
                if complete == target && if exact { other == target - 1 } else { other < target } {
                    ret += fill_row(w2, h2, grid, sc, i, horizontal, fill);
                }
            }
            ret
        }

        fn uniques(
            w2: usize,
            h2: usize,
            grid: &mut [u8],
            sc: &mut Scratch,
            horizontal: bool,
            check: u8,
            block: u8,
        ) -> i32 {
            let (rmult, cmult) = if horizontal { (w2, 1) } else { (1, w2) };
            let (nr, nc) = if horizontal { (h2, w2) } else { (w2, h2) };
            let max = (nc / 2) as i32;
            let mut ret = 0;
            for r in 0..nr {
                if sc.of(check).along(horizontal)[r] != max {
                    continue;
                }
                for r2 in 0..nr {
                    if sc.of(check).along(horizontal)[r2] != max - 1 {
                        continue;
                    }
                    let mut nmatch = 0;
                    let mut nonmatch = usize::MAX;
                    for c in 0..nc {
                        if grid[r * rmult + c * cmult] == check {
                            if grid[r2 * rmult + c * cmult] == check {
                                nmatch += 1;
                            } else {
                                nonmatch = c;
                            }
                        }
                    }
                    if nmatch == max - 1 {
                        let i1 = r2 * rmult + nonmatch * cmult;
                        if grid[i1] == block {
                            continue;
                        }
                        assert!(grid[i1] == EMPTY);
                        put(w2, grid, sc, i1, block);
                        ret += 1;
                    }
                }
            }
            ret
        }

        fn near_complete(
            w2: usize,
            h2: usize,
            grid: &mut [u8],
            sc: &mut Scratch,
            horizontal: bool,
            fill: u8,
        ) -> i32 {
            let (w, h) = ((w2 / 2) as i32, (h2 / 2) as i32);
            let (dx, dy) = if horizontal { (1, 0) } else { (0, 1) };
            let mut ret = 0;
            for y in dy..h2 - dy {
                if horizontal {
                    let (complete, other) = counts(sc, y, true, fill);
                    if complete < w - 1 || other > w - 2 {
                        continue;
                    }
                }
                for x in dx..w2 - dx {
                    if !horizontal {
                        let (complete, other) = counts(sc, x, false, fill);
                        if complete < h - 1 || other > h - 2 {
                            continue;
                        }
                    }
                    let i = if horizontal { y } else { x };
                    let i1 = (y - dy) * w2 + (x - dx);
                    let i2 = y * w2 + x;
                    let i3 = (y + dy) * w2 + (x + dx);
                    let (g1, g2, g3) = (grid[i1], grid[i2], grid[i3]);
                    let held: &[usize] = if g1 == fill && g2 == EMPTY && g3 == EMPTY {
                        &[i2, i3]
                    } else if g1 == EMPTY && g2 == fill && g3 == EMPTY {
                        &[i1, i3]
                    } else if g1 == EMPTY && g2 == EMPTY && g3 == fill {
                        &[i1, i2]
                    } else if g1 == EMPTY && g2 == EMPTY && g3 == EMPTY {
                        &[i1, i2, i3]
                    } else {
                        continue;
                    };
                    for &sq in held {
                        grid[sq] = BOGUS;
                    }
                    ret += fill_row(w2, h2, grid, sc, i, horizontal, fill);
                    for &sq in held {
                        grid[sq] = EMPTY;
                    }
                }
            }
            ret
        }

        /// Each rule over the whole grid, from the top after every find.
        pub fn solve(w2: usize, h2: usize, unique: bool, grid: &mut [u8], diff: i32) -> i32 {
            let sc = &mut Scratch::new(w2 as i32, h2 as i32, grid);
            let mut maxdiff = -1;
            // Black then white for the threes, which look along rows
            // first; white then black for the rest, rows then columns.
            let each = |f: &mut dyn FnMut(bool, u8) -> i32| {
                f(true, N_ZERO) + f(false, N_ZERO) + f(true, N_ONE) + f(false, N_ONE)
            };
            loop {
                let done = threes(w2, h2, grid, sc, true, N_ONE, N_ZERO)
                    + threes(w2, h2, grid, sc, true, N_ZERO, N_ONE)
                    + threes(w2, h2, grid, sc, false, N_ONE, N_ZERO)
                    + threes(w2, h2, grid, sc, false, N_ZERO, N_ONE);
                if done != 0 {
                    maxdiff = maxdiff.max(DIFF_TRIVIAL);
                    continue;
                }
                if each(&mut |hor, fill| by_count(w2, h2, grid, sc, hor, fill, true)) != 0 {
                    maxdiff = maxdiff.max(DIFF_TRIVIAL);
                    continue;
                }
                if diff < DIFF_EASY {
                    break;
                }
                if each(&mut |hor, fill| by_count(w2, h2, grid, sc, hor, fill, false)) != 0 {
                    maxdiff = maxdiff.max(DIFF_EASY);
                    continue;
                }
                if unique {
                    let done = uniques(w2, h2, grid, sc, true, N_ONE, N_ZERO)
                        + uniques(w2, h2, grid, sc, true, N_ZERO, N_ONE)
                        + uniques(w2, h2, grid, sc, false, N_ONE, N_ZERO)
                        + uniques(w2, h2, grid, sc, false, N_ZERO, N_ONE);
                    if done != 0 {
                        maxdiff = maxdiff.max(DIFF_EASY);
                        continue;
                    }
                }
                if diff < DIFF_NORMAL {
                    break;
                }
                if each(&mut |hor, fill| near_complete(w2, h2, grid, sc, hor, fill)) != 0 {
                    maxdiff = maxdiff.max(DIFF_NORMAL);
                    continue;
                }
                break;
            }
            maxdiff
        }
    }

    /// The solver keeps note of where to look in place of looking
    /// everywhere. Grids filled a square at a time as the generator
    /// does, most of which go wrong, to see that it comes to the grid
    /// the C's way does at every step.
    #[test]
    fn solver_matches_the_plain_method_square_by_square() {
        for (w2, h2) in [(6, 6), (8, 6), (6, 10), (10, 10), (14, 8)] {
            for unique in [false, true] {
                for seed in 0..40 {
                    let mut rs = RandomState::new(format!("steps{w2}x{h2}{unique}{seed}").as_bytes());
                    let s = (w2 * h2) as usize;
                    let diff = rs.upto(4) as i32;
                    let mut board = Board::new(w2, h2, unique, &vec![EMPTY; s]);
                    let mut plain = vec![EMPTY; s];
                    let mut order: Vec<i32> = (0..s as i32).collect();
                    rs.shuffle(&mut order);

                    for &i in &order {
                        let i = i as usize;
                        if board.grid[i] != EMPTY {
                            continue;
                        }
                        let colour = if rs.upto(2) != 0 { N_ONE } else { N_ZERO };
                        board.put(i, colour);
                        plain[i] = colour;

                        let ours = board.solve(diff);
                        let theirs = plain::solve(w2 as usize, h2 as usize, unique, &mut plain, diff);
                        assert_eq!(
                            (show(w2 as usize, &board.grid), ours),
                            (show(w2 as usize, &plain), theirs),
                            "{w2}x{h2} unique={unique} seed {seed} diff {diff}"
                        );
                    }

                    let sc = Scratch::new(w2, h2, &plain);
                    assert_eq!(board.scratch.ones.rows, sc.ones.rows);
                    assert_eq!(board.scratch.ones.cols, sc.ones.cols);
                    assert_eq!(board.scratch.zeros.rows, sc.zeros.rows);
                    assert_eq!(board.scratch.zeros.cols, sc.zeros.cols);
                }
            }
        }
    }

    /// The same from grids part filled all at once, as when the
    /// generator tries taking a square away.
    #[test]
    fn solver_matches_the_plain_method_from_scratch() {
        for (p, seeds) in [("8x8dn", 6), ("10x8udn", 6), ("12x12de", 3), ("6x6udn", 8)] {
            for seed in 0..seeds {
                let desc = rust_desc(p, &format!("scratch{seed}"));
                let pr = params(p);
                let full = {
                    let state = Unruly::new_game(&pr, desc.as_bytes());
                    let mut board = Board::new(pr.w2, pr.h2, pr.unique, &state.grid);
                    board.solve(DIFFCOUNT);
                    board.grid
                };
                assert!(full.iter().all(|&c| c != EMPTY), "{p} {desc}");

                let mut rs = RandomState::new(format!("holes{seed}").as_bytes());
                let mut board = Board::new(pr.w2, pr.h2, pr.unique, &full);
                for _ in 0..60 {
                    let mut grid = full.clone();
                    let holes = rs.upto(grid.len() as _) as usize;
                    for _ in 0..holes {
                        let at = rs.upto(grid.len() as _) as usize;
                        grid[at] = EMPTY;
                    }
                    let diff = rs.upto(4) as i32;

                    board.reset(&grid);
                    let ours = board.solve(diff);
                    let theirs = plain::solve(pr.w2 as usize, pr.h2 as usize, pr.unique, &mut grid, diff);
                    assert_eq!(
                        (show(pr.w2 as usize, &board.grid), ours),
                        (show(pr.w2 as usize, &grid), theirs),
                        "{p} {seed}"
                    );
                }
            }
        }
    }

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [
            None,
            Some("8x8de"),
            Some("8x8dn"),
            Some("10x10de"),
            Some("10x10dn"),
            Some("14x14de"),
            Some("14x14dn"),
        ] {
            for seed in 0..4 {
                compare(c(), &unruly, p, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in [
            "6x6dt", "6x6de", "6x6dn", "6x8dn", "8x6de", "6x6udt", "6x6udn", "8x8ude", "10x8udn", "12x12udn",
            "16x12dn", "6x20dn", "14x6ude", "18x18dn",
        ] {
            for seed in 0..3 {
                compare(c(), &unruly, Some(p), &format!("other{seed}"), seed, 200, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("8x8dt", 10),
            ("8x8dn", 10),
            ("6x6udn", 10),
            ("10x10ude", 6),
            ("12x8dn", 6),
            ("14x14udn", 4),
            ("20x20dn", 2),
            ("20x16ude", 2),
            ("24x24dn", 1),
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
            "8x8dt",
            "8",
            "8x10",
            "7x8",
            "8x7",
            "4x8",
            "8x4",
            "0x0",
            "6x6",
            "6x16u",
            "6x14u",
            "16x6u",
            "14x6u",
            "8x36u",
            "8x34u",
            "46x46u",
            "48x48u",
            "60x60udn",
            "8x8dx",
            "8x8d",
            "8x8udn",
            "65536x65536",
            "8x8dn",
            "-8x8",
            "8x-8",
        ] {
            for full in [false, true] {
                let ours = Unruly::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let descs: [&[u8]; 14] = [
            b"zl",
            b"ZL",
            b"zk",
            b"zm",
            b"",
            b"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            b"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAa",
            b"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAaa",
            b"yl",
            b"z1",
            b"z l",
            b"zzzzz",
            b"z-",
            b"z\xe9",
        ];
        for desc in descs {
            let ours = Unruly::validate_desc(&params("6x6"), desc).map(|e| e.to_str().unwrap().to_string());
            assert_eq!(ours, c_validate_desc("6x6", desc), "{desc:?}");
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        let solved = ["101001", "011010", "100101", "101010", "010101", "010110"];
        let cases: [(&str, String); 8] = [
            // Nothing given at all, upper case and lower for the end.
            ("6x6", "zl".into()),
            ("6x6", "ZL".into()),
            // Solved as it stands.
            ("6x6", desc_of(&solved)),
            // One square short of solved.
            ("6x6", desc_of(&["101010", "010101", "100110", "011001", "110010", "00110."])),
            // Three in a line from the start.
            ("6x6", desc_of(&["111...", "......", "......", "......", "......", "......"])),
            // Too many of one colour in a row.
            ("6x6", desc_of(&["11.11.", "......", "......", "......", "......", "......"])),
            // Two rows the same, with and without that mattering.
            ("6x6u", desc_of(&["101010", "101010", "......", "......", "......", "......"])),
            ("6x6", desc_of(&["101010", "101010", "......", "......", "......", "......"])),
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

    // ---- The parts on their own ----

    #[test]
    fn marks_come_back_in_order() {
        let mut m = Marks::new(200, false);
        assert_eq!(m.next(0), None);
        for i in [3, 64, 65, 130, 199] {
            m.set(i);
        }
        assert!(m.has(64) && !m.has(63));
        assert_eq!(m.next(0), Some(3));
        assert_eq!(m.next(3), Some(3));
        assert_eq!(m.next(4), Some(64));
        assert_eq!(m.next(66), Some(130));
        assert_eq!(m.next(131), Some(199));
        assert_eq!(m.next(200), None);
        m.clear(64);
        assert_eq!(m.next(4), Some(65));

        let full = Marks::new(70, true);
        assert_eq!((0..70).filter(|&i| full.has(i)).count(), 70);
        assert_eq!(full.next(69), Some(69));
        assert_eq!(full.next(70), None);
        let full = Marks::new(64, true);
        assert_eq!(full.next(63), Some(63));
        assert_eq!(full.next(64), None);
    }

    #[test]
    fn params_round_trip() {
        for (text, w2, h2, unique, diff) in
            [("8x8dt", 8, 8, false, 0), ("10x14ude", 10, 14, true, 1), ("6x20dn", 6, 20, false, 2)]
        {
            let p = params(text);
            assert_eq!((p.w2, p.h2, p.unique, p.diff), (w2, h2, unique, diff));
            assert_eq!(Unruly::encode_params(&p, true), text);
            assert_eq!(Unruly::encode_params(&p, false), text.split('d').next().unwrap());
        }
        // One number is both; no difficulty leaves it as it was.
        let p = params("12");
        assert_eq!((p.w2, p.h2, p.unique, p.diff), (12, 12, false, 0));
        let mut p = params("8x8udn");
        Unruly::decode_params(&mut p, b"10x6");
        assert_eq!((p.w2, p.h2, p.unique, p.diff), (10, 6, false, 2));
        // A difficulty there is not is kept as one, to be refused.
        assert_eq!(params("8x8dq").diff, DIFFCOUNT + 1);
        assert_eq!(params("8x8d").diff, DIFFCOUNT + 1);
        assert_eq!(Unruly::encode_params(&params("8x8dq"), true), "8x8d");
    }

    #[test]
    fn presets_are_valid() {
        let mut names = Vec::new();
        let mut n = 0;
        while let Some((name, p)) = Unruly::fetch_preset(n) {
            assert_eq!(Unruly::validate_params(&p, true), None, "{name}");
            names.push(name);
            n += 1;
        }
        assert_eq!(names.len(), 7);
        assert_eq!(names[0], "8x8 Trivial");
        assert_eq!(names[6], "14x14 Normal");
        assert!(Unruly::fetch_preset(-1).is_none());
        assert_eq!(Unruly::encode_params(&Unruly::default_params(), true), "8x8dt");
    }

    #[test]
    fn bad_params_are_refused() {
        let msg = |text: &str| Unruly::validate_params(&params(text), true).map(|e| e.to_str().unwrap());
        assert_eq!(msg("7x8"), Some("Width and height must both be even"));
        assert_eq!(msg("8x9"), Some("Width and height must both be even"));
        assert_eq!(msg("4x8"), Some("Width and height must be at least 6"));
        assert_eq!(msg("8x4"), Some("Width and height must be at least 6"));
        assert_eq!(msg("65536x65536"), Some("Width times height must not be unreasonably large"));
        assert_eq!(msg("8x8dq"), Some("Unknown difficulty rating"));
        // Six squares can be filled in fourteen ways, so no more rows
        // than that can all differ.
        assert_eq!(msg("6x14u"), None);
        assert_eq!(msg("6x16u"), Some("Puzzle is too tall for unique-rows mode"));
        assert_eq!(msg("14x6u"), None);
        assert_eq!(msg("16x6u"), Some("Puzzle is too long for unique-rows mode"));
        assert_eq!(msg("6x16"), None);
        assert_eq!(msg("100x100udn"), None);
    }

    #[test]
    fn descriptions_are_read_as_written() {
        let rows = ["1.....", "..0...", "......", "......", "......", ".....1"];
        assert_eq!(desc_of(&rows), "AhZBa");
        let state = game_of("6x6", &rows);
        assert_eq!(show(6, &state.grid), rows);
        let given: Vec<usize> = (0..36).filter(|&i| state.immutable[i]).collect();
        assert_eq!(given, [0, 8, 35]);
        assert!(!state.completed && !state.cheated);

        // Runs of 25 and more.
        let state = Unruly::new_game(&params("6x6"), b"zl");
        assert!(state.grid.iter().all(|&c| c == EMPTY));
        let state = Unruly::new_game(&params("6x6"), b"zAk");
        assert_eq!(state.grid.iter().position(|&c| c != EMPTY), Some(25));
        assert_eq!(state.grid[25], N_ONE);
        let state = Unruly::new_game(&params("6x6"), b"yAk");
        assert_eq!(state.grid[24], N_ZERO);
        assert_eq!(state.grid[25], N_ONE);

        let msg = |desc: &[u8]| Unruly::validate_desc(&params("6x6"), desc).map(|e| e.to_str().unwrap());
        assert_eq!(msg(b"zl"), None);
        assert_eq!(msg(b"zk"), Some("Description too short"));
        assert_eq!(msg(b"zm"), Some("Description too long"));
        assert_eq!(msg(b"z9"), Some("Description contains invalid characters"));
    }

    #[test]
    fn generated_descriptions_run_long_gaps_together() {
        // A big easy board leaves gaps of over 25.
        let desc = rust_desc("20x20dn", "gaps");
        let state = Unruly::new_game(&params("20x20dn"), desc.as_bytes());
        let given = state.immutable.iter().filter(|&&g| g).count();
        assert_eq!(given, desc.bytes().filter(|c| !matches!(c, b'z' | b'Z')).count() - 1);
        assert!(given < 400 / 2, "{given} of 400 given");
    }

    #[test]
    fn generated_puzzles_have_the_asked_difficulty() {
        for (p, seeds) in [("8x8dt", 4), ("8x8de", 4), ("8x8dn", 4), ("10x10udn", 3), ("6x6ude", 4)] {
            for seed in 0..seeds {
                let pr = params(p);
                let desc = rust_desc(p, &format!("diff{seed}"));
                let state = Unruly::new_game(&pr, desc.as_bytes());

                // Solvable with the rules allowed, and to a valid grid.
                let mut board = Board::new(pr.w2, pr.h2, pr.unique, &state.grid);
                let used = board.solve(pr.diff);
                assert_eq!(validate_counts(pr.w2, pr.h2, &board.scratch, None), 0, "{p} {desc}");
                assert_eq!(validate_all_rows(pr.w2, pr.h2, pr.unique, &board.grid, None), 0, "{p} {desc}");
                assert!(used <= pr.diff);

                // But not with fewer.
                if pr.diff > 0 {
                    board.reset(&state.grid);
                    board.solve(pr.diff - 1);
                    assert_eq!(validate_counts(pr.w2, pr.h2, &board.scratch, None), 1, "{p} {desc}");
                }

                // And every square given is needed.
                for i in (0..state.grid.len()).filter(|&i| state.immutable[i]) {
                    let mut grid = state.grid.clone();
                    grid[i] = EMPTY;
                    board.reset(&grid);
                    board.solve(pr.diff);
                    assert_ne!(
                        validate_counts(pr.w2, pr.h2, &board.scratch, None),
                        0,
                        "{p} {desc} square {i}"
                    );
                }

                // Solve gives that grid.
                let answer = Unruly::solve(&state, &state, None).unwrap();
                assert_eq!(answer.len(), state.grid.len() + 1);
                let done = played(&state, &answer);
                assert!(done.completed && done.cheated);
                assert_eq!(done.grid, board_solution(&pr, &state.grid));
            }
        }
    }

    fn board_solution(pr: &Params, grid: &[u8]) -> Vec<u8> {
        let mut board = Board::new(pr.w2, pr.h2, pr.unique, grid);
        board.solve(DIFFCOUNT);
        board.grid
    }

    #[test]
    fn two_with_a_gap_make_the_gap_the_other_colour() {
        let rows = ["11....", "......", "0.0...", "......", "...1..", "...1.."];
        let (out, max) = solved(false, DIFF_TRIVIAL, &rows);
        // (The second row comes from the columns of the first and third.)
        assert_eq!(out, ["110...", ".01...", "010...", "...0..", "...1..", "...1.."]);
        assert_eq!(max, DIFF_TRIVIAL);
        // Nothing to find is no difficulty at all.
        assert_eq!(solved(false, DIFFCOUNT, &["......"; 6]), (vec![String::from("......"); 6], -1));
    }

    #[test]
    fn a_line_with_one_square_left_is_finished() {
        // The top row has its three blacks and two whites.
        let rows = ["1011.0", "......", "......", "......", "......", "......"];
        let (out, max) = solved(false, DIFF_TRIVIAL, &rows);
        assert_eq!(out[0], "101100");
        assert_eq!(max, DIFF_TRIVIAL);
    }

    #[test]
    fn a_line_with_all_of_one_colour_gets_the_other() {
        let rows = ["110.1.01", "........", "........", "........", "........", "........"];
        // Not at the lowest difficulty.
        assert_eq!(solved(false, DIFF_TRIVIAL, &rows).0[0], "110.1.01");
        let (out, max) = solved(false, DIFF_EASY, &rows);
        assert_eq!(out[0], "11001001");
        assert_eq!(max, DIFF_EASY);
    }

    #[test]
    fn near_complete_fills_outside_the_three() {
        // A row of twelve with five of its six blacks and three of its
        // whites. The last three squares are empty together and the
        // first is empty apart. If the last black went in the first
        // square, the last three would all be white; so it goes among
        // those, and the first square is white.
        let rows =
            [".01101101...", "............", "............", "............", "............", "............"];
        assert_eq!(solved(false, DIFF_EASY, &rows), (rows.iter().map(|&r| String::from(r)).collect(), -1));
        let (out, max) = solved(false, DIFF_NORMAL, &rows);
        assert_eq!(out[0], "001101101...");
        assert_eq!(max, DIFF_NORMAL);
    }

    #[test]
    fn matching_lines_are_told_apart() {
        // The second row has all its blacks; the first has two of its
        // three, in the same places. Its third cannot go where the
        // second's is.
        let rows = ["1.1...", "101001", "......", "......", "......", "......"];
        let without = solved(false, DIFF_NORMAL, &rows).0;
        assert_eq!(&without[0][5..], ".");
        let (with, max) = solved(true, DIFF_EASY, &rows);
        assert_eq!(&with[0][5..], "0");
        assert_eq!(max, DIFF_EASY);
        // Not at the lowest difficulty.
        assert_eq!(&solved(true, DIFF_TRIVIAL, &rows).0[0][5..], ".");
    }

    #[test]
    fn errors_are_found_and_flagged() {
        let rows = ["111000", "110100", "1.....", "1.....", "111000", "......"];
        let grid = grid_of(&rows);
        let mut flags = vec![0; 36];
        assert_eq!(validate_all_rows(6, 6, false, &grid, Some(&mut flags)), -1);
        assert_eq!(flags[0], FE_HOR_ROW_LEFT | FE_VER_ROW_TOP);
        assert_eq!(flags[1], FE_HOR_ROW_MID);
        assert_eq!(flags[2], FE_HOR_ROW_RIGHT);
        assert_eq!(flags[3], FE_HOR_ROW_LEFT);
        // The first column has five in a line: the middle ones are in
        // more than one three.
        assert_eq!(flags[6], FE_VER_ROW_MID);
        assert_eq!(flags[24], FE_VER_ROW_BOTTOM | FE_HOR_ROW_LEFT);
        assert_eq!(flags[7], 0);

        // Rows one and five are the same, which matters only if asked.
        let mut flags = vec![0; 36];
        validate_all_rows(6, 6, true, &grid, Some(&mut flags));
        assert_ne!(flags[0] & FE_ROW_MATCH, 0);
        assert_ne!(flags[29] & FE_ROW_MATCH, 0);
        assert_eq!(flags[6] & FE_ROW_MATCH, 0);
        assert_eq!(flags[0] & FE_COL_MATCH, 0);

        // Counts: the first column has five blacks of three.
        let mut over = vec![false; 24];
        assert_eq!(validate_counts(6, 6, &Scratch::new(6, 6, &grid), Some(&mut over)), -1);
        let which: Vec<usize> = (0..24).filter(|&i| over[i]).collect();
        // Ones by column come third: column 0.
        assert_eq!(which, [12]);

        // A grid with nothing wrong but not finished, and a finished one.
        let part = grid_of(&["101010", "010101", "......", "......", "......", "......"]);
        assert_eq!(validate_counts(6, 6, &Scratch::new(6, 6, &part), None), 1);
        assert_eq!(validate_all_rows(6, 6, true, &part, None), 0);
        let full = grid_of(&["101001", "011010", "100101", "101010", "010101", "010110"]);
        assert_eq!(validate_counts(6, 6, &Scratch::new(6, 6, &full), None), 0);
        assert_eq!(validate_all_rows(6, 6, true, &full, None), 0);
    }

    #[test]
    fn moves_fill_squares_and_finish_the_game() {
        let state = game_of("6x6", &["101010", "010101", "100110", "011001", "110010", "0011.."]);
        let one = played(&state, "P0,4,5");
        assert_eq!(one.grid[34], N_ZERO);
        assert!(!one.completed);
        let two = played(&one, "P1,5,5");
        assert!(two.completed && !two.cheated);
        assert_eq!(Unruly::status(&two), 1);
        assert_eq!(Unruly::status(&one), 0);

        // The wrong colour does not finish it, and taking a square out
        // again leaves a finished game finished.
        let wrong = played(&one, "P0,5,5");
        assert!(!wrong.completed);
        let emptied = played(&two, "P-,5,5");
        assert_eq!(emptied.grid[35], EMPTY);
        assert!(emptied.completed);

        // With rows that must differ, two the same do not count.
        let same = ["101010", "010101", "101010", "010101", "110010", "0011.."];
        let state = game_of("6x6", &same);
        assert!(played(&played(&state, "P0,4,5"), "P1,5,5").completed);
        let state = game_of("6x6u", &same);
        assert!(!played(&played(&state, "P0,4,5"), "P1,5,5").completed);
    }

    #[test]
    fn bad_moves_are_refused() {
        let state = game_of("6x6", &["1.....", "......", "......", "......", "......", "......"]);
        for mv in [
            "",
            "X",
            "P",
            "P1",
            "P1,1",
            "P1,1,",
            "P2,1,1",
            "Px,1,1",
            "P1,6,0",
            "P1,0,6",
            "P1,-1,0",
            // The square the puzzle came with.
            "P0,0,0",
            "P-,0,0",
            // Solutions too short or with other characters.
            "S",
            "S10101001010110011001100111001000110",
            "S1010100101011001100110011100100011.1",
        ] {
            assert!(Unruly::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?} accepted");
        }
        assert!(Unruly::execute_move(&state, b"P1,1,0").is_some());
        // As the C reads them: spaces before a number, and anything
        // after the last.
        assert_eq!(played(&state, "P0, 2, 3junk").grid[20], N_ZERO);
        let solved = played(&state, "S101010010101100110011001110010001101");
        assert!(solved.completed && solved.cheated);
        assert_eq!(show(6, &solved.grid)[5], "001101");
    }

    #[test]
    fn solve_says_what_is_wrong() {
        let msg = |p: &str, rows: &[&str]| {
            let state = game_of(p, rows);
            Unruly::solve(&state, &state, None).map_err(|e| e.to_str().unwrap())
        };
        assert_eq!(msg("6x6", &["......"; 6]), Err("No solution found."));
        assert_eq!(
            msg("6x6", &["111...", "......", "......", "......", "......", "......"]),
            Err("Puzzle is invalid.")
        );
        assert_eq!(
            msg("6x6", &["11.11.", "......", "......", "......", "......", "......"]),
            Err("Puzzle is invalid.")
        );
        let full = ["101001", "011010", "100101", "101010", "010101", "010110"];
        assert_eq!(msg("6x6", &full).unwrap(), format!("S{}", full.concat()));
    }

    #[test]
    fn clicks_and_keys_cycle_the_colours() {
        let state = game_of("6x6", &["1.....", "......", "......", "......", "......", "......"]);
        let mut ui = Unruly::new_ui(Some(&state));
        ui.cursor = false;
        let ds = DrawState {
            tilesize: 32,
            started: false,
            gridfs: vec![0; 36],
            rowfs: vec![false; 24],
            grid: vec![-1; 36],
        };
        let at = |x: i32, y: i32| (16 + 32 * x + 5, 16 + 32 * y + 20);
        let click = |state: &State, ui: &mut Ui, x: i32, y: i32, b: i32| {
            let (px, py) = at(x, y);
            Unruly::interpret_move(state, ui, Some(&ds), px, py, b)
        };

        // Left: empty, black, white, empty.
        assert_eq!(made(click(&state, &mut ui, 2, 3, ffi::LEFT_BUTTON)), "P1,2,3");
        assert_eq!((ui.cx, ui.cy), (2, 3));
        let black = played(&state, "P1,2,3");
        assert_eq!(made(click(&black, &mut ui, 2, 3, ffi::LEFT_BUTTON)), "P0,2,3");
        let white = played(&black, "P0,2,3");
        assert_eq!(made(click(&white, &mut ui, 2, 3, ffi::LEFT_BUTTON)), "P-,2,3");
        // Right: the other way round.
        assert_eq!(made(click(&state, &mut ui, 2, 3, ffi::RIGHT_BUTTON)), "P0,2,3");
        assert_eq!(made(click(&white, &mut ui, 2, 3, ffi::RIGHT_BUTTON)), "P1,2,3");
        assert_eq!(made(click(&black, &mut ui, 2, 3, ffi::RIGHT_BUTTON)), "P-,2,3");
        // Middle empties, and does nothing to an empty square.
        assert_eq!(made(click(&black, &mut ui, 2, 3, ffi::MIDDLE_BUTTON)), "P-,2,3");
        assert!(matches!(click(&state, &mut ui, 2, 3, ffi::MIDDLE_BUTTON), Move::NoEffect));

        // A given square does nothing, but a click on it hides the
        // cursor; and off the grid is not ours.
        assert!(matches!(click(&state, &mut ui, 0, 0, ffi::LEFT_BUTTON), Move::NoEffect));
        ui.cursor = true;
        assert!(matches!(click(&state, &mut ui, 0, 0, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert!(!ui.cursor);
        assert!(matches!(
            Unruly::interpret_move(&state, &mut ui, Some(&ds), 3, 40, ffi::LEFT_BUTTON),
            Move::Unused
        ));
        assert!(matches!(click(&state, &mut ui, 6, 2, ffi::LEFT_BUTTON), Move::Unused));

        // Keys act at the cursor, once it shows.
        let key = |state: &State, ui: &mut Ui, b: i32| Unruly::interpret_move(state, ui, None, 0, 0, b);
        assert!(matches!(key(&state, &mut ui, b'1' as i32), Move::Unused));
        assert!(matches!(key(&state, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate));
        assert!(ui.cursor);
        assert_eq!((ui.cx, ui.cy), (1, 0));
        assert_eq!(made(key(&state, &mut ui, b'1' as i32)), "P1,1,0");
        assert_eq!(made(key(&state, &mut ui, b'0' as i32)), "P0,1,0");
        assert_eq!(made(key(&state, &mut ui, b'2' as i32)), "P0,1,0");
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_SELECT)), "P1,1,0");
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_SELECT2)), "P0,1,0");
        assert!(matches!(key(&state, &mut ui, 8), Move::NoEffect));
        let filled = played(&state, "P1,1,0");
        assert_eq!(made(key(&filled, &mut ui, 8)), "P-,1,0");
        assert!(matches!(key(&filled, &mut ui, b'1' as i32), Move::NoEffect));
        assert!(matches!(key(&state, &mut ui, b'x' as i32), Move::Unused));

        // What the two select keys would do is shown on them.
        let label =
            |state: &State, ui: &Ui, b: i32| Unruly::current_key_label(ui, state, b).to_str().unwrap();
        assert_eq!(label(&state, &ui, ffi::CURSOR_SELECT), "Black");
        assert_eq!(label(&state, &ui, ffi::CURSOR_SELECT2), "White");
        assert_eq!(label(&filled, &ui, ffi::CURSOR_SELECT), "White");
        assert_eq!(label(&filled, &ui, ffi::CURSOR_SELECT2), "Empty");
        let white = played(&state, "P0,1,0");
        assert_eq!(label(&white, &ui, ffi::CURSOR_SELECT), "Empty");
        assert_eq!(label(&white, &ui, ffi::CURSOR_SELECT2), "Black");
        assert_eq!(label(&state, &ui, b'1' as i32), "");
        ui.cx = 0;
        assert_eq!(label(&state, &ui, ffi::CURSOR_SELECT), "");
        ui.cx = 1;
        ui.cursor = false;
        assert_eq!(label(&state, &ui, ffi::CURSOR_SELECT), "");
    }

    #[test]
    fn text_format_shows_the_grid() {
        let state = game_of("6x6", &["1.0...", "......", "......", "......", "......", ".....1"]);
        assert_eq!(
            Unruly::text_format(&state),
            "1 . 0 . . . \n. . . . . . \n. . . . . . \n. . . . . . \n. . . . . . \n. . . . . 1 \n"
        );
    }

    #[test]
    fn only_an_honest_finish_flashes() {
        let state = game_of("6x6", &["......"; 6]);
        let mut ui = Unruly::new_ui(None);
        let mut done = state.clone();
        done.completed = true;
        assert_eq!(Unruly::flash_length(&state, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Unruly::flash_length(&done, &done, 1, &mut ui), 0.0);
        let mut cheated = done.clone();
        cheated.cheated = true;
        assert_eq!(Unruly::flash_length(&state, &cheated, 1, &mut ui), 0.0);
        assert!(Unruly::changed_state(&mut ui, Some(&state), &done));
        assert!(!Unruly::changed_state(&mut ui, Some(&state), &cheated));
        assert!(!Unruly::changed_state(&mut ui, None, &done));
        assert_eq!(Unruly::compute_size(&params("10x6"), 32, None), (352, 224));
    }
}
