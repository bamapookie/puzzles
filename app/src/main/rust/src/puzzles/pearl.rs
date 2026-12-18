//! Pearl: draw a single loop through every clue, turning at the black
//! ones and going straight through the white ones (Nikoli's Masyu).
//!
//! Ported from `pearl.c` in Simon Tatham's Portable Puzzle Collection,
//! with the loop generator of `loopgen.c` as it works on the square grid
//! of `grid.c`, which is the only grid Pearl asks it for.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};
use core::fmt::Write;

const NOCLUE: u8 = 0;
const CORNER: u8 = 1;
const STRAIGHT: u8 = 2;

const R: u32 = 1;
const U: u32 = 2;
const L: u32 = 4;
const D: u32 = 8;
const DIRS: [u32; 4] = [R, U, L, D];

fn dx(d: u32) -> i32 {
    (d == R) as i32 - (d == L) as i32
}

fn dy(d: u32) -> i32 {
    (d == D) as i32 - (d == U) as i32
}

/// The opposite direction.
fn flip(d: u32) -> u32 {
    ((d << 2) | (d >> 2)) & 0xF
}

/// The next direction clockwise.
fn clockwise(d: u32) -> u32 {
    ((d << 3) | (d >> 1)) & 0xF
}

/// The next direction anticlockwise.
fn anticlockwise(d: u32) -> u32 {
    ((d << 1) | (d >> 3)) & 0xF
}

const LR: u32 = L | R;
const UD: u32 = U | D;
const LU: u32 = L | U;
const LD: u32 = L | D;
const RU: u32 = R | U;
const RD: u32 = R | D;
const BLANK: u32 = 0;

// The shapes a square can have, as bits of a set of them.
const B_LR: u16 = 1 << LR;
const B_UD: u16 = 1 << UD;
const B_LU: u16 = 1 << LU;
const B_LD: u16 = 1 << LD;
const B_RU: u16 = 1 << RU;
const B_RD: u16 = 1 << RD;
const B_BLANK: u16 = 1 << BLANK;
const B_STRAIGHTS: u16 = B_LR | B_UD;
const B_CORNERS: u16 = B_LU | B_LD | B_RU | B_RD;

const DIFF_EASY: i32 = 0;
const DIFF_TRICKY: i32 = 1;
const DIFFCOUNT: i32 = 2;
const DIFFNAMES: [&str; 2] = ["Easy", "Tricky"];
const DIFFCHARS: &[u8; 2] = b"et";

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    difficulty: i32,
    /// Make a puzzle from the first loop, whether or not it can be
    /// solved.
    nosolve: bool,
}

const PRESETS: [(i32, i32, i32); 8] = [
    (6, 6, DIFF_EASY),
    (6, 6, DIFF_TRICKY),
    (8, 8, DIFF_EASY),
    (8, 8, DIFF_TRICKY),
    (10, 10, DIFF_EASY),
    (10, 10, DIFF_TRICKY),
    (12, 8, DIFF_EASY),
    (12, 8, DIFF_TRICKY),
];
const DEFAULT_PRESET: usize = 3;

struct Shared {
    w: i32,
    h: i32,
    /// For each square, `NOCLUE`, `CORNER` or `STRAIGHT`.
    clues: Vec<u8>,
}

#[derive(Clone)]
pub struct State {
    shared: Rc<Shared>,
    /// The directions in which a line leaves each square.
    lines: Vec<u8>,
    /// The lines of each square that are in error, and `ERROR_CLUE`.
    errors: Vec<u8>,
    /// The directions marked as having no line.
    marks: Vec<u8>,
    completed: bool,
    used_solve: bool,
}

impl State {
    fn ingrid(&self, x: i32, y: i32) -> bool {
        x >= 0 && x < self.shared.w && y >= 0 && y < self.shared.h
    }
}

// ----------------------------------------------------------------------
// The solver.

/// Solves as far as it can at a level of difficulty. Returns 0 if the
/// puzzle has no solution, 1 if it was solved and 2 if the solver was
/// left unsure. `result` is filled in if it was solved, or as far as is
/// known if `partial`.
fn pearl_solve(w: i32, h: i32, clues: &[u8], result: &mut [u8], difficulty: i32, partial: bool) -> i32 {
    let (ret, workspace) = solve_workspace(w, h, clues, difficulty);
    write_result(w, h, &workspace, result, ret, partial);
    ret
}

/// The solver proper: its verdict, and what it knew at the end. (See
/// the comment inside for how that is laid out.)
fn solve_workspace(w: i32, h: i32, clues: &[u8], difficulty: i32) -> (i32, Vec<u16>) {
    let (ww, hh) = (2 * w + 1, 2 * h + 1);
    let at = |x: i32, y: i32| (y * ww + x) as usize;
    let sq = |x: i32, y: i32| ((2 * y + 1) * ww + (2 * x + 1)) as usize;

    // workspace[(2*y+1)*W+(2*x+1)] is the set of shapes the square
    // (x,y) may still have.
    //
    // workspace[(2*y)*W+(2*x+1)] says whether the edge between (x,y-1)
    // and (x,y) is connected (1), disconnected (2) or unknown (3), and
    // workspace[(2*y+1)*W+(2*x)] the same of the edge between (x-1,y)
    // and (x,y).
    //
    // At first every square may have any of the seven shapes (two
    // straights, four corners and empty) but for the clue squares, and
    // every edge is unknown but for those round the border, which are
    // disconnected.
    let mut workspace = vec![0u16; (ww * hh) as usize];
    for y in 0..h {
        for x in 0..w {
            workspace[sq(x, y)] = match clues[(y * w + x) as usize] {
                CORNER => B_CORNERS,
                STRAIGHT => B_STRAIGHTS,
                _ => B_STRAIGHTS | B_CORNERS | B_BLANK,
            };
        }
    }
    for y in 0..=h {
        for x in 0..w {
            workspace[at(2 * x + 1, 2 * y)] = if y == 0 || y == h { 2 } else { 3 };
        }
    }
    for y in 0..h {
        for x in 0..=w {
            workspace[at(2 * x, 2 * y + 1)] = if x == 0 || x == w { 2 } else { 3 };
        }
    }

    // The squares known to be joined, and how many are in each piece.
    let mut dsf = Dsf::new((w * h) as usize);
    let mut dsfsize = vec![0i32; (w * h) as usize];

    let ret;
    'solve: loop {
        let mut done_something = false;

        // Take away any shape of a square that does not agree with what
        // is known of the edges round it.
        for y in 0..h {
            for x in 0..w {
                for b in 0..0xDu32 {
                    if workspace[sq(x, y)] & (1 << b) != 0 {
                        for d in DIRS {
                            let (ex, ey) = (2 * x + 1 + dx(d), 2 * y + 1 + dy(d));
                            if workspace[at(ex, ey)] == (if b & d != 0 { 2 } else { 1 }) {
                                workspace[sq(x, y)] &= !(1 << b);
                                done_something = true;
                                break;
                            }
                        }
                    }
                }

                // Every square must have some shape left.
                if workspace[sq(x, y)] == 0 {
                    ret = 0;
                    break 'solve;
                }
            }
        }

        // Settle any unknown edge that the shapes left to one of its
        // squares make certain.
        for y in 0..h {
            for x in 0..w {
                let (mut edgeor, mut edgeand) = (0u32, 15u32);
                for b in 0..0xDu32 {
                    if workspace[sq(x, y)] & (1 << b) != 0 {
                        edgeor |= b;
                        edgeand &= b;
                    }
                }

                // A bit clear in edgeor is a disconnected edge, and one
                // set in edgeand is a connected one. Neither can be
                // both.
                if edgeand & !edgeor != 0 {
                    ret = 0;
                    break 'solve;
                }

                for d in DIRS {
                    let e = at(2 * x + 1 + dx(d), 2 * y + 1 + dy(d));
                    if edgeor & d == 0 && workspace[e] == 3 {
                        workspace[e] = 2;
                        done_something = true;
                    } else if edgeand & d != 0 && workspace[e] == 3 {
                        workspace[e] = 1;
                        done_something = true;
                    }
                }
            }
        }

        if done_something {
            continue;
        }

        // Deductions from the clues at longer range: a corner clue joins
        // two straight squares, and a straight clue joins at least one
        // corner.
        for y in 0..h {
            for x in 0..w {
                match clues[(y * w + x) as usize] {
                    CORNER => {
                        for d in DIRS {
                            let (ex, ey) = (2 * x + 1 + dx(d), 2 * y + 1 + dy(d));
                            let (fx, fy) = (ex + dx(d), ey + dy(d));
                            let kind = d | flip(d);

                            if workspace[at(ex, ey)] == 1 {
                                // A corner clue connected along an edge
                                // makes the square beyond a straight in
                                // that direction.
                                if workspace[at(fx, fy)] != 1 << kind {
                                    workspace[at(fx, fy)] = 1 << kind;
                                    done_something = true;
                                }
                            } else if workspace[at(ex, ey)] == 3 {
                                // And one with a square beyond an
                                // unknown edge that cannot be such a
                                // straight is not connected to it.
                                if workspace[at(fx, fy)] & (1 << kind) == 0 {
                                    workspace[at(ex, ey)] = 2;
                                    done_something = true;
                                }
                            }
                        }
                    }
                    STRAIGHT => {
                        // A straight clue between two squares neither of
                        // which can be a corner joined to it cannot
                        // point that way.
                        for d in [R, U] {
                            let f = at(2 * x + 1 + 2 * dx(d), 2 * y + 1 + 2 * dy(d));
                            let g = at(2 * x + 1 - 2 * dx(d), 2 * y + 1 - 2 * dy(d));
                            let kind = d | flip(d);

                            if workspace[sq(x, y)] & (1 << kind) == 0 {
                                continue;
                            }

                            let fd = flip(d);
                            if workspace[f] & ((1 << (fd | anticlockwise(d))) | (1 << (fd | clockwise(d))))
                                == 0
                                && workspace[g] & ((1 << (d | anticlockwise(d))) | (1 << (d | clockwise(d))))
                                    == 0
                            {
                                workspace[sq(x, y)] &= !(1 << kind);
                                done_something = true;
                            }
                        }

                        // A straight clue of known direction joined on
                        // one side to a known straight has a corner on
                        // the other.
                        for d in DIRS {
                            let kind = d | flip(d);
                            if workspace[sq(x, y)] != 1 << kind {
                                continue;
                            }
                            let f = at(2 * x + 1 + 2 * dx(d), 2 * y + 1 + 2 * dy(d));
                            let g = at(2 * x + 1 - 2 * dx(d), 2 * y + 1 - 2 * dy(d));

                            if workspace[f] & !B_STRAIGHTS == 0 && workspace[g] & !B_CORNERS != 0 {
                                workspace[g] &= B_CORNERS;
                                done_something = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        if done_something {
            continue;
        }

        // Now look for loops made too soon.
        dsf.reinit();
        dsfsize.fill(1);

        // Go through the edges and join up the squares they connect,
        // keeping count of the squares in each piece and of the squares
        // known not to be blank.
        //
        // If a loop is already there, every square not on it is blank
        // (and it is a contradiction if one cannot be), and the puzzle
        // is solved.
        let mut nonblanks = 0;
        let mut loopclass: Option<usize> = None;
        for y in 1..hh - 1 {
            for x in 1..ww - 1 {
                if (y ^ x) & 1 != 0 {
                    // An edge: these are the squares it joins.
                    let ac = (((y - 1) / 2) * w + (x - 1) / 2) as usize;
                    let bc = ((y / 2) * w + x / 2) as usize;

                    if workspace[at(x, y)] == 1 {
                        let ae = dsf.canonify(ac);
                        let be = dsf.canonify(bc);

                        if ae == be {
                            // A loop; and a second one is fatal.
                            if loopclass.is_some() {
                                ret = 0;
                                break 'solve;
                            }
                            loopclass = Some(ae);
                        } else {
                            let size = dsfsize[ae] + dsfsize[be];
                            dsf.merge(ac, bc);
                            let ae = dsf.canonify(ac);
                            dsfsize[ae] = size;
                        }
                    }
                } else if (y & x) & 1 != 0 {
                    // A square: count it if it cannot be blank.
                    if workspace[at(x, y)] & B_BLANK == 0 {
                        nonblanks += 1;
                    }
                }
            }
        }

        if let Some(loopclass) = loopclass {
            for y in 0..h {
                for x in 0..w {
                    if dsf.canonify((y * w + x) as usize) != loopclass {
                        if workspace[sq(x, y)] & B_BLANK != 0 {
                            workspace[sq(x, y)] = B_BLANK;
                        } else {
                            // Not on the loop, and not blank.
                            ret = 0;
                            break 'solve;
                        }
                    }
                }
            }
            ret = 1;
            break;
        }

        // What follows counts as Tricky.
        if difficulty != DIFF_EASY {
            // Mark as disconnected any edge that would close a loop
            // short of all the squares known not to be blank, and take
            // away any shape of a square that would do the same.
            for y in 1..hh - 1 {
                for x in 1..ww - 1 {
                    if (y ^ x) & 1 != 0 {
                        let ac = (((y - 1) / 2) * w + (x - 1) / 2) as usize;
                        let bc = ((y / 2) * w + x / 2) as usize;

                        // An unknown edge between two squares of one
                        // piece smaller than `nonblanks`.
                        if workspace[at(x, y)] == 3 {
                            let ae = dsf.canonify(ac);
                            let be = dsf.canonify(bc);
                            if ae == be && dsfsize[ae] < nonblanks {
                                workspace[at(x, y)] = 2;
                                done_something = true;
                            }
                        }
                    } else if (y & x) & 1 != 0 {
                        // A square: try each shape it may have that is
                        // not blank. (The square may be part of the
                        // piece it would join already.)
                        let ae = dsf.canonify(((y / 2) * w + x / 2) as usize);

                        for b in 2..0xDu32 {
                            if workspace[at(x, y)] & (1 << b) == 0 {
                                continue;
                            }
                            // The pieces of the two squares this shape
                            // would join.
                            let mut e: i64 = -1;
                            let mut connections = 0;
                            for d in DIRS {
                                if b & d == 0 {
                                    continue;
                                }
                                let (xx, yy) = (x / 2 + dx(d), y / 2 + dy(d));
                                if xx < 0 || xx >= w || yy < 0 || yy >= h {
                                    // (A shape that leaves the grid is
                                    // gone before this is reached.)
                                    e = -2;
                                    continue;
                                }
                                let ee = dsf.canonify((yy * w + xx) as usize) as i64;
                                if e == -1 {
                                    e = ee;
                                } else if e != ee {
                                    e = -2;
                                }
                                if workspace[at(x + dx(d), y + dy(d))] == 1 {
                                    connections += 1;
                                }
                            }

                            if e >= 0 && connections < 2 {
                                // This shape would make a loop of that
                                // piece: is it too small a one?
                                let mut loopsize = dsfsize[e as usize];
                                if e as usize != ae {
                                    loopsize += 1; // the square itself
                                }
                                if loopsize < nonblanks {
                                    workspace[at(x, y)] &= !(1 << b);
                                    done_something = true;
                                }
                            }
                        }
                    }
                }
            }
        }

        if done_something {
            continue;
        }

        // Nothing more can be done: the puzzle is ambiguous, as far as
        // this solver can tell.
        ret = 2;
        break;
    }

    (ret, workspace)
}

/// Writes out what a solver knew at the end, if it solved the puzzle
/// or the caller wants what there is.
fn write_result(w: i32, h: i32, workspace: &[u16], result: &mut [u8], ret: i32, partial: bool) {
    let ww = 2 * w + 1;
    let sq = |x: i32, y: i32| ((2 * y + 1) * ww + (2 * x + 1)) as usize;

    // If the puzzle is solved every square has one shape left. Write
    // those out, or whichever squares do have one.
    if ret == 1 || partial {
        for y in 0..h {
            for x in 0..w {
                let shape = (0..0xDu32).find(|&b| workspace[sq(x, y)] == 1 << b);
                if let Some(b) = shape {
                    result[(y * w + x) as usize] = b as u8;
                }
                debug_assert!(ret != 1 || shape.is_some());
            }
        }

        // The puzzle may be inconsistent, but what is handed back must
        // not be: no square may be joined to a neighbour that is not
        // joined back to it, as can happen when an impossible puzzle
        // is given up part of the way through.
        for y in 0..h {
            for x in 0..w {
                for d in DIRS {
                    let (nx, ny) = (x + dx(d), y + dy(d));
                    let rlink = if 0 <= nx && nx < w && 0 <= ny && ny < h {
                        result[(ny * w + nx) as usize] as u32 & flip(d)
                    } else {
                        0 // squares off the board do not join back
                    };
                    if rlink == 0 {
                        result[(y * w + x) as usize] &= !(d as u8);
                    }
                }
            }
        }
    }
}

// The solver above goes over the whole board for every step it takes,
// which is too slow for the generator's use of it: once for every loop
// tried and once more for every clue it thinks of taking away. `Fast`
// makes the same deductions and comes to the same answer, but looks
// again only at what has changed. It is for puzzles that have a
// solution, as the generator's do: every deduction is then a true fact
// about that solution, so the order they are made in does not matter.
//
// The solver proper works in rounds. It applies the rules that look
// at one square and its neighbours until they find nothing more; then
// it looks for a finished loop; then (above Easy) it rules out, all at
// once, everything that would close a loop too soon as things stand;
// and so on round. `Fast` keeps to those rounds, but:
//
//  - the local rules are run from a list of the squares that something
//    has changed at or beside;
//  - the pieces of loop are followed as each edge is settled, not
//    worked out again each round. Once the local rules have nothing
//    more to say, a piece is a path, and a square in the middle of one
//    has no edge left unknown; so the only things that can close a
//    loop are an edge between the two ends of a path, and a square
//    beside both ends that joins them. All that needs keeping is, for
//    each end of a path, the other end and the length.

const NONE: u32 = u32::MAX;

struct Fast {
    w: i32,
    h: i32,
    ww: i32,
    /// Laid out as the solver's workspace is.
    ws: Vec<u16>,
    clues: Vec<u8>,
    /// Where each square is in `ws`, and the squares beside it in the
    /// order of `DIRS` (`NONE` off the grid).
    pos: Vec<u32>,
    nbr: Vec<[u32; 4]>,
    /// For a square at the end of a piece (or on its own), the other
    /// end, and the number of squares in the piece.
    other: Vec<u32>,
    len: Vec<u32>,
    queue: Vec<u32>,
    queued: Vec<bool>,
    /// The squares known not to be blank.
    nonblanks: i32,
    /// A square on the loop, once one is closed.
    looped: Option<usize>,
    impossible: bool,
    /// The ends of pieces that have been joined up since they were
    /// last looked at for loops closed too soon, and of those that
    /// were long enough to close then.
    pairs: Vec<(u32, u32)>,
    later: Vec<(u32, u32)>,
}

impl Fast {
    fn new(w: i32, h: i32) -> Fast {
        let wh = (w * h) as usize;
        let ww = 2 * w + 1;
        let mut pos = Vec::with_capacity(wh);
        let mut nbr = Vec::with_capacity(wh);
        for y in 0..h {
            for x in 0..w {
                pos.push(((2 * y + 1) * ww + 2 * x + 1) as u32);
                nbr.push(DIRS.map(|d| {
                    let (nx, ny) = (x + dx(d), y + dy(d));
                    if nx >= 0 && nx < w && ny >= 0 && ny < h {
                        (ny * w + nx) as u32
                    } else {
                        NONE
                    }
                }));
            }
        }
        Fast {
            w,
            h,
            ww: 2 * w + 1,
            ws: vec![0; ((2 * w + 1) * (2 * h + 1)) as usize],
            clues: vec![NOCLUE; wh],
            pos,
            nbr,
            other: vec![0; wh],
            len: vec![1; wh],
            queue: Vec::with_capacity(wh),
            queued: vec![false; wh],
            nonblanks: 0,
            looped: None,
            impossible: false,
            pairs: Vec::new(),
            later: Vec::new(),
        }
    }

    /// Where a square is in `ws`.
    fn sq(&self, s: usize) -> usize {
        self.pos[s] as usize
    }

    /// How far it is in `ws` from a square to its edge in a direction.
    fn step(&self, d: u32) -> isize {
        (dy(d) * self.ww + dx(d)) as isize
    }

    /// The square beyond an edge of a square, if it is on the grid.
    fn beside(&self, s: usize, d: u32) -> Option<usize> {
        let n = self.nbr[s][d.trailing_zeros() as usize];
        (n != NONE).then_some(n as usize)
    }

    fn touch(&mut self, s: usize) {
        if !self.queued[s] {
            self.queued[s] = true;
            self.queue.push(s as u32);
        }
    }

    /// Starts again on a puzzle.
    fn load(&mut self, clues: &[u8]) {
        let (w, h, ww) = (self.w, self.h, self.ww);
        self.clues.copy_from_slice(clues);
        self.ws.fill(0);
        self.nonblanks = 0;
        for s in 0..clues.len() {
            let i = self.sq(s);
            self.ws[i] = match clues[s] {
                CORNER => B_CORNERS,
                STRAIGHT => B_STRAIGHTS,
                _ => B_STRAIGHTS | B_CORNERS | B_BLANK,
            };
            self.nonblanks += (clues[s] != NOCLUE) as i32;
            self.other[s] = s as u32;
            self.len[s] = 1;
        }
        for y in 0..=h {
            for x in 0..w {
                self.ws[(2 * y * ww + 2 * x + 1) as usize] = if y == 0 || y == h { 2 } else { 3 };
            }
        }
        for y in 0..h {
            for x in 0..=w {
                self.ws[((2 * y + 1) * ww + 2 * x) as usize] = if x == 0 || x == w { 2 } else { 3 };
            }
        }
        self.queue.clear();
        for s in (0..clues.len()).rev() {
            self.queued[s] = true;
            self.queue.push(s as u32);
        }
        self.looped = None;
        self.impossible = false;
        self.pairs.clear();
        self.later.clear();
    }

    /// Changes the shapes a square may have.
    fn set_shapes(&mut self, s: usize, shapes: u16) {
        if self.narrow(s, shapes) {
            self.touch(s);
        }
    }

    /// The same, for a square that is being looked at as it is. Says
    /// whether anything changed.
    fn narrow(&mut self, s: usize, shapes: u16) -> bool {
        let i = self.sq(s);
        let old = self.ws[i];
        if shapes == old {
            return false;
        }
        if old & B_BLANK != 0 && shapes & B_BLANK == 0 {
            self.nonblanks += 1;
        }
        self.ws[i] = shapes;
        if shapes == 0 {
            self.impossible = true;
        }
        // Only the rules for clues look at the shapes of other squares.
        for n in self.nbr[s] {
            if n != NONE && self.clues[n as usize] != NOCLUE {
                self.touch(n as usize);
            }
        }
        true
    }

    /// Settles the unknown edge of a square in a direction: 1 for
    /// connected, 2 for not.
    fn set_edge(&mut self, s: usize, d: u32, value: u16) {
        self.touch(s);
        self.settle(s, d, value);
    }

    /// The same, where the shapes of the square already agree.
    fn settle(&mut self, s: usize, d: u32, value: u16) {
        let e = (self.sq(s) as isize + self.step(d)) as usize;
        debug_assert!(self.ws[e] == 3);
        self.ws[e] = value;
        if let Some(n) = self.beside(s, d) {
            self.touch(n);
            if value == 1 {
                self.join(s, n);
            }
        }
    }

    /// Two squares are connected: makes their pieces one.
    ///
    /// (If either square is in the middle of a piece, what is kept goes
    /// wrong; but then it has three edges, and the local rules find
    /// that out before anything here is used.)
    fn join(&mut self, a: usize, b: usize) {
        let (far_a, far_b) = (self.other[a] as usize, self.other[b] as usize);
        if far_a == b {
            // A loop: and a second one is a contradiction.
            if self.looped.is_some() {
                self.impossible = true;
            }
            self.looped = Some(a);
            return;
        }
        let len = self.len[a] + self.len[b];
        self.other[far_a] = far_b as u32;
        self.other[far_b] = far_a as u32;
        self.len[far_a] = len;
        self.len[far_b] = len;
        self.pairs.push((far_a as u32, far_b as u32));
    }

    /// The rules that look at one square and its neighbours.
    fn local(&mut self, s: usize) {
        let i = self.sq(s);
        let edge = |f: &Fast, d: u32| f.ws[(i as isize + f.step(d)) as usize];

        // Take away the shapes that do not agree with the edges.
        let (mut on, mut off) = (0u32, 0u32);
        for d in DIRS {
            match edge(self, d) {
                1 => on |= d,
                2 => off |= d,
                _ => {}
            }
        }
        let mut shapes = self.ws[i];
        for b in [LR, UD, LU, LD, RU, RD, BLANK] {
            if b & off != 0 || on & !b != 0 {
                shapes &= !(1 << b);
            }
        }
        self.narrow(s, shapes);
        if self.impossible {
            return;
        }

        // Settle the edges the shapes left make certain.
        let (mut edgeor, mut edgeand) = (0u32, 15u32);
        for b in [LR, UD, LU, LD, RU, RD, BLANK] {
            if shapes & (1 << b) != 0 {
                edgeor |= b;
                edgeand &= b;
            }
        }
        for d in DIRS {
            if edge(self, d) == 3 {
                if edgeor & d == 0 {
                    self.settle(s, d, 2);
                } else if edgeand & d != 0 {
                    self.settle(s, d, 1);
                }
            }
        }

        match self.clues[s] {
            CORNER => {
                for d in DIRS {
                    let Some(n) = self.beside(s, d) else { continue };
                    let kind = 1u16 << (d | flip(d));
                    let beyond = self.ws[self.sq(n)];
                    match edge(self, d) {
                        // Connected: the square beyond is a straight.
                        1 => self.set_shapes(n, beyond & kind),
                        // One that cannot be is not connected.
                        3 if beyond & kind == 0 => self.set_edge(s, d, 2),
                        _ => {}
                    }
                }
            }
            STRAIGHT => {
                // No turn to be had at either end of a direction: it
                // does not point that way.
                for d in [R, U] {
                    let kind = 1u16 << (d | flip(d));
                    if self.ws[i] & kind == 0 {
                        continue;
                    }
                    let (Some(f), Some(g)) = (self.beside(s, d), self.beside(s, flip(d))) else { continue };
                    let fd = flip(d);
                    let f_turns = (1u16 << (fd | anticlockwise(d))) | (1 << (fd | clockwise(d)));
                    let g_turns = (1u16 << (d | anticlockwise(d))) | (1 << (d | clockwise(d)));
                    if self.ws[self.sq(f)] & f_turns == 0 && self.ws[self.sq(g)] & g_turns == 0 {
                        let left = self.ws[i] & !kind;
                        self.set_shapes(s, left);
                    }
                }
                // Of known direction, with a straight at one end: a
                // turn at the other.
                for d in DIRS {
                    if self.ws[i] != 1 << (d | flip(d)) {
                        continue;
                    }
                    let (Some(f), Some(g)) = (self.beside(s, d), self.beside(s, flip(d))) else { continue };
                    if self.ws[self.sq(f)] & !B_STRAIGHTS == 0 {
                        let turns = self.ws[self.sq(g)] & B_CORNERS;
                        self.set_shapes(g, turns);
                    }
                }
            }
            _ => {}
        }
    }

    /// Solves at a level of difficulty: 0 if there is no solution, 1
    /// if it is solved, 2 if the solver is left unsure.
    fn run(&mut self, difficulty: i32) -> i32 {
        loop {
            while let Some(s) = self.queue.pop() {
                self.queued[s as usize] = false;
                self.local(s as usize);
                if self.impossible {
                    return 0;
                }
            }

            if let Some(on) = self.looped {
                // The loop is closed: everything else is blank.
                let mut on_loop = vec![false; self.clues.len()];
                let (mut s, mut from) = (on, 0);
                loop {
                    on_loop[s] = true;
                    let i = self.pos[s] as isize;
                    let Some(d) =
                        DIRS.into_iter().find(|&d| d != from && self.ws[(i + self.step(d)) as usize] == 1)
                    else {
                        return 0;
                    };
                    let Some(n) = self.beside(s, d) else { return 0 };
                    from = flip(d);
                    s = n;
                    if s == on {
                        break;
                    }
                }
                for s in 0..self.clues.len() {
                    if !on_loop[s] {
                        let i = self.sq(s);
                        if self.ws[i] & B_BLANK == 0 {
                            return 0;
                        }
                        self.ws[i] = B_BLANK;
                    }
                }
                return 1;
            }

            if difficulty == DIFF_EASY {
                return 2;
            }

            // Rule out what would close a loop short of all the squares
            // known not to be blank.
            let mut done_something = false;
            let mut pairs = core::mem::take(&mut self.pairs);
            pairs.append(&mut self.later);
            for &(p, q) in &pairs {
                let (p, q) = (p as usize, q as usize);
                if self.other[p] as usize != q || self.other[q] as usize != p {
                    // No longer the ends of one piece.
                    continue;
                }
                let len = self.len[p] as i32;
                let mut keep = false;
                for d in DIRS {
                    let Some(n) = self.beside(p, d) else { continue };
                    let e = (self.sq(p) as isize + self.step(d)) as usize;
                    if n == q {
                        // An unknown edge between the two ends.
                        if self.ws[e] == 3 {
                            if len < self.nonblanks {
                                self.ws[e] = 2;
                                self.touch(p);
                                self.touch(q);
                                done_something = true;
                            } else {
                                keep = true;
                            }
                        }
                        continue;
                    }
                    // A square beside both ends, and the shape of it
                    // that joins them.
                    for d2 in DIRS {
                        if self.beside(n, d2) != Some(q) {
                            continue;
                        }
                        let b = flip(d) | d2;
                        let i = self.sq(n);
                        if self.ws[i] & (1 << b) == 0 {
                            continue;
                        }
                        let e2 = (i as isize + self.step(d2)) as usize;
                        if self.ws[e] == 1 && self.ws[e2] == 1 {
                            continue;
                        }
                        if len + 1 < self.nonblanks {
                            let left = self.ws[i] & !(1 << b);
                            self.set_shapes(n, left);
                            done_something = true;
                        } else {
                            keep = true;
                        }
                    }
                }
                if keep {
                    self.later.push((p as u32, q as u32));
                }
            }
            pairs.clear();
            self.pairs = pairs;

            if self.impossible {
                return 0;
            }
            if !done_something {
                return 2;
            }
        }
    }
}

// ----------------------------------------------------------------------
// The loop generator.
//
// The C uses the loop generator it shares with Loopy, on a grid of
// squares one fewer each way than the puzzle: the loop runs along the
// edges of that grid, and its corners are the squares of the puzzle.
// The faces of the grid are coloured white or black one at a time,
// white growing from a face picked at random and black from the
// outside, so that each colour stays in one piece with no holes; the
// loop is the boundary between the two.
//
// Pearl gives the generator a preference: of the faces it could colour
// next, take the one that leaves the most corners with a straight on
// either side (places for a black clue), counted along the boundaries
// of both colours. Loops made that way are more often ones that can be
// solved from their clues.

const FACE_WHITE: u8 = 0;
const FACE_GREY: u8 = 1;
const FACE_BLACK: u8 = 2;

struct Faces {
    fw: i32,
    fh: i32,
    board: Vec<u8>,
}

impl Faces {
    /// The colour of a face. Everything outside the grid is black.
    fn colour(&self, x: i32, y: i32) -> u8 {
        if x < 0 || x >= self.fw || y < 0 || y >= self.fh {
            FACE_BLACK
        } else {
            self.board[(y * self.fw + x) as usize]
        }
    }

    /// Whether a face may be given a colour: it must be next to a face
    /// of that colour, and on the way round its eight neighbours the
    /// colour must begin once and end once. (Never, and it would start
    /// an island; more than once, and it would close a ring round
    /// something or meet its own colour at a corner.)
    fn can_colour(&self, face: usize, colour: u8) -> bool {
        let (x, y) = (face as i32 % self.fw, face as i32 / self.fw);
        if self.neighbours(face, colour) == 0 {
            return false;
        }
        const RING: [(i32, i32); 8] = [(-1, -1), (0, -1), (1, -1), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0)];
        let mut transitions = 0;
        let mut last = self.colour(x - 1, y) == colour;
        for (ox, oy) in RING {
            let s = self.colour(x + ox, y + oy) == colour;
            transitions += (s != last) as i32;
            last = s;
        }
        transitions == 2
    }

    /// How many of the four faces beside a face have a colour.
    fn neighbours(&self, face: usize, colour: u8) -> i32 {
        let (x, y) = (face as i32 % self.fw, face as i32 / self.fw);
        [(1, 0), (0, -1), (-1, 0), (0, 1)]
            .iter()
            .filter(|&&(ox, oy)| self.colour(x + ox, y + oy) == colour)
            .count() as i32
    }

    /// The directions in which the boundary of a colour leaves a corner
    /// of the grid: corner (x, y) is the top left of face (x, y).
    fn vertex(&self, colour: u8, x: i32, y: i32) -> u32 {
        let tl = self.colour(x - 1, y - 1) == colour;
        let tr = self.colour(x, y - 1) == colour;
        let bl = self.colour(x - 1, y) == colour;
        let br = self.colour(x, y) == colour;
        (if tl != tr { U } else { 0 })
            | (if bl != br { D } else { 0 })
            | (if tl != bl { L } else { 0 })
            | (if tr != br { R } else { 0 })
    }

    /// Whether the boundary of a colour turns at a corner of the grid
    /// and runs straight through the corners either side of it.
    fn black_clue(&self, colour: u8, x: i32, y: i32) -> bool {
        let turns = |t: u32| t != 0 && t != LR && t != UD;
        let t = self.vertex(colour, x, y);
        turns(t) && DIRS.iter().all(|&d| t & d == 0 || !turns(self.vertex(colour, x + dx(d), y + dy(d))))
    }

    /// The number of such places near a face: all those that the
    /// colour of the face has any bearing on.
    fn local_score(&self, face: usize) -> i32 {
        let (fx, fy) = (face as i32 % self.fw, face as i32 / self.fw);
        let mut score = 0;
        for colour in [FACE_WHITE, FACE_BLACK] {
            for y in (fy - 1).max(0)..=(fy + 2).min(self.fh) {
                for x in (fx - 1).max(0)..=(fx + 2).min(self.fw) {
                    score += self.black_clue(colour, x, y) as i32;
                }
            }
        }
        score
    }
}

/// `generate_loop` of `loopgen.c`, with Pearl's preference: colours
/// every face of a grid white or black.
///
/// The C asks the preference for a score of the whole board with each
/// candidate face coloured, which it keeps up to date as faces change.
/// Only the differences between the scores matter, and a face changes
/// the score only near itself, so here each candidate has the change it
/// would make worked out from its surroundings, and kept until a face
/// near it is coloured.
fn generate_loop(fw: i32, fh: i32, rs: &mut RandomState) -> Vec<u8> {
    let n = (fw * fh) as usize;
    let mut g = Faces { fw, fh, board: vec![FACE_GREY; n] };

    // Each face has a random number that stays with it, to put the
    // faces of equal score in a random order that does not change.
    // (A C `unsigned long`, which is 32 bits on some of the app's
    // processors and 64 on others.)
    #[allow(clippy::unnecessary_cast)]
    let random: Vec<u64> = (0..n).map(|_| rs.bits(31) as u64).collect();

    // One face, picked at random, is white, and the outside is black:
    // the two colours grow from those.
    let first = rs.upto(n as c_ulong) as usize;
    g.board[first] = FACE_WHITE;

    // The faces that can be coloured white (0) and black (1), sorted by
    // score, where a face with fewer neighbours of the colour scores
    // higher: that favours growth into the grey and a loop with more
    // turns. The lists hold only grey faces.
    const COLOURS: [u8; 2] = [FACE_WHITE, FACE_BLACK];
    let mut score = [vec![0i32; n], vec![0i32; n]];
    let mut listed = [vec![false; n], vec![false; n]];
    let mut lists: [BTreeSet<(i32, u64, usize)>; 2] = [BTreeSet::new(), BTreeSet::new()];
    // What colouring a face would add to Pearl's score, where known.
    let mut gain: [Vec<Option<i32>>; 2] = [vec![None; n], vec![None; n]];

    let refresh = |g: &Faces,
                   i: usize,
                   score: &mut [Vec<i32>; 2],
                   listed: &mut [Vec<bool>; 2],
                   lists: &mut [BTreeSet<(i32, u64, usize)>; 2]| {
        for c in 0..2 {
            if listed[c][i] {
                lists[c].remove(&(-score[c][i], random[i], i));
                listed[c][i] = false;
            }
            if g.can_colour(i, COLOURS[c]) {
                score[c][i] = -g.neighbours(i, COLOURS[c]);
                lists[c].insert((-score[c][i], random[i], i));
                listed[c][i] = true;
            }
        }
    };

    for i in 0..n {
        if g.board[i] == FACE_GREY {
            refresh(&g, i, &mut score, &mut listed, &mut lists);
        }
    }

    // Colour faces one at a time until none can be.
    loop {
        if lists[0].is_empty() && lists[1].is_empty() {
            break;
        }
        assert!(!lists[0].is_empty() && !lists[1].is_empty());

        // Pick a colour, and of the faces that can take it the one the
        // preference likes best, the first in the list among equals.
        let c = if rs.upto(2) != 0 { 0 } else { 1 };
        let mut best: Option<(usize, i32)> = None;
        for &(_, _, k) in lists[c].iter() {
            let value = match gain[c][k] {
                Some(value) => value,
                None => {
                    let before = g.local_score(k);
                    g.board[k] = COLOURS[c];
                    let value = g.local_score(k) - before;
                    g.board[k] = FACE_GREY;
                    gain[c][k] = Some(value);
                    value
                }
            };
            if best.is_none_or(|(_, most)| value > most) {
                best = Some((k, value));
            }
        }
        let (i, _) = best.expect("a face to colour");
        g.board[i] = COLOURS[c];

        for c in 0..2 {
            if listed[c][i] {
                lists[c].remove(&(-score[c][i], random[i], i));
                listed[c][i] = false;
            }
        }

        // The faces touching this one, at a side or a corner, may have
        // changed in whether they can be coloured and in their scores;
        // and those a little further off in what they would add.
        let (x, y) = (i as i32 % fw, i as i32 / fw);
        for ny in (y - 3).max(0)..=(y + 3).min(fh - 1) {
            for nx in (x - 3).max(0)..=(x + 3).min(fw - 1) {
                let j = (ny * fw + nx) as usize;
                gain[0][j] = None;
                gain[1][j] = None;
                if (nx - x).abs() <= 1 && (ny - y).abs() <= 1 && j != i && g.board[j] == FACE_GREY {
                    refresh(&g, j, &mut score, &mut listed, &mut lists);
                }
            }
        }
    }

    // That can leave large clumps of one colour, and a dull loop. So go
    // through the faces in a random order and flip any that can be
    // flipped and has just one neighbour of the other colour, which
    // grows tendrils into the clumps, and repeat until there are none
    // (each flip lengthens the loop, so it ends). A loop as long as it
    // can be made that way would give things away to the player, so one
    // more pass flips a tenth of what can be flipped at random.
    let mut face_list: Vec<usize> = (0..n).collect();
    rs.shuffle(&mut face_list);
    let mut do_random_pass = false;
    loop {
        let mut flipped = false;
        for &j in &face_list {
            let opp = if g.board[j] == FACE_WHITE { FACE_BLACK } else { FACE_WHITE };
            if g.can_colour(j, opp) {
                if do_random_pass {
                    if rs.upto(10) == 0 {
                        g.board[j] = opp;
                    }
                } else if g.neighbours(j, opp) == 1 {
                    g.board[j] = opp;
                    flipped = true;
                }
            }
        }
        if do_random_pass {
            break;
        }
        if !flipped {
            do_random_pass = true;
        }
    }

    g.board
}

/// A random loop on the squares of the puzzle: for each square the
/// directions in which the loop leaves it.
fn pearl_loopgen(w: i32, h: i32, rs: &mut RandomState) -> Vec<u8> {
    let g = Faces { fw: w - 1, fh: h - 1, board: generate_loop(w - 1, h - 1, rs) };
    let mut lines = vec![0u8; (w * h) as usize];
    // The corners of the faces are the squares of the puzzle, and the
    // loop is the boundary of the white faces.
    for y in 0..h {
        for x in 0..w {
            lines[(y * w + x) as usize] = g.vertex(FACE_WHITE, x, y) as u8;
        }
    }
    lines
}

/// Every clue a loop allows: a white one wherever it runs straight with
/// a turn next door, and a black one wherever it turns with a straight
/// on both sides.
fn maximal_clues(w: i32, h: i32, grid: &[u8]) -> Vec<u8> {
    let mut clues = vec![NOCLUE; (w * h) as usize];
    for y in 0..h {
        for x in 0..w {
            let kind = grid[(y * w + x) as usize] as u32;
            let shape = |d: u32| 1u16 << grid[((y + dy(d)) * w + x + dx(d)) as usize];
            let mut joined = DIRS.iter().filter(|&&d| kind & d != 0);
            if B_STRAIGHTS & (1 << kind) != 0 {
                if joined.any(|&d| B_CORNERS & shape(d) != 0) {
                    clues[(y * w + x) as usize] = STRAIGHT;
                }
            } else if B_CORNERS & (1 << kind) != 0 && joined.all(|&d| B_STRAIGHTS & shape(d) != 0) {
                clues[(y * w + x) as usize] = CORNER;
            }
        }
    }
    clues
}

/// Takes clues away in a random order, as long as the puzzle can
/// still be solved.
///
/// (The C means to try whichever kind of clue there is more of first,
/// to make up for the white ones outnumbering the black. But its list
/// of black clues is a second list of the white ones, and it reads
/// both from the first: so the white clues are tried, then tried again,
/// and no black clue is ever taken away. See `docs/UPSTREAM_BUGS.md`.)
fn remove_clues(w: i32, h: i32, clues: &mut [u8], diff: i32, again: bool, rs: &mut RandomState) {
    let mut fast = Fast::new(w, h);
    let mut straights: Vec<usize> = (0..clues.len()).filter(|&i| clues[i] == STRAIGHT).collect();
    let mut corners = straights.clone();
    let mut nstraightpos = straights.len();
    let mut ncornerpos = corners.len();
    let (nstraights, ncorners) = (nstraightpos, ncornerpos);

    rs.shuffle(&mut straights);
    rs.shuffle(&mut corners);
    while nstraightpos > 0 || ncornerpos > 0 {
        let cluepos = if nstraightpos > 0 && (ncornerpos == 0 || nstraights >= ncorners) {
            nstraightpos -= 1;
            straights[nstraightpos]
        } else {
            ncornerpos -= 1;
            straights[ncornerpos]
        };

        let clue = clues[cluepos];
        if clue == NOCLUE || (!again && ncornerpos < ncorners) {
            // (Taken away the first time round: the puzzle is as it
            // was when it was last solved.)
            continue;
        }
        clues[cluepos] = NOCLUE;
        fast.load(clues);
        let ret = fast.run(diff);
        assert!(ret > 0);
        if ret != 1 {
            clues[cluepos] = clue; // put it back
        }
    }
}

/// Makes a puzzle: the clues, and the loop they describe.
fn new_clues(params: &Params, rs: &mut RandomState) -> (Vec<u8>, Vec<u8>) {
    let (w, h) = (params.w, params.h);
    // 5x5 Tricky cannot be made (the generator would go on for ever),
    // so it is made Easy.
    let diff = if w == 5 && h == 5 && params.difficulty > DIFF_EASY { DIFF_EASY } else { params.difficulty };

    let mut fast = Fast::new(w, h);
    loop {
        let grid = pearl_loopgen(w, h, rs);
        let mut clues = maximal_clues(w, h, &grid);

        if !params.nosolve {
            // Can the puzzle be solved with every clue there?
            fast.load(&clues);
            let ret = fast.run(diff);
            assert!(ret > 0); // it cannot be inconsistent
            if ret != 1 {
                continue;
            }

            // And is it too easy?
            if diff > DIFF_EASY {
                fast.load(&clues);
                let ret = fast.run(diff - 1);
                assert!(ret > 0);
                if ret == 1 {
                    continue;
                }
            }

            remove_clues(w, h, &mut clues, diff, true, rs);
        }

        return (clues, grid);
    }
}

/// The squares of a board above which the C's way of making a puzzle
/// takes too long to wait for: 10x10, the largest it offers that many
/// squares of, is the last made its way. A little above that it takes
/// from a tenth of a second to several seconds on a desktop, by luck
/// (and 29x5 took twenty).
const ORIGINAL_AREA: i32 = 100;

/// Makes a large puzzle.
///
/// The C makes loops until the clues of one are enough to solve it,
/// and the chance of that falls away quickly as the board grows: one
/// loop in twenty at 8x8, one in a hundred at 10x10, fewer than one in
/// three hundred at 12x12, and at 15x15 it is still looking after a
/// minute and a half. So here a loop that cannot be solved is mended,
/// not thrown away. The solver says which edges it could not settle;
/// the loop is pushed in or out by one square somewhere near one of
/// those, and the change is kept if the solver is then left with no
/// more unsettled edges than before. Clues are taken away afterwards as
/// the C takes them away.
fn new_clues_large(params: &Params, rs: &mut RandomState) -> (Vec<u8>, Vec<u8>) {
    let (w, h) = (params.w, params.h);
    let diff = params.difficulty;
    let ww = 2 * w + 1;
    let mut fast = Fast::new(w, h);
    let lines_of =
        |g: &Faces| -> Vec<u8> { (0..w * h).map(|i| g.vertex(FACE_WHITE, i % w, i / w) as u8).collect() };
    let unknown_of = |fast: &Fast, out: &mut Vec<u32>| {
        out.clear();
        for y in 0..=2 * h {
            for x in 0..ww {
                let i = (y * ww + x) as usize;
                if (x ^ y) & 1 != 0 && fast.ws[i] == 3 {
                    out.push(i as u32);
                }
            }
        }
    };

    loop {
        let mut g = Faces { fw: w - 1, fh: h - 1, board: generate_loop(w - 1, h - 1, rs) };
        let mut grid = lines_of(&g);
        let mut clues = maximal_clues(w, h, &grid);
        fast.load(&clues);
        let mut ret = fast.run(diff);
        let mut unknown = Vec::new();
        let mut trial = Vec::new();
        unknown_of(&fast, &mut unknown);

        // When nothing has got better for a while, take a change for
        // the worse, to get away from wherever this is stuck; and after
        // enough of those, give up on the loop.
        const PATIENCE: usize = 150;
        const KICKS: usize = 40;
        const SLACK: usize = 8;
        let mut stale = 0;
        let mut kicks = 0;
        while ret != 1 && kicks < KICKS && stale < 20 * PATIENCE && !unknown.is_empty() {
            stale += 1;
            // A face with a corner on, or one away from, an edge the
            // solver could not settle.
            let e = unknown[rs.upto(unknown.len() as c_ulong) as usize] as i32;
            let (sx, sy) = ((e % ww - 1) / 2, (e / ww - 1) / 2);
            let fx = sx - 2 + rs.upto(4) as i32;
            let fy = sy - 2 + rs.upto(4) as i32;
            if fx < 0 || fx >= g.fw || fy < 0 || fy >= g.fh {
                continue;
            }
            let f = (fy * g.fw + fx) as usize;
            let old = g.board[f];
            let new = if old == FACE_WHITE { FACE_BLACK } else { FACE_WHITE };
            if !g.can_colour(f, new) {
                continue;
            }
            g.board[f] = new;
            let trial_grid = lines_of(&g);
            let trial_clues = maximal_clues(w, h, &trial_grid);
            fast.load(&trial_clues);
            let trial_ret = fast.run(diff);
            unknown_of(&fast, &mut trial);
            let kick = stale > PATIENCE && trial.len() <= unknown.len() + SLACK;
            if trial_ret == 1 || trial.len() <= unknown.len() || kick {
                if trial_ret == 1 || trial.len() < unknown.len() {
                    stale = 0;
                } else if kick {
                    stale = 0;
                    kicks += 1;
                }
                ret = trial_ret;
                core::mem::swap(&mut unknown, &mut trial);
                grid = trial_grid;
                clues = trial_clues;
            } else {
                g.board[f] = old;
            }
        }
        if ret != 1 {
            continue;
        }

        // Too easy?
        if diff > DIFF_EASY {
            fast.load(&clues);
            if fast.run(diff - 1) == 1 {
                continue;
            }
        }

        // (Without the second try at each clue that was needed.)
        remove_clues(w, h, &mut clues, diff, false, rs);
        return (clues, grid);
    }
}

fn encode_desc(clues: &[u8]) -> String {
    let mut desc: Vec<u8> = Vec::new();
    for &clue in clues {
        match clue {
            CORNER => desc.push(b'B'),
            STRAIGHT => desc.push(b'W'),
            _ => match desc.last_mut() {
                Some(last) if (b'a'..=b'y').contains(last) => *last += 1,
                _ => desc.push(b'a'),
            },
        }
    }
    String::from_utf8(desc).expect("letters")
}

// ----------------------------------------------------------------------
// Completion.

const NBITS: [i32; 16] = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];

/// A clue is contradicted, or left off the loop.
const ERROR_CLUE: u8 = 16;

/// Works out whether the puzzle is solved, and what to show as wrong if
/// `mark`. Returns false if the lines make no sense: a line off the
/// grid, or into a square with no line back.
fn check_completion(state: &mut State, mark: bool) -> bool {
    let (w, h) = (state.shared.w, state.shared.h);
    let wh = (w * h) as usize;
    let mut had_error = false;

    if mark {
        state.errors.fill(0);
    }

    // Find the pieces the lines are in: loops, paths and stranger
    // things. This is as in Loopy, and for the same reasons.
    let mut dsf = Dsf::new(wh);
    for x in 0..w {
        for y in 0..h {
            for dir in [R, D] {
                let ac = (y * w + x) as usize;
                if state.lines[ac] as u32 & dir == 0 {
                    continue;
                }
                let (bx, by) = (x + dx(dir), y + dy(dir));
                if !state.ingrid(bx, by) {
                    return false;
                }
                let bc = (by * w + bx) as usize;
                if state.lines[bc] as u32 & flip(dir) == 0 {
                    return false;
                }
                dsf.merge(ac, bc);
            }
        }
    }

    #[derive(Clone, Copy, PartialEq)]
    enum Comp {
        None,
        Loop,
        Path,
        Silly,
        Empty,
    }
    let mut component_state: Vec<Comp> =
        (0..wh).map(|i| if dsf.canonify(i) == i { Comp::Loop } else { Comp::None }).collect();

    // Sort the pieces, and mark any square with more than two lines.
    for x in 0..w {
        for y in 0..h {
            let i = (y * w + x) as usize;
            let kind = state.lines[i];
            let degree = NBITS[(kind & 15) as usize];
            let comp = dsf.canonify(i);
            if degree > 2 {
                had_error = true;
                if mark {
                    state.errors[i] |= kind;
                }
                component_state[comp] = Comp::Silly;
            } else if degree == 0 {
                component_state[comp] = Comp::Empty;
            } else if degree == 1 && component_state[comp] != Comp::Silly {
                component_state[comp] = Comp::Path;
            }
        }
    }

    // Count them, and find the largest sensible one.
    let (mut nsilly, mut nloop, mut npath) = (0, 0, 0);
    let mut total_pathsize = 0;
    let mut largest_comp: Option<usize> = None;
    let mut largest_size: i64 = -1;
    for i in 0..wh {
        match component_state[i] {
            Comp::Silly => nsilly += 1,
            Comp::Path => {
                total_pathsize += dsf.size(i) as i64;
                npath = 1;
            }
            Comp::Loop => {
                nloop += 1;
                let this_size = dsf.size(i) as i64;
                if this_size > largest_size {
                    largest_comp = Some(i);
                    largest_size = this_size;
                }
            }
            _ => {}
        }
    }
    if largest_size < total_pathsize {
        largest_comp = None; // the paths, taken together
    }

    if nloop > 0 && nloop + npath > 1 {
        // With two sensible pieces or more, one of them a loop, show
        // every one that is not the largest.
        for i in 0..wh {
            let comp = dsf.canonify(i);
            if (component_state[comp] == Comp::Path && largest_comp.is_some())
                || (component_state[comp] == Comp::Loop && Some(comp) != largest_comp)
            {
                had_error = true;
                if mark {
                    state.errors[i] |= state.lines[i];
                }
            }
        }
    }

    // No clue may be contradicted.
    let clues = &state.shared.clues;
    for x in 0..w {
        for y in 0..h {
            let i = (y * w + x) as usize;
            let kind = state.lines[i] as u32;
            let mut error = 0u8;
            let shape_at = |d: u32| 1u16 << state.lines[((y + dy(d)) * w + x + dx(d)) as usize];
            if clues[i] == CORNER {
                // A corner clue must not have a straight line, nor
                // touch a corner.
                if B_STRAIGHTS & (1 << kind) != 0 {
                    error |= ERROR_CLUE;
                }
                for d in DIRS {
                    if kind & d != 0 {
                        if !state.ingrid(x + dx(d), y + dy(d)) {
                            error |= d as u8; // leads off the grid
                        } else if B_CORNERS & shape_at(d) != 0 {
                            error |= ERROR_CLUE;
                        }
                    }
                }
            } else if clues[i] == STRAIGHT {
                // A straight clue must not have a corner, nor touch
                // only straight lines.
                if B_CORNERS & (1 << kind) != 0 {
                    error |= ERROR_CLUE;
                }
                let mut straights = 0;
                for d in DIRS {
                    if kind & d != 0 {
                        if !state.ingrid(x + dx(d), y + dy(d)) {
                            error |= d as u8;
                        } else if B_STRAIGHTS & shape_at(d) != 0 {
                            straights += 1;
                        }
                    }
                }
                if straights >= 2 && NBITS[kind as usize] >= 2 {
                    error |= ERROR_CLUE;
                }
            }
            if error != 0 {
                had_error = true;
                if mark {
                    state.errors[i] |= error;
                }
            }
        }
    }

    if nloop == 1 && nsilly == 0 && npath == 0 {
        // One loop and nothing else: it must not have left a clue out.
        for i in 0..wh {
            if state.lines[i] == 0 && clues[i] != NOCLUE {
                had_error = true;
                if mark {
                    state.errors[i] |= ERROR_CLUE;
                }
            }
        }

        if !had_error {
            state.completed = true;
        }
    }
    true
}

// ----------------------------------------------------------------------
// The user interface.

#[derive(Clone, Copy, PartialEq, Debug)]
enum GuiStyle {
    /// As the puzzle is traditionally shown: clues in the middle of
    /// squares, and the loop joining the middles.
    Masyu,
    /// Shifted half a square, so that the clues are at the corners of a
    /// grid and the loop runs along its edges.
    Loopy,
}

pub struct Ui {
    /// The squares of the drag so far. `ndragcoords` is how many: 0 for
    /// a click that is not yet a drag, and -1 for no drag at all.
    dragcoords: Vec<i32>,
    ndragcoords: i32,
    /// Where the mouse button went down, in pixels.
    clickx: i32,
    clicky: i32,
    curx: i32,
    cury: i32,
    cursor_active: bool,
    gui_style: GuiStyle,
}

const PREF_APPEARANCE: usize = 0;

const PREFERRED_TILE_SIZE: i32 = 31;
const FLASH_TIME: f32 = 0.5;

/// Where the lines in error go in a square's flags.
const DS_ESHIFT: u32 = 4;
/// Where the lines of the drag in progress go.
const DS_DSHIFT: u32 = 8;
/// Where the marks for no line go.
const DS_MSHIFT: u32 = 12;
const DS_ERROR_CLUE: u32 = 1 << 20;
const DS_FLASH: u32 = 1 << 21;
const DS_CURSOR: u32 = 1 << 22;

const COL_BACKGROUND: i32 = 0;
const COL_HIGHLIGHT: i32 = 1;
const COL_LOWLIGHT: i32 = 2;
const COL_CURSOR_BACKGROUND: i32 = COL_LOWLIGHT;
const COL_BLACK: i32 = 3;
const COL_WHITE: i32 = 4;
const COL_ERROR: i32 = 5;
const COL_GRID: i32 = 6;
const COL_FLASH: i32 = 7;
const COL_DRAGON: i32 = 8;
const COL_DRAGOFF: i32 = 9;
const NCOLOURS: usize = 10;

pub struct DrawState {
    halfsz: i32,
    started: bool,
    w: i32,
    h: i32,
    lflags: Vec<u32>,
    /// The lines the drag in progress would flip.
    draglines: Vec<u8>,
}

/// The sizes that depend on the size of a square and on the style.
#[derive(Clone, Copy)]
struct Layout {
    halfsz: i32,
    style: GuiStyle,
}

impl Layout {
    fn tile(&self) -> i32 {
        self.halfsz * 2 + 1
    }

    fn border(&self) -> i32 {
        if self.style == GuiStyle::Loopy {
            self.tile() / 8
        } else {
            self.tile() / 2
        }
    }

    fn border_width(&self) -> i32 {
        (self.tile() / 32).max(1)
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tile() + self.border()
    }

    fn centered_coord(&self, x: i32) -> i32 {
        self.coord(x) + self.tile() / 2
    }

    fn fromcoord(&self, x: i32) -> i32 {
        if x < self.border() {
            -1
        } else {
            (x - self.border()) / self.tile()
        }
    }
}

/// What the drag does to the edge from its `i`th square to the next:
/// the two squares, the direction from the first, and the edge before
/// and after (each 0 or the direction). A drag that starts along lines
/// that are there clears them, until it comes to one that is not: from
/// then on it only sets.
fn interpret_ui_drag(
    state: &State,
    ui: &Ui,
    clearing: &mut bool,
    i: usize,
) -> (i32, i32, i32, i32, u32, u32, u32) {
    let w = state.shared.w;
    let (sp, dp) = (ui.dragcoords[i], ui.dragcoords[i + 1]);
    let (sx, sy) = (sp % w, sp / w);
    let (ex, ey) = (dp % w, dp / w);
    let dir = if ey > sy {
        D
    } else if ey < sy {
        U
    } else if ex > sx {
        R
    } else {
        L
    };
    let oldstate = state.lines[sp as usize] as u32 & dir;
    let newstate = if oldstate != 0 {
        if *clearing {
            0
        } else {
            dir
        }
    } else {
        *clearing = false;
        dir
    };
    (sx, sy, ex, ey, dir, oldstate, newstate)
}

fn update_ui_drag(state: &State, ui: &mut Ui, gx: i32, gy: i32) {
    let w = state.shared.w;

    if !state.ingrid(gx, gy) {
        return; // outside the grid
    }
    if ui.ndragcoords < 0 {
        return; // no drag in progress
    }

    let pos = gy * w + gx;

    let lastpos = ui.dragcoords[if ui.ndragcoords > 0 { ui.ndragcoords as usize - 1 } else { 0 }];
    if pos == lastpos {
        return; // the square it was in already
    }

    // This is a drag now, if it was not before.
    if ui.ndragcoords == 0 {
        ui.ndragcoords = 1;
    }

    // Back into a square the drag has been through cuts the path back
    // to that square, so that part of a drag can be taken back without
    // letting go.
    //
    // But a drag may come round in a loop to where it started, if that
    // does not leave a square with too many lines: so the whole loop
    // can be drawn in one drag.
    for i in 1..ui.ndragcoords as usize {
        if pos == ui.dragcoords[i] {
            ui.ndragcoords = i as i32 + 1;
            return;
        }
    }

    if pos == ui.dragcoords[0] {
        // What the drag would leave at the square it starts and ends
        // in.
        let n = ui.ndragcoords as usize;
        ui.dragcoords[n] = pos;
        let mut clearing = true;
        let mut lines = state.lines[pos as usize] as u32 & (L | R | U | D);
        for i in 0..n {
            let (sx, sy, ex, ey, _, oldstate, newstate) = interpret_ui_drag(state, ui, &mut clearing, i);
            if sx == gx && sy == gy {
                lines ^= oldstate ^ newstate;
            }
            if ex == gx && ey == gy {
                lines ^= flip(oldstate) ^ flip(newstate);
            }
        }
        if NBITS[lines as usize] > 2 {
            // Too many: cut the path back instead.
            ui.ndragcoords = 1;
            return;
        }
    }

    // Otherwise, a square in line with the last one on the path
    // lengthens the path to it.
    let last = ui.dragcoords[ui.ndragcoords as usize - 1];
    let (mut ox, mut oy) = (last % w, last / w);
    if ox == gx || oy == gy {
        let ddx = (gx > ox) as i32 - (gx < ox) as i32;
        let ddy = (gy > oy) as i32 - (gy < oy) as i32;
        let dir = if ddy > 0 {
            D
        } else if ddy < 0 {
            U
        } else if ddx > 0 {
            R
        } else {
            L
        };
        while ox != gx || oy != gy {
            // A drag does not cross a mark for no line.
            if state.marks[(oy * w + ox) as usize] as u32 & dir != 0 {
                break;
            }
            // (Nor go on once the list is full: a path that comes to
            // its end by jumps over squares it has been through can be
            // longer than the board. The C wrote past its array.)
            if ui.ndragcoords as usize >= ui.dragcoords.len() - 1 {
                break;
            }
            ox += ddx;
            oy += ddy;
            ui.dragcoords[ui.ndragcoords as usize] = oy * w + ox;
            ui.ndragcoords += 1;
        }
    }

    // Failing that, nothing: after a drag across a diagonal the player
    // has to go back to the last square and try again.
}

/// The move that sets or clears a line (`primary`) or a mark on the
/// edge of a square, if nothing is in the way.
fn mark_in_direction(state: &State, x: i32, y: i32, dir: u32, primary: bool) -> Move {
    let w = state.shared.w;
    let (x2, y2) = (x + dx(dir), y + dy(dir));
    let dir2 = flip(dir);
    let ch = if primary { 'F' } else { 'M' };

    if !state.ingrid(x, y) || !state.ingrid(x2, y2) {
        return Move::UiUpdate;
    }

    // No mark over a line, and no line over a mark.
    let other = if primary { &state.marks } else { &state.lines };
    if other[(y * w + x) as usize] as u32 & dir != 0 || other[(y2 * w + x2) as usize] as u32 & dir2 != 0 {
        return Move::UiUpdate;
    }

    Move::Make(format!("{ch}{dir},{x},{y};{ch}{dir2},{x2},{y2}"))
}

fn key_direction(button: i32) -> u32 {
    match button {
        ffi::CURSOR_DOWN => D,
        ffi::CURSOR_UP => U,
        ffi::CURSOR_LEFT => L,
        _ => R,
    }
}

// ----------------------------------------------------------------------
// Drawing.

/// Draws the lines of a square that are set in the field of its flags
/// at `shift`.
fn draw_lines_specific(dr: &mut Drawing, lay: Layout, x: i32, y: i32, lflags: u32, shift: u32, c: i32) {
    let (ox, oy) = (lay.coord(x), lay.coord(y));
    let (t2, t16) = (lay.halfsz, lay.halfsz / 4);
    let (cx, cy) = (ox + t2, oy + t2);

    for d in DIRS {
        let (xoff, yoff) = (t2 * dx(d), t2 * dy(d));
        let xnudge = (t16 * dx(clockwise(d))).abs();
        let ynudge = (t16 * dy(clockwise(d))).abs();

        if (lflags >> shift) & d != 0 {
            let lx = cx + xoff.min(0) - xnudge;
            let ly = cy + yoff.min(0) - ynudge;

            if c == COL_DRAGOFF && lflags & d == 0 {
                continue;
            }
            if c == COL_DRAGON && lflags & d != 0 {
                continue;
            }

            dr.rect(lx, ly, xoff.abs() + 2 * xnudge + 1, yoff.abs() + 2 * ynudge + 1, c);
            // The cap at the end.
            dr.rect(cx - t16, cy - t16, 2 * t16 + 1, 2 * t16 + 1, c);
        }
    }
}

fn draw_square(dr: &mut Drawing, ds: &DrawState, lay: Layout, x: i32, y: i32, lflags: u32, clue: u8) {
    let (ox, oy) = (lay.coord(x), lay.coord(y));
    let (t2, t16) = (lay.halfsz, lay.halfsz / 4);
    let (cx, cy) = (ox + t2, oy + t2);
    let tile = lay.tile();

    dr.clip(ox, oy, tile, tile);

    dr.rect(ox, oy, tile, tile, if lflags & DS_CURSOR != 0 { COL_CURSOR_BACKGROUND } else { COL_BACKGROUND });

    if lay.style == GuiStyle::Loopy {
        // A small dot, under any lines.
        dr.circle(cx, cy, t16, COL_GRID, COL_GRID);
    } else {
        // The outline of the square.
        dr.line(ox, oy, lay.coord(x + 1), oy, COL_GRID);
        dr.line(ox, oy, ox, lay.coord(y + 1), COL_GRID);
    }

    // Thin grid lines, or marks for no line: first, because the thick
    // lines go on top.
    for d in DIRS {
        let (xoff, yoff) = (t2 * dx(d), t2 * dy(d));

        if (x == 0 && d == L) || (y == 0 && d == U) || (x == ds.w - 1 && d == R) || (y == ds.h - 1 && d == D)
        {
            continue; // none out to the border
        }

        if (lflags >> DS_MSHIFT) & d != 0 {
            let (mx, my, msz) = (cx + xoff, cy + yoff, t16);
            dr.line(mx - msz, my - msz, mx + msz, my + msz, COL_BLACK);
            dr.line(mx - msz, my + msz, mx + msz, my - msz, COL_BLACK);
        } else if lay.style == GuiStyle::Loopy {
            dr.line(cx, cy, cx + xoff, cy + yoff, COL_GRID);
        }
    }

    // The lines. The order decides the colours of the caps that show.
    draw_lines_specific(dr, lay, x, y, lflags, 0, if lflags & DS_FLASH != 0 { COL_FLASH } else { COL_BLACK });
    draw_lines_specific(dr, lay, x, y, lflags, DS_ESHIFT, COL_ERROR);
    draw_lines_specific(dr, lay, x, y, lflags, DS_DSHIFT, COL_DRAGOFF);
    draw_lines_specific(dr, lay, x, y, lflags, DS_DSHIFT, COL_DRAGON);

    if clue != NOCLUE {
        let c = if lflags & DS_FLASH != 0 {
            COL_FLASH
        } else if clue == STRAIGHT {
            COL_WHITE
        } else {
            COL_BLACK
        };

        if lflags & DS_ERROR_CLUE != 0 {
            // A larger circle behind, for a clue in error.
            dr.circle(cx, cy, tile * 3 / 8, COL_ERROR, COL_ERROR);
        }
        dr.circle(cx, cy, tile / 4, c, COL_BLACK);
    }

    dr.unclip();
    dr.update(ox, oy, tile, tile);
}

// ----------------------------------------------------------------------

pub struct Pearl;

impl Game for Pearl {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Pearl";
    const WINHELP_TOPIC: &'static CStr = c"games.pearl";
    const HTMLHELP_TOPIC: &'static CStr = c"pearl";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const HAS_PREFS: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        let (w, h, difficulty) = PRESETS[DEFAULT_PRESET];
        Params { w, h, difficulty, nosolve: false }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let &(w, h, difficulty) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((
            format!("{w}x{h} {}", DIFFNAMES[difficulty as usize]),
            Params { w, h, difficulty, nosolve: false },
        ))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;

        params.w = atoi(p);
        params.h = params.w;
        p = &p[digits(p)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.h = atoi(p);
            p = &p[digits(p)..];
        }

        params.difficulty = DIFF_EASY;
        if let Some(rest) = p.strip_prefix(b"d") {
            p = rest;
            if let Some((&c, rest)) = p.split_first() {
                if let Some(i) = DIFFCHARS.iter().position(|&d| d == c) {
                    params.difficulty = i as i32;
                }
                p = rest;
            }
        }

        params.nosolve = p.first() == Some(&b'n');
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.w, params.h);
        if full {
            ret.push('d');
            ret.push(DIFFCHARS[params.difficulty as usize] as char);
            if params.nosolve {
                ret.push('n');
            }
        }
        ret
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
                selected: params.difficulty,
            },
            ConfigItem::Boolean { name: c"Allow unsoluble", kw: None, value: params.nosolve },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            difficulty: cfg.choice(2),
            nosolve: cfg.boolean(3),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 5 {
            return Some(c"Width must be at least five");
        }
        if params.h < 5 {
            return Some(c"Height must be at least five");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.difficulty < 0 || params.difficulty >= DIFFCOUNT {
            return Some(c"Unknown difficulty level");
        }
        if params.difficulty >= DIFF_TRICKY && params.w + params.h < 11 {
            return Some(c"Width or height must be at least six for Tricky");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let large = params.w * params.h > ORIGINAL_AREA && !params.nosolve;
        let (clues, grid) =
            if large && !original_generators() { new_clues_large(params, rs) } else { new_clues(params, rs) };
        let aux: String =
            grid.iter().map(|&g| (if g < 10 { g + b'0' } else { g + b'A' - 10 }) as char).collect();
        NewDesc { desc: encode_desc(&clues), aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let totalsize = params.w as i64 * params.h as i64;
        let mut sizesofar = 0i64;
        for &c in desc {
            match c {
                b'a'..=b'z' => sizesofar += (c - b'a') as i64 + 1,
                b'B' | b'W' => sizesofar += 1,
                _ => return Some(c"unrecognised character in string"),
            }
        }
        if sizesofar > totalsize {
            Some(c"string too long")
        } else if sizesofar < totalsize {
            Some(c"string too short")
        } else {
            None
        }
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let sz = (params.w * params.h) as usize;
        let mut clues = Vec::with_capacity(sz);
        for &c in desc {
            match c {
                b'a'..=b'z' => clues.resize(clues.len() + (c - b'a') as usize + 1, NOCLUE),
                b'B' => clues.push(CORNER),
                b'W' => clues.push(STRAIGHT),
                _ => {}
            }
        }
        assert!(clues.len() <= sz);
        clues.resize(sz, NOCLUE);

        State {
            shared: Rc::new(Shared { w: params.w, h: params.h, clues }),
            lines: vec![0; sz],
            errors: vec![0; sz],
            marks: vec![0; sz],
            completed: false,
            used_solve: false,
        }
    }

    fn solve(state: &State, curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let (w, h) = (state.shared.w, state.shared.h);
        let sz = (w * h) as usize;
        let mut solved = state.lines.clone();

        if let Some(aux) = aux {
            for i in 0..sz {
                solved[i] = match aux.get(i) {
                    Some(&c @ b'0'..=b'9') => c - b'0',
                    Some(&c @ b'A'..=b'F') => c - b'A' + 10,
                    _ => return Err(c"invalid char in aux"),
                };
            }
        } else {
            // (The C solves a second time if the first fails, meaning
            // to try from the lines drawn so far and then from none.
            // But the solver takes only the clues, so the two are the
            // same, and once is enough.)
            let ret = pearl_solve(w, h, &state.shared.clues, &mut solved, DIFFCOUNT, false);
            if ret < 1 {
                return Err(c"Unable to find solution");
            }
        }

        let mut mv = String::from("S");
        for i in 0..sz {
            if curr.lines[i] != solved[i] {
                let _ = write!(mv, ";R{},{},{}", solved[i], i as i32 % w, i as i32 / w);
            }
        }
        Ok(mv)
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.shared.w as usize, state.shared.h as usize);
        let (cw, ch) = (4usize, 2usize);
        let (gw, gh) = (cw * (w - 1) + 2, ch * (h - 1) + 1);
        let mut board = vec![b' '; gw * gh];
        let (lines, marks) = (&state.lines, &state.marks);
        let (r_, u_, l_, d_) = (R as u8, U as u8, L as u8, D as u8);

        for r in 0..h {
            for c in 0..w {
                let (i, cell) = (r * w + c, r * ch * gw + c * cw);
                board[cell] = b"+BW"[state.shared.clues[i] as usize];
                if c < w - 1 && (lines[i] & r_ != 0 || lines[i + 1] & l_ != 0) {
                    board[cell + 1..cell + cw].fill(b'-');
                }
                if r < h - 1 && (lines[i] & d_ != 0 || lines[i + w] & u_ != 0) {
                    for j in 1..ch {
                        board[cell + j * gw] = b'|';
                    }
                }
                if c < w - 1 && (marks[i] & r_ != 0 || marks[i + 1] & l_ != 0) {
                    board[cell + cw / 2] = b'x';
                }
                if r < h - 1 && (marks[i] & d_ != 0 || marks[i + w] & u_ != 0) {
                    board[cell + (ch / 2 * gw)] = b'x';
                }
            }

            for j in 0..(if r == h - 1 { 1 } else { ch }) {
                board[r * ch * gw + (gw - 1) + j * gw] = b'\n';
            }
        }

        String::from_utf8(board).expect("plain characters")
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Choices {
            name: c"Puzzle appearance",
            kw: Some(c"appearance"),
            names: c":Traditional:Loopy-style",
            kws: Some(c":traditional:loopy"),
            selected: ui.gui_style as i32,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.gui_style = if cfg.choice(PREF_APPEARANCE) != 0 { GuiStyle::Loopy } else { GuiStyle::Masyu };
    }

    fn new_ui(state: Option<&State>) -> Ui {
        Ui {
            ndragcoords: -1,
            // (Two more than the squares of the board: a drag may come
            // back to the square it started from, and one place is
            // kept for trying that.)
            dragcoords: state.map_or(Vec::new(), |s| vec![0; s.lines.len() + 2]),
            clickx: 0,
            clicky: 0,
            cursor_active: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
            curx: 0,
            cury: 0,
            gui_style: match unsafe { ffi::getenv_bool(c"PEARL_GUI_LOOPY".as_ptr(), -1) } {
                1 => GuiStyle::Loopy,
                _ => GuiStyle::Masyu,
            },
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cursor_active = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.used_solve && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if ui.cursor_active {
            if button == ffi::CURSOR_SELECT {
                return if ui.ndragcoords == -1 { c"Start" } else { c"Stop" };
            }
            if button == ffi::CURSOR_SELECT2 && ui.ndragcoords >= 0 {
                return c"Cancel";
            }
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
        let (w, h) = (state.shared.w, state.shared.h);
        let ds = ds.expect("a drawstate");
        let lay = Layout { halfsz: ds.halfsz, style: ui.gui_style };
        let (gx, gy) = (lay.fromcoord(x), lay.fromcoord(y));
        let mut release = false;

        let shift = button & ffi::MOD_SHFT != 0;
        let control = button & ffi::MOD_CTRL != 0;
        let button = button & !ffi::MOD_MASK;

        if (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&button) {
            ui.cursor_active = false;

            if !state.ingrid(gx, gy) {
                ui.ndragcoords = -1;
                return Move::UiUpdate;
            }

            ui.clickx = x;
            ui.clicky = y;
            ui.dragcoords[0] = gy * w + gx;
            ui.ndragcoords = 0; // 1 once it is certainly a drag

            return Move::UiUpdate;
        }

        if button == ffi::LEFT_DRAG && ui.ndragcoords >= 0 {
            update_ui_drag(state, ui, gx, gy);
            return Move::UiUpdate;
        }

        if (ffi::LEFT_RELEASE..=ffi::RIGHT_RELEASE).contains(&button) {
            release = true;
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            if !ui.cursor_active {
                ui.cursor_active = true;
            } else if control || shift {
                if ui.ndragcoords > 0 {
                    return Move::NoEffect;
                }
                ui.ndragcoords = -1;
                let mv = mark_in_direction(state, ui.curx, ui.cury, key_direction(button), control);
                if control && !shift && matches!(mv, Move::Make(_)) {
                    move_cursor(button, &mut ui.curx, &mut ui.cury, w, h, false, None);
                }
                return mv;
            } else {
                move_cursor(button, &mut ui.curx, &mut ui.cury, w, h, false, None);
                if ui.ndragcoords >= 0 {
                    update_ui_drag(state, ui, ui.curx, ui.cury);
                }
            }
            return Move::UiUpdate;
        }

        if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cursor_active {
                ui.cursor_active = true;
                return Move::UiUpdate;
            } else if button == ffi::CURSOR_SELECT {
                if ui.ndragcoords == -1 {
                    ui.ndragcoords = 0;
                    ui.dragcoords[0] = ui.cury * w + ui.curx;
                    ui.clickx = lay.centered_coord(ui.curx);
                    ui.clicky = lay.centered_coord(ui.cury);
                    return Move::UiUpdate;
                }
                release = true;
            } else {
                if ui.ndragcoords >= 0 {
                    ui.ndragcoords = -1;
                    return Move::UiUpdate;
                }
                return Move::NoEffect;
            }
        }

        if button == 27 || button == 8 {
            if ui.ndragcoords >= 0 {
                ui.ndragcoords = -1;
                return Move::UiUpdate;
            }
            return Move::NoEffect;
        }

        if release {
            if ui.ndragcoords > 0 {
                // The end of a drag: make the move it stands for.
                let mut buf = String::new();
                let mut clearing = true;

                for i in 0..ui.ndragcoords as usize - 1 {
                    let (sx, sy, ex, ey, dir, oldstate, newstate) =
                        interpret_ui_drag(state, ui, &mut clearing, i);
                    if oldstate != newstate {
                        if !buf.is_empty() {
                            buf.push(';');
                        }
                        let _ = write!(buf, "F{dir},{sx},{sy};F{},{ex},{ey}", flip(dir));
                    }
                }

                ui.ndragcoords = -1;

                return if buf.is_empty() { Move::UiUpdate } else { Move::Make(buf) };
            } else if ui.ndragcoords == 0 {
                // A click (or a very small drag): find the edge it was
                // nearest, by where the button went down, which is
                // easier to place with care than where it came up.
                ui.ndragcoords = -1;

                let (x, y) = (ui.clickx, ui.clicky);
                let (gx, gy) = (lay.fromcoord(x), lay.fromcoord(y));
                let (cx, cy) = (lay.centered_coord(gx), lay.centered_coord(gy));

                if !state.ingrid(gx, gy) {
                    return Move::UiUpdate;
                }

                if (x - cx).abs().max((y - cy).abs()) < lay.tile() / 4 {
                    // The middle of a square does nothing.
                    return Move::UiUpdate;
                }
                let direction = if (x - cx).abs() < (y - cy).abs() {
                    if y < cy {
                        U
                    } else {
                        D
                    }
                } else if x < cx {
                    L
                } else {
                    R
                };
                return mark_in_direction(state, gx, gy, direction, button == ffi::LEFT_RELEASE);
            }
        }

        if button == b'H' as i32 || button == b'h' as i32 {
            return Move::Make("H".into());
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (state.shared.w, state.shared.h);
        let mut ret = state.clone();
        let mut p = mv;

        while let Some((&c, rest)) = p.split_first() {
            if c == b'S' {
                ret.used_solve = true;
                p = rest;
            } else if matches!(c, b'L' | b'N' | b'R' | b'F' | b'M') {
                // Line, no line, replace, flip or mark.
                let (l, rest) = scan_int(rest)?;
                let (x, rest) = scan_int(rest.strip_prefix(b",")?)?;
                let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                if !state.ingrid(x, y) || !(0..=15).contains(&l) {
                    return None;
                }
                let (i, l) = ((y * w + x) as usize, l as u8);

                match c {
                    b'L' => ret.lines[i] |= l,
                    b'N' => ret.lines[i] &= !l,
                    b'R' => {
                        ret.lines[i] = l;
                        ret.marks[i] &= !l; // the marks go too
                    }
                    b'F' => ret.lines[i] ^= l,
                    _ => ret.marks[i] ^= l,
                }

                // A line over a mark is a move that `interpret_move`
                // never makes.
                if ret.lines[i] & l != 0 && ret.marks[i] & l != 0 {
                    return None;
                }

                p = rest;
            } else if p == b"H" {
                let clues = ret.shared.clone();
                pearl_solve(w, h, &clues.clues, &mut ret.lines, DIFFCOUNT, true);
                for n in 0..ret.lines.len() {
                    ret.marks[n] &= !ret.lines[n];
                }
                p = rest;
            } else {
                return None;
            }
            match p.first() {
                Some(&b';') => p = &p[1..],
                Some(_) => return None,
                None => {}
            }
        }

        if !check_completion(&mut ret, true) {
            return None;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, ui: Option<&Ui>) -> (i32, i32) {
        let lay = Layout { halfsz: (tilesize - 1) / 2, style: ui.map_or(GuiStyle::Masyu, |ui| ui.gui_style) };
        (params.w * lay.tile() + 2 * lay.border(), params.h * lay.tile() + 2 * lay.border())
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.halfsz = (tilesize - 1) / 2;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);
        let mut set = |c: i32, rgb: [f32; 3]| ret[c as usize * 3..c as usize * 3 + 3].copy_from_slice(&rgb);

        set(COL_BLACK, [0.0; 3]);
        set(COL_WHITE, [1.0; 3]);
        set(COL_GRID, [0.4; 3]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_DRAGON, [0.0, 0.0, 1.0]);
        set(COL_DRAGOFF, [0.8, 0.8, 1.0]);
        set(COL_FLASH, [1.0, 1.0, 1.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let sz = state.lines.len();
        DrawState {
            halfsz: 0,
            started: false,
            w: state.shared.w,
            h: state.shared.h,
            lflags: vec![0; sz],
            draglines: vec![0; sz],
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
        let (w, h) = (state.shared.w, state.shared.h);
        let lay = Layout { halfsz: ds.halfsz, style: ui.gui_style };
        let (tile, border) = (lay.tile(), lay.border());
        let mut force = false;

        if !ds.started {
            if ui.gui_style == GuiStyle::Masyu {
                // The rectangle the grid is drawn on.
                let bw = lay.border_width();
                dr.rect(border - bw, border - bw, w * tile + 2 * bw + 1, h * tile + 2 * bw + 1, COL_GRID);
            }

            dr.update(0, 0, w * tile + 2 * border, h * tile + 2 * border);

            ds.started = true;
            force = true;
        }

        let flashing =
            if flash_time > 0.0 && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0) {
                DS_FLASH
            } else {
                0
            };

        ds.draglines.fill(0);
        if ui.ndragcoords > 0 {
            let mut clearing = true;
            for i in 0..ui.ndragcoords as usize - 1 {
                let (sx, sy, ex, ey, _, oldstate, newstate) = interpret_ui_drag(state, ui, &mut clearing, i);
                ds.draglines[(sy * w + sx) as usize] ^= (oldstate ^ newstate) as u8;
                ds.draglines[(ey * w + ex) as usize] ^= (flip(oldstate) ^ flip(newstate)) as u8;
            }
        }

        for x in 0..w {
            for y in 0..h {
                let i = (y * w + x) as usize;
                let mut f = state.lines[i] as u32;
                let eline = (state.errors[i] & 15) as u32;

                f |= eline << DS_ESHIFT;
                f |= (ds.draglines[i] as u32) << DS_DSHIFT;
                f |= (state.marks[i] as u32) << DS_MSHIFT;

                if state.errors[i] & ERROR_CLUE != 0 {
                    f |= DS_ERROR_CLUE;
                }

                f |= flashing;

                if ui.cursor_active && x == ui.curx && y == ui.cury {
                    f |= DS_CURSOR;
                }

                if f != ds.lflags[i] || force {
                    ds.lflags[i] = f;
                    draw_square(dr, ds, lay, x, y, f, state.shared.clues[i]);
                }
            }
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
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
        let lay = Layout { halfsz: ds.halfsz, style: ui.gui_style };
        ui.cursor_active.then(|| (lay.coord(ui.curx), lay.coord(ui.cury), lay.tile(), lay.tile()))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

crate::export_game!(pearl, Pearl);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the loop is a
// necklace. A gleam runs once round the string, which turns the victory
// colour behind it, and each pearl shines as it goes by.

use crate::celebrate as party;

/// The centres of the squares the loop goes through, in order, from the
/// first one with a line and back to it.
fn scene_loop(lay: &Layout, state: &State) -> Vec<(f32, f32)> {
    let (w, h) = (state.shared.w, state.shared.h);
    let mut route = Vec::new();
    let Some(start) = state.lines.iter().position(|&l| l != 0) else { return route };
    let (mut x, mut y) = (start as i32 % w, start as i32 / w);
    let mut from = 0u32;
    for _ in 0..=w * h {
        route.push((lay.centered_coord(x) as f32, lay.centered_coord(y) as f32));
        let out = state.lines[(y * w + x) as usize] as u32 & !from;
        // The lowest direction that leaves the square, other than back.
        let d = out & out.wrapping_neg();
        let (dx, dy) = match d {
            R => (1, 0),
            U => (0, -1),
            L => (-1, 0),
            D => (0, 1),
            _ => break,
        };
        (x, y, from) = (x + dx, y + dy, flip(d));
        if !state.ingrid(x, y) {
            break;
        }
        if (y * w + x) as usize == start {
            route.push((lay.centered_coord(x) as f32, lay.centered_coord(y) as f32));
            break;
        }
    }
    route
}

/// The time the gleam takes to go round.
const SCENE_LAP: f32 = 3.0;

fn scene_length(_state: &State) -> f32 {
    SCENE_LAP + 0.6
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, ui: &Ui, t: f32) {
    let lay = Layout { halfsz: ds.halfsz, style: ui.gui_style };
    let tile = lay.tile() as f32;
    let path = party::Path::new(scene_loop(&lay, state));
    if path.is_empty() || tile < 6.0 {
        return;
    }
    let total = path.total();
    let head = total * party::phase(t, 0.0, SCENE_LAP);

    // The string behind the gleam, as wide as the board draws it.
    let thick = (2 * (lay.halfsz / 4) + 1) as f32;
    path.trace(dr, 0.0, head, 0.0, thick, party::VICTORY);

    // The pearls on that part of the string go back on top of it, and
    // each shines when the gleam reaches it.
    let (w, h) = (state.shared.w, state.shared.h);
    let steps = (total / tile + 0.5) as i32;
    for k in 0..steps {
        let at = k as f32 * tile;
        let (px, py, _) = path.place(at);
        let (gx, gy) = (lay.fromcoord(px as i32), lay.fromcoord(py as i32));
        if gx < 0 || gy < 0 || gx >= w || gy >= h || at > head {
            continue;
        }
        let clue = state.shared.clues[(gy * w + gx) as usize];
        if clue == NOCLUE {
            continue;
        }
        let fill = if clue == STRAIGHT { COL_WHITE } else { COL_BLACK };
        dr.circle(px as i32, py as i32, lay.tile() / 4, fill, party::VICTORY);
        let reached = SCENE_LAP * at / total;
        party::glint(dr, px, py, tile * 0.75, party::phase(t, reached, reached + 0.7), party::GOLD);
    }

    // The gleam: a bright bead with a tail thinning out behind it.
    if t < SCENE_LAP {
        for k in (0..7).rev() {
            let s = head - k as f32 * tile * 0.22;
            if s < 0.0 {
                continue;
            }
            let (x, y, _) = path.place(s);
            let r = (tile * 0.2 * (1.0 - k as f32 / 8.0)).max(1.0);
            let colour = if k == 0 { party::WHITE } else { party::GOLD };
            dr.circle(x as i32, y as i32, r as i32, colour, party::GOLD);
        }
    }
    // The clasp closes: a last sparkle where the gleam began and ended.
    let (x, y, _) = path.place(0.0);
    party::burst(dr, x, y, tile * 1.4, party::phase(t, SCENE_LAP, SCENE_LAP + 0.6), 12, 9, party::GOLD);
    dr.update(0, 0, w * lay.tile() + 2 * lay.border(), h * lay.tile() + 2 * lay.border());
}

pub static SCENE: party::Scene = crate::scene!(c"Pearl", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_pearl: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_pearl) }
    }

    const KEYS: &str = "\u{8}\u{1b}hH";

    fn params(text: &str) -> Params {
        let mut p = Pearl::default_params();
        Pearl::decode_params(&mut p, text.as_bytes());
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

    /// A description as the C makes it, and the solution that goes with
    /// it.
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
        assert_eq!(Pearl::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Pearl::new_desc(&p, &mut rs, false);
        assert_eq!(Pearl::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
                let s = CStr::from_ptr(t).to_str().unwrap().into();
                free(t as *mut c_void);
                (s, g.status.unwrap()(state))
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
        let text = |state: &State| (Pearl::text_format(state), Pearl::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Pearl::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(text(&state));
        }
        Ok(out)
    }

    /// What the C's Solve says, after some moves, or why it cannot.
    fn c_solve(p: &str, desc: &str, moves: &[&str]) -> Result<String, String> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut curr = g.dup_game.unwrap()(state);
            for mv in moves {
                let mv = alloc::ffi::CString::new(*mv).unwrap();
                let next = g.execute_move.unwrap()(curr, mv.as_ptr());
                assert!(!next.is_null());
                g.free_game.unwrap()(curr);
                curr = next;
            }
            let mut err: *const c_char = core::ptr::null();
            let mv = g.solve.unwrap()(state, curr, core::ptr::null(), &mut err);
            let out = if mv.is_null() {
                Err(CStr::from_ptr(err).to_str().unwrap().into())
            } else {
                let out = CStr::from_ptr(mv).to_str().unwrap().into();
                free(mv as *mut c_void);
                Ok(out)
            };
            g.free_game.unwrap()(state);
            g.free_game.unwrap()(curr);
            out
        })
    }

    fn rust_solve(p: &str, desc: &str, moves: &[&str]) -> Result<String, String> {
        let state = game(p, desc);
        let mut curr = state.clone();
        for mv in moves {
            curr = played(&curr, mv);
        }
        Pearl::solve(&state, &curr, None).map_err(|e| e.to_str().unwrap().into())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Pearl::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Pearl::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Pearl::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("5x5de", 6),
            ("6x5dt", 6),
            ("6x6de", 6),
            ("6x6dt", 6),
            ("7x9de", 4),
            ("8x8de", 6),
            ("8x8dt", 6),
            ("8x8den", 4),
            ("10x10de", 2),
            ("10x10dt", 2),
            ("12x8de", 2),
            ("12x8dt", 2),
            // Too large for the faster way's threshold only if it must
            // be solved.
            ("14x14den", 2),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, (w, h, diff)) in PRESETS.iter().enumerate() {
            let p = format!("{w}x{h}d{}", DIFFCHARS[*diff as usize] as char);
            // (The largest take the C a while to make.)
            for seed in 0..(if w * h >= 96 { 1 } else { 3 }) {
                compare(c(), &pearl, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["5x5de", "6x5dt", "5x8de", "9x6dt", "7x7den", "9x9dtn"] {
            for seed in 0..3 {
                compare(c(), &pearl, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn params_match_c() {
        for text in ["8x8dt", "6", "5x9de", "7x6dtn", "10x10d", "10x10dx", "6x6n", "9x4dn", "12dt", "0x0", ""]
        {
            let p = params(text);
            for full in [false, true] {
                let c_text: String = with_c_params(text, |cp| unsafe {
                    let t = c().0.encode_params.unwrap()(cp, full);
                    let out = CStr::from_ptr(t).to_str().unwrap().into();
                    free(t as *mut c_void);
                    out
                });
                assert_eq!(Pearl::encode_params(&p, full), c_text, "{text} {full}");
            }
        }
        assert_eq!(params("7x6dtn"), Params { w: 7, h: 6, difficulty: DIFF_TRICKY, nosolve: true });
        assert_eq!(Pearl::fetch_preset(0).unwrap().0, "6x6 Easy");
        assert_eq!(Pearl::fetch_preset(7).unwrap().0, "12x8 Tricky");
        assert!(Pearl::fetch_preset(8).is_none() && Pearl::fetch_preset(-1).is_none());
        assert_eq!(Pearl::configure(&params("7x6dtn")).len(), 4);
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "6x6de",
            "5x5de",
            "5x5dt",
            "5x6dt",
            "6x5dt",
            "4x8",
            "8x4",
            "0x0",
            "-3x7",
            "50000x50000",
            "46341x46341",
        ] {
            for full in [false, true] {
                let ours = Pearl::validate_params(&params(p), full).map(|e| e.to_str().unwrap().into());
                assert_eq!(ours, c_validate_params(p, full), "{p}");
            }
        }
        let odd = Params { w: 6, h: 6, difficulty: 2, nosolve: false };
        assert_eq!(Pearl::validate_params(&odd, true), Some(c"Unknown difficulty level"));
    }

    #[test]
    fn validate_desc_matches_c() {
        for (p, desc) in [
            ("5x5", "y"),
            ("5x5", "x"),
            ("5x5", "z"),
            ("5x5", "xB"),
            ("5x5", "BWBWBaWbBcWdBf"),
            ("5x5", "WWWWWBBBBBWWWWWBBBBBWWWWW"),
            ("5x5", "WWWWWBBBBBWWWWWBBBBBWWWWWB"),
            ("5x5", "l5l"),
            ("5x5", "lXl"),
            ("5x5", "l l"),
            ("5x5", ""),
            ("6x6", "zj"),
            ("6x6", "zzzz"),
        ] {
            let ours = Pearl::validate_desc(&params(p), desc.as_bytes()).map(|e| e.to_str().unwrap().into());
            assert_eq!(ours, c_validate_desc(p, desc.as_bytes()), "{p} {desc}");
        }
    }

    /// The moves that draw a solution, a line at a time.
    fn drawn(p: &str, aux: &str) -> Vec<String> {
        let w = params(p).w as usize;
        let mut moves = Vec::new();
        for (i, c) in aux.bytes().enumerate() {
            let l = (c as char).to_digit(16).unwrap();
            let (x, y) = (i % w, i / w);
            if l & R != 0 {
                moves.push(format!("F{R},{x},{y};F{L},{},{y}", x + 1));
            }
            if l & D != 0 {
                moves.push(format!("F{D},{x},{y};F{U},{x},{}", y + 1));
            }
        }
        moves
    }

    /// The move Solve makes of a solution on an empty board.
    fn replaced(p: &str, aux: &str) -> String {
        let w = params(p).w as usize;
        let mut mv = String::from("S");
        for (i, c) in aux.bytes().enumerate().filter(|&(_, c)| c != b'0') {
            mv += &format!(";R{},{},{}", (c as char).to_digit(16).unwrap(), i % w, i / w);
        }
        mv
    }

    #[test]
    fn solve_matches_c() {
        for p in ["5x5de", "6x6dt", "8x8de", "10x8dt"] {
            let (desc, aux) = rust_desc(p, "solve");
            let ours = rust_solve(p, &desc, &[]).unwrap();
            assert_eq!(Ok(&ours), c_solve(p, &desc, &[]).as_ref(), "{p}");
            // It is the loop the generator had in mind,
            let all = drawn(p, &aux);
            assert_eq!(ours, replaced(p, &aux));
            // and from part of the way there, or from a mistake, it is
            // what is left to change.
            let part: Vec<&str> = all.iter().take(all.len() / 2).map(String::as_str).collect();
            let rest = rust_solve(p, &desc, &part).unwrap();
            assert_eq!(Ok(&rest), c_solve(p, &desc, &part).as_ref(), "{p}");
            assert!(rest.len() < ours.len());
            let mut state = game(p, &desc);
            for mv in &part {
                state = played(&state, mv);
            }
            assert!(played(&state, &rest).completed);
            let wrong = ["F1,0,0;F4,1,0", "M8,2,2;M2,2,3", "F1,0,0;F4,1,0"];
            assert_eq!(rust_solve(p, &desc, &wrong), c_solve(p, &desc, &wrong), "{p}");
            // With the solution to hand, that is used.
            let state = game(p, &desc);
            assert_eq!(Pearl::solve(&state, &state, Some(aux.as_bytes())).unwrap(), ours);
            let solved = played(&state, &ours);
            assert!(solved.completed && solved.used_solve && Pearl::status(&solved) == 1);
        }
    }

    #[test]
    fn solve_says_when_it_cannot() {
        // Clues that cannot be met.
        let none = "BBBBBBBBBBBBBBBBBBBBBBBBB";
        assert_eq!(rust_solve("5x5", none, &[]), Err("Unable to find solution".into()));
        assert_eq!(rust_solve("5x5", none, &[]), c_solve("5x5", none, &[]));
        // A solution that is not one is refused.
        let state = game("5x5", "y");
        assert_eq!(Pearl::solve(&state, &state, Some(b"0123")), Err(c"invalid char in aux"));
        assert_eq!(Pearl::solve(&state, &state, Some(&[b'G'; 25])), Err(c"invalid char in aux"));
    }

    #[test]
    fn solve_leaves_a_puzzle_it_cannot_finish_empty() {
        // No clues: any loop will do, and the solver cannot choose. The
        // C answers with the board as it was at the start, and so does
        // this.
        let moves = ["F1,0,0;F4,1,0", "F8,1,0;F2,1,1"];
        let ours = rust_solve("5x5", "y", &moves);
        assert_eq!(ours, Ok("S;R0,0,0;R0,1,0;R0,1,1".into()));
        assert_eq!(ours, c_solve("5x5", "y", &moves));
        assert_eq!(rust_solve("5x5", "y", &[]), Ok("S".into()));
    }

    const MOVES: [&str; 14] = [
        "F1,0,0;F4,1,0",
        "F8,1,0;F2,1,1",
        "M1,2,2;M4,3,2",
        "L8,3,3;L2,3,4",
        "L8,3,3;L2,3,4",
        "N8,3,3;N2,3,4",
        "N1,0,0;N4,1,0",
        "R12,4,0;R2,4,1;R1,3,0",
        "R0,4,0;R0,4,1;R0,3,0",
        "M1,0,3;M4,1,3;F8,0,3;F2,0,4",
        "M1,0,3;M4,1,3",
        "H",
        "F1,3,3;F4,4,3;H",
        "S",
    ];

    #[test]
    fn moves_match_c() {
        for (p, seed) in [("5x5de", "a"), ("6x6dt", "b"), ("7x5de", "c")] {
            let (desc, aux) = rust_desc(p, seed);
            let ours = rust_play(p, &desc, &MOVES);
            assert_eq!(ours, c_play(p, &desc, &MOVES), "{p}");
            assert_eq!(ours.map(|boards| boards.len()), Ok(MOVES.len() + 1), "{p}");
            // Drawing the loop a square at a time, with errors on the
            // way, ends in a finished puzzle.
            let all = drawn(p, &aux);
            let all: Vec<&str> = all.iter().map(String::as_str).collect();
            let ours = rust_play(p, &desc, &all).unwrap();
            assert_eq!(Ok(&ours), c_play(p, &desc, &all).as_ref(), "{p}");
            assert_eq!(ours.last().unwrap().1, 1);
            assert!(ours[..ours.len() - 1].iter().all(|(_, status)| *status == 0));
        }
    }

    #[test]
    fn bad_moves_match_c() {
        for mv in [
            "",
            "X",
            "F",
            "F1",
            "F1,0",
            "F1,0,",
            "F1,0,0",
            "L8,3,3",
            "R3,2,2",
            "R9,4,0;R4,4,1",
            "F1,0,0;",
            "F1,0,0;F4,1,0;",
            "F1,0,0;;F4,1,0",
            "F1,0,0F4,1,0",
            "F1,0,0 ;F4,1,0",
            "F16,0,0",
            "F-1,0,0",
            "F0,0,0",
            "F1,5,0",
            "F1,0,5",
            "F1,-1,0",
            "F4,0,0",
            "F2,0,0",
            "F1,4,0",
            "F8,0,4",
            "M1,0,0",
            "M16,0,0",
            "M1,0,0;M4,1,0;F1,0,0;F4,1,0",
            "F1,0,0;F4,1,0;M1,0,0;M4,1,0",
            "L1,0,0;L4,1,0;L1,0,0;L4,1,0",
            "N1,0,0",
            "R15,2,2;R4,3,2;R1,1,2;R2,2,3;R8,2,1",
            "R15,0,0",
            "R1,0,0;R4,1,0",
            "S",
            "S;",
            "SS",
            "S;S",
            "SF1,0,0;F4,1,0",
            "H",
            "H;",
            "HH",
            "H;H",
            "H;F1,0,0;F4,1,0",
            "HF1,0,0",
            "f1,0,0;f4,1,0",
            "F 1,0,0;F4,1,0",
            "F+1,0,0;F4,1,0",
            "F1,0,0;F4,1,0x",
        ] {
            for (p, desc) in [("5x5", "y"), ("5x5", "BfWdBaWcBcWb")] {
                assert_eq!(rust_play(p, desc, &[mv]), c_play(p, desc, &[mv]), "{mv:?} on {desc}");
            }
        }
    }

    fn ui_for(state: &State) -> Ui {
        let mut ui = Pearl::new_ui(Some(state));
        ui.cursor_active = false;
        ui.gui_style = GuiStyle::Masyu;
        ui
    }

    fn drawstate(state: &State) -> DrawState {
        let sz = state.lines.len();
        DrawState {
            halfsz: 15,
            started: false,
            w: state.shared.w,
            h: state.shared.h,
            lflags: vec![0; sz],
            draglines: vec![0; sz],
        }
    }

    /// The middle of a square, at the size of `drawstate`.
    fn mid(x: i32) -> i32 {
        30 + 31 * x
    }

    #[test]
    fn sizes_follow_the_style() {
        let p = params("8x6");
        assert_eq!(Pearl::compute_size(&p, 31, None), (8 * 31 + 30, 6 * 31 + 30));
        // (An even size is one less.)
        assert_eq!(Pearl::compute_size(&p, 32, None), (8 * 31 + 30, 6 * 31 + 30));
        let state = game("8x6", "zv");
        let mut ui = ui_for(&state);
        assert_eq!(Pearl::compute_size(&p, 31, Some(&ui)), (8 * 31 + 30, 6 * 31 + 30));
        let prefs = Pearl::get_prefs(&ui);
        assert!(matches!(prefs[..], [ConfigItem::Choices { selected: 0, .. }]));
        ui.gui_style = GuiStyle::Loopy;
        assert_eq!(Pearl::compute_size(&p, 31, Some(&ui)), (8 * 31 + 6, 6 * 31 + 6));
        assert!(matches!(Pearl::get_prefs(&ui)[..], [ConfigItem::Choices { selected: 1, .. }]));

        let lay = Layout { halfsz: 15, style: GuiStyle::Masyu };
        assert_eq!((lay.tile(), lay.border(), lay.border_width()), (31, 15, 1));
        assert_eq!((lay.coord(2), lay.centered_coord(2)), (77, mid(2)));
        assert_eq!(
            (lay.fromcoord(14), lay.fromcoord(15), lay.fromcoord(45), lay.fromcoord(46)),
            (-1, 0, 0, 1)
        );
        let lay = Layout { halfsz: 32, style: GuiStyle::Loopy };
        assert_eq!((lay.tile(), lay.border(), lay.border_width()), (65, 8, 2));
    }

    #[test]
    fn the_mouse_draws_lines_and_marks() {
        use ffi::{LEFT_BUTTON, LEFT_DRAG, LEFT_RELEASE, RIGHT_BUTTON, RIGHT_RELEASE};
        let s = game("5x5", "y");
        let ds = drawstate(&s);
        let mut ui = ui_for(&s);
        let go =
            |s: &State, ui: &mut Ui, x: i32, y: i32, b: i32| Pearl::interpret_move(s, ui, Some(&ds), x, y, b);
        let drag = |s: &State, ui: &mut Ui, path: &[(i32, i32)]| {
            assert_eq!(go(s, ui, mid(path[0].0), mid(path[0].1), LEFT_BUTTON), Move::UiUpdate);
            for &(x, y) in &path[1..] {
                assert_eq!(go(s, ui, mid(x), mid(y), LEFT_DRAG), Move::UiUpdate);
            }
            let (x, y) = path[path.len() - 1];
            go(s, ui, mid(x), mid(y), LEFT_RELEASE)
        };

        // A drag from square to square draws a line.
        assert_eq!(go(&s, &mut ui, mid(0), mid(0), LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.ndragcoords, 0);
        go(&s, &mut ui, mid(1), mid(0), LEFT_DRAG);
        go(&s, &mut ui, mid(2), mid(0), LEFT_DRAG);
        assert_eq!(ui.ndragcoords, 3);
        // Back to a square it has been through takes it back there,
        go(&s, &mut ui, mid(1), mid(0), LEFT_DRAG);
        assert_eq!(ui.ndragcoords, 2);
        // several squares in a line are all taken,
        go(&s, &mut ui, mid(1), mid(3), LEFT_DRAG);
        assert_eq!(ui.ndragcoords, 5);
        // and anywhere else, or off the grid, is ignored.
        go(&s, &mut ui, mid(3), mid(4), LEFT_DRAG);
        go(&s, &mut ui, 3, mid(3), LEFT_DRAG);
        go(&s, &mut ui, mid(1), mid(3), LEFT_DRAG);
        assert_eq!(ui.ndragcoords, 5);
        assert_eq!(
            go(&s, &mut ui, mid(1), mid(3), LEFT_RELEASE),
            Move::Make("F1,0,0;F4,1,0;F8,1,0;F2,1,1;F8,1,1;F2,1,2;F8,1,2;F2,1,3".into())
        );
        assert_eq!(ui.ndragcoords, -1);
        assert_eq!(go(&s, &mut ui, mid(1), mid(3), LEFT_DRAG), Move::Unused);
        assert_eq!(go(&s, &mut ui, mid(1), mid(3), LEFT_RELEASE), Move::Unused);

        // A drag that sets out along a line rubs it out, until it comes
        // to where there is none; one that sets out where there is none
        // only draws.
        let t = played(&s, "F1,0,0;F4,1,0;F8,1,0;F2,1,1");
        assert_eq!(drag(&t, &mut ui, &[(0, 0), (1, 0)]), Move::Make("F1,0,0;F4,1,0".into()));
        assert_eq!(
            drag(&t, &mut ui, &[(0, 0), (1, 0), (1, 1)]),
            Move::Make("F1,0,0;F4,1,0;F8,1,0;F2,1,1".into())
        );
        assert_eq!(
            drag(&t, &mut ui, &[(0, 0), (1, 0), (2, 0)]),
            Move::Make("F1,0,0;F4,1,0;F1,1,0;F4,2,0".into())
        );
        assert_eq!(drag(&t, &mut ui, &[(2, 0), (1, 0), (0, 0)]), Move::Make("F4,2,0;F1,1,0".into()));
        assert_eq!(drag(&t, &mut ui, &[(2, 0), (1, 0), (1, 1)]), Move::Make("F4,2,0;F1,1,0".into()));
        assert_eq!(
            drag(&t, &mut ui, &[(1, 1), (1, 0), (0, 0)]),
            Move::Make("F2,1,1;F8,1,0;F4,1,0;F1,0,0".into())
        );

        // A whole loop can be drawn in one go, back to where it began.
        assert_eq!(go(&s, &mut ui, mid(0), mid(0), LEFT_BUTTON), Move::UiUpdate);
        for (x, y) in [(1, 0), (1, 1), (0, 1), (0, 0)] {
            go(&s, &mut ui, mid(x), mid(y), LEFT_DRAG);
        }
        assert_eq!(ui.ndragcoords, 5);
        let Move::Make(mv) = go(&s, &mut ui, mid(0), mid(0), LEFT_RELEASE) else { panic!() };
        assert_eq!(mv, "F1,0,0;F4,1,0;F8,1,0;F2,1,1;F4,1,1;F1,0,1;F2,0,1;F8,0,0");
        assert!(played(&s, &mv).completed);

        // A click near an edge of a square draws or rubs out the line
        // across it; the other button, a mark for no line.
        let click = |s: &State, ui: &mut Ui, x: i32, y: i32, right: bool| {
            let (down, up) = if right { (RIGHT_BUTTON, RIGHT_RELEASE) } else { (LEFT_BUTTON, LEFT_RELEASE) };
            assert_eq!(go(s, ui, x, y, down), Move::UiUpdate);
            // (Where the button comes up does not matter.)
            go(s, ui, x + 2, y - 1, up)
        };
        assert_eq!(click(&s, &mut ui, mid(1) + 10, mid(1), false), Move::Make("F1,1,1;F4,2,1".into()));
        assert_eq!(click(&s, &mut ui, mid(1) - 10, mid(1) + 3, false), Move::Make("F4,1,1;F1,0,1".into()));
        assert_eq!(click(&s, &mut ui, mid(1) + 3, mid(1) - 10, false), Move::Make("F2,1,1;F8,1,0".into()));
        assert_eq!(click(&s, &mut ui, mid(1), mid(1) + 8, true), Move::Make("M8,1,1;M2,1,2".into()));
        assert_eq!(click(&s, &mut ui, mid(1) + 14, mid(1) + 1, true), Move::Make("M1,1,1;M4,2,1".into()));
        // The middle of a square does nothing, nor the edge of the grid.
        assert_eq!(click(&s, &mut ui, mid(1) + 6, mid(1) - 6, false), Move::UiUpdate);
        assert_eq!(click(&s, &mut ui, mid(1) + 7, mid(1) - 6, false), Move::Make("F1,1,1;F4,2,1".into()));
        assert_eq!(click(&s, &mut ui, mid(0) - 10, mid(2), false), Move::UiUpdate);
        assert_eq!(click(&s, &mut ui, mid(4), mid(4) + 10, true), Move::UiUpdate);
        // A press off the grid ends anything in progress.
        go(&s, &mut ui, mid(2), mid(2), LEFT_BUTTON);
        assert_eq!(go(&s, &mut ui, 2, mid(2), LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.ndragcoords, -1);
        assert_eq!(go(&s, &mut ui, 2, mid(2), LEFT_RELEASE), Move::Unused);

        // No line over a mark, no mark over a line; and a drag stops at
        // a mark.
        let m = played(&s, "M1,1,1;M4,2,1;F8,3,3;F2,3,4");
        assert_eq!(click(&m, &mut ui, mid(1) + 10, mid(1), false), Move::UiUpdate);
        assert_eq!(click(&m, &mut ui, mid(2) - 10, mid(1), false), Move::UiUpdate);
        assert_eq!(click(&m, &mut ui, mid(1) + 10, mid(1), true), Move::Make("M1,1,1;M4,2,1".into()));
        assert_eq!(click(&m, &mut ui, mid(3), mid(3) + 10, true), Move::UiUpdate);
        assert_eq!(click(&m, &mut ui, mid(3), mid(3) + 10, false), Move::Make("F8,3,3;F2,3,4".into()));
        assert_eq!(drag(&m, &mut ui, &[(0, 1), (4, 1)]), Move::Make("F1,0,1;F4,1,1".into()));
        assert_eq!(drag(&m, &mut ui, &[(4, 1), (0, 1)]), Move::Make("F4,4,1;F1,3,1;F4,3,1;F1,2,1".into()));

        // The mouse puts the keyboard's cursor away.
        ui.cursor_active = true;
        go(&s, &mut ui, mid(2), mid(2), LEFT_BUTTON);
        assert!(!ui.cursor_active);
    }

    #[test]
    fn the_keyboard_draws_lines_and_marks() {
        use ffi::{
            CURSOR_DOWN, CURSOR_LEFT, CURSOR_RIGHT, CURSOR_SELECT, CURSOR_SELECT2, CURSOR_UP, MOD_CTRL,
            MOD_SHFT,
        };
        let s = game("5x5", "y");
        let ds = drawstate(&s);
        let mut ui = ui_for(&s);
        let key = |s: &State, ui: &mut Ui, b: i32| Pearl::interpret_move(s, ui, Some(&ds), 0, 0, b);
        let label = |ui: &Ui, b: i32| Pearl::current_key_label(ui, &s, b).to_str().unwrap();

        // The first key only shows the cursor.
        assert_eq!(Pearl::cursor_location(&ui, &ds, &s, &params("5x5")), None);
        assert_eq!((label(&ui, CURSOR_SELECT), label(&ui, CURSOR_SELECT2)), ("", ""));
        assert_eq!(key(&s, &mut ui, CURSOR_RIGHT), Move::UiUpdate);
        assert!(ui.cursor_active && (ui.curx, ui.cury) == (0, 0));
        assert_eq!(key(&s, &mut ui, CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!((ui.curx, ui.cury), (1, 0));
        assert_eq!(Pearl::cursor_location(&ui, &ds, &s, &params("5x5")), Some((46, 15, 31, 31)));
        ui.cursor_active = false;
        assert_eq!(key(&s, &mut ui, CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cursor_active && ui.ndragcoords == -1);
        ui.cursor_active = false;
        assert_eq!(key(&s, &mut ui, CURSOR_SELECT2), Move::UiUpdate);
        assert!(ui.cursor_active && ui.ndragcoords == -1);

        // Select starts a line, the arrows carry it on, and Select ends
        // it.
        assert_eq!((label(&ui, CURSOR_SELECT), label(&ui, CURSOR_SELECT2)), ("Start", ""));
        assert_eq!(key(&s, &mut ui, CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(ui.ndragcoords, 0);
        assert_eq!((label(&ui, CURSOR_SELECT), label(&ui, CURSOR_SELECT2)), ("Stop", "Cancel"));
        key(&s, &mut ui, CURSOR_DOWN);
        key(&s, &mut ui, CURSOR_DOWN);
        assert_eq!((ui.curx, ui.cury, ui.ndragcoords), (1, 2, 3));
        // (While it is going on, no marks.)
        assert_eq!(key(&s, &mut ui, CURSOR_DOWN | MOD_CTRL), Move::NoEffect);
        assert_eq!(key(&s, &mut ui, CURSOR_DOWN | MOD_SHFT), Move::NoEffect);
        assert_eq!(key(&s, &mut ui, CURSOR_SELECT), Move::Make("F8,1,0;F2,1,1;F8,1,1;F2,1,2".into()));
        assert_eq!(ui.ndragcoords, -1);

        // Select twice on one square is a click in the middle of it.
        key(&s, &mut ui, CURSOR_SELECT);
        assert_eq!(key(&s, &mut ui, CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(ui.ndragcoords, -1);

        // The other Select, Escape and Backspace call a line off.
        for cancel in [CURSOR_SELECT2, 27, 8] {
            key(&s, &mut ui, CURSOR_SELECT);
            key(&s, &mut ui, CURSOR_DOWN);
            assert_eq!(ui.ndragcoords, 2);
            assert_eq!(key(&s, &mut ui, cancel), Move::UiUpdate);
            assert_eq!(ui.ndragcoords, -1);
            assert_eq!(key(&s, &mut ui, cancel), Move::NoEffect);
            key(&s, &mut ui, CURSOR_UP);
        }
        assert_eq!((ui.curx, ui.cury), (1, 2));

        // Ctrl and an arrow draws a line that way and goes with it;
        // Shift, a mark, and stays; both, a line, and stays.
        assert_eq!(key(&s, &mut ui, CURSOR_RIGHT | MOD_CTRL), Move::Make("F1,1,2;F4,2,2".into()));
        assert_eq!((ui.curx, ui.cury), (2, 2));
        assert_eq!(key(&s, &mut ui, CURSOR_RIGHT | MOD_SHFT), Move::Make("M1,2,2;M4,3,2".into()));
        assert_eq!((ui.curx, ui.cury), (2, 2));
        assert_eq!(key(&s, &mut ui, CURSOR_UP | MOD_CTRL | MOD_SHFT), Move::Make("F2,2,2;F8,2,1".into()));
        assert_eq!((ui.curx, ui.cury), (2, 2));
        // Not over what is there of the other kind, nor off the grid.
        let m = played(&s, "M1,2,2;M4,3,2;F4,2,2;F1,1,2");
        assert_eq!(key(&m, &mut ui, CURSOR_RIGHT | MOD_CTRL), Move::UiUpdate);
        assert_eq!(key(&m, &mut ui, CURSOR_LEFT | MOD_SHFT), Move::UiUpdate);
        assert_eq!((ui.curx, ui.cury), (2, 2));
        assert_eq!(key(&m, &mut ui, CURSOR_LEFT | MOD_CTRL), Move::Make("F4,2,2;F1,1,2".into()));
        assert_eq!((ui.curx, ui.cury), (1, 2));
        key(&s, &mut ui, CURSOR_LEFT);
        assert_eq!(key(&s, &mut ui, CURSOR_LEFT | MOD_CTRL), Move::UiUpdate);
        assert_eq!(key(&s, &mut ui, CURSOR_LEFT), Move::UiUpdate);
        assert_eq!((ui.curx, ui.cury), (0, 2));

        // A line drawn by keyboard stops at a mark as one drawn by
        // mouse does.
        key(&m, &mut ui, CURSOR_RIGHT);
        key(&m, &mut ui, CURSOR_RIGHT);
        key(&m, &mut ui, CURSOR_SELECT);
        key(&m, &mut ui, CURSOR_RIGHT);
        assert_eq!((ui.curx, ui.cury, ui.ndragcoords), (3, 2, 1));
        key(&m, &mut ui, CURSOR_SELECT2);

        // The hint, and keys that mean nothing.
        assert_eq!(key(&s, &mut ui, b'h' as i32), Move::Make("H".into()));
        assert_eq!(key(&s, &mut ui, b'H' as i32), Move::Make("H".into()));
        assert_eq!(key(&s, &mut ui, b'x' as i32), Move::Unused);

        Pearl::set_cursor_visibility(&mut ui, false);
        assert!(!ui.cursor_active);
    }

    #[test]
    fn keyboard_play_matches_c() {
        use ffi::{
            CURSOR_DOWN as D, CURSOR_LEFT as L, CURSOR_RIGHT as R, CURSOR_SELECT as A, CURSOR_SELECT2 as B,
            CURSOR_UP as U, MOD_CTRL as C, MOD_SHFT as S,
        };
        let keys = [
            R,
            A,
            R,
            R,
            D,
            A,
            D,
            A,
            A,
            B,
            R | C,
            D | C,
            D | S,
            L | C | S,
            A,
            U,
            U,
            L,
            B,
            B,
            A,
            D,
            D,
            R,
            R,
            U,
            A,
            L | S,
            U | S,
            R | C,
            R | C,
            R | C,
            R | C,
            D | C,
            D | C,
            D | C,
            D | C,
            D | C,
            L | C,
            27,
            A,
            L,
            L,
            8,
            8,
            A,
            L,
            L,
            L,
            U,
            U,
            U,
            U,
            R,
            A,
            b'h' as i32,
            U | C,
            L | C,
            D | S,
            R | S,
            R | S,
            A,
            R,
            D,
            L,
            U,
            A,
        ];
        for p in ["5x5de", "6x6dt", "8x8de"] {
            let mut a = Session::new(c(), Some(p), "keys");
            let mut b = Session::new(&pearl, Some(p), "keys");
            for (i, &key) in keys.iter().enumerate() {
                a.key(0, 0, key);
                b.key(0, 0, key);
                // And now and then the mouse.
                if i % 9 == 8 {
                    let i = i as i32;
                    for (n, button) in [
                        ffi::LEFT_BUTTON,
                        ffi::LEFT_DRAG,
                        ffi::LEFT_DRAG,
                        ffi::LEFT_RELEASE,
                        ffi::RIGHT_BUTTON,
                        ffi::RIGHT_RELEASE,
                    ]
                    .into_iter()
                    .enumerate()
                    {
                        let (x, y) = (mid(i % 5) + (n as i32 % 3) * 31, mid(i % 4) + 9 + (n as i32 / 2) * 20);
                        a.key(x, y, button);
                        b.key(x, y, button);
                    }
                }
            }
            a.solve();
            b.solve();
            assert_same(p, &a.transcript(), &b.transcript());
        }
    }

    /// A drag on a board of six squares each way that, by going over
    /// squares it has been through, comes to more squares than the
    /// board has.
    const LONG_DRAG: [(i32, i32); 20] = [
        (0, 0),
        (5, 0),
        (5, 2),
        (0, 2),
        (0, 4),
        (5, 4),
        (5, 5),
        (4, 5),
        (4, 3),
        (4, 1),
        (3, 1),
        (3, 3),
        (3, 5),
        (2, 5),
        (2, 3),
        (2, 1),
        (1, 1),
        (1, 3),
        (1, 5),
        (0, 5),
    ];

    #[test]
    fn a_drag_stops_when_its_list_is_full() {
        let s = game("6x6", "zj");
        let ds = drawstate(&s);
        let mut ui = ui_for(&s);
        let mut go =
            |x: i32, y: i32, b: i32| Pearl::interpret_move(&s, &mut ui, Some(&ds), mid(x), mid(y), b);
        go(0, 0, ffi::LEFT_BUTTON);
        for &(x, y) in &LONG_DRAG[1..] {
            go(x, y, ffi::LEFT_DRAG);
        }
        let Move::Make(mv) = go(0, 5, ffi::LEFT_RELEASE) else { panic!() };
        assert_eq!(ui.dragcoords.len(), 38);
        // The squares up to (1, 1) fill the list; (1, 3) is two more.
        assert!(mv.ends_with(";F4,2,1;F1,1,1"), "{mv}");
        assert!(Pearl::execute_move(&s, mv.as_bytes()).is_some());

        // And the C, which wrote past the end of its list here, now
        // does the same.
        let mut a = Session::new(c(), Some("6x6de"), "long");
        let mut b = Session::new(&pearl, Some("6x6de"), "long");
        assert!(b.transcript().contains("tilesize 31"), "{}", b.transcript());
        for (i, &(x, y)) in LONG_DRAG.iter().enumerate() {
            let button = if i == 0 { ffi::LEFT_BUTTON } else { ffi::LEFT_DRAG };
            a.key(mid(x), mid(y), button);
            b.key(mid(x), mid(y), button);
        }
        a.key(mid(0), mid(5), ffi::LEFT_RELEASE);
        b.key(mid(0), mid(5), ffi::LEFT_RELEASE);
        assert_same("long drag", &a.transcript(), &b.transcript());

        // A loop through every square, back to its start, is one more
        // than the squares of the board, and that has room.
        let mut ui = ui_for(&s);
        let mut go =
            |x: i32, y: i32, b: i32| Pearl::interpret_move(&s, &mut ui, Some(&ds), mid(x), mid(y), b);
        go(0, 0, ffi::LEFT_BUTTON);
        let mut round = vec![(5, 0)];
        for y in 1..6 {
            round.extend(if y % 2 == 1 { [(5, y), (1, y)] } else { [(1, y), (5, y)] });
        }
        round.extend([(1, 5), (0, 5), (0, 0)]);
        for (x, y) in round {
            go(x, y, ffi::LEFT_DRAG);
        }
        let Move::Make(mv) = go(0, 0, ffi::LEFT_RELEASE) else { panic!() };
        let done = played(&s, &mv);
        assert!(done.completed && done.lines.iter().all(|&l| NBITS[l as usize] == 2));
    }

    #[test]
    fn finishing_is_noticed_once() {
        let p = "6x6dt";
        let (desc, aux) = rust_desc(p, "finish");
        let start = game(p, &desc);
        let all = drawn(p, &aux);
        let mut state = start.clone();
        for mv in &all[..all.len() - 1] {
            state = played(&state, mv);
        }
        assert!(!state.completed && Pearl::status(&state) == 0);
        let done = played(&state, &all[all.len() - 1]);
        assert!(done.completed && !done.used_solve && Pearl::status(&done) == 1);
        assert!(done.errors.iter().all(|&e| e == 0));
        let mut ui = ui_for(&start);
        assert_eq!(Pearl::flash_length(&state, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Pearl::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert_eq!(Pearl::flash_length(&done, &state, -1, &mut ui), 0.0);
        assert!(Pearl::changed_state(&mut ui, Some(&state), &done));
        assert!(!Pearl::changed_state(&mut ui, Some(&done), &done));
        assert!(!Pearl::changed_state(&mut ui, None, &done));
        // Not when it was Solve that finished it.
        let solved = played(&state, &Pearl::solve(&start, &state, None).unwrap());
        assert!(solved.completed && solved.used_solve);
        assert_eq!(Pearl::flash_length(&state, &solved, 1, &mut ui), 0.0);
        assert!(!Pearl::changed_state(&mut ui, Some(&state), &solved));
        // Marks do not get in the way of finishing.
        let marked = played(&state, "M1,0,0;M4,1,0");
        if let Some(done) = Pearl::execute_move(&marked, all[all.len() - 1].as_bytes()) {
            assert!(done.completed);
        }
    }

    #[test]
    fn mistakes_are_marked() {
        // A black clue in the corner, a white one beside it.
        let s = game("5x5", "BWw");
        assert!(s.errors.iter().all(|&e| e == 0));
        // Straight through a black clue.
        let t = played(&s, "R8,0,0;R10,0,1;R2,0,2");
        assert_eq!(t.errors[0], 0);
        let t = played(&s, "R5,1,0;R1,0,0;R4,2,0");
        assert_eq!(t.errors[1], 0);
        let t = played(&game("5x5", "fBr"), "R5,1,1;R1,0,1;R4,2,1");
        assert_eq!(t.errors[6], ERROR_CLUE);
        // A turn on a white clue.
        let t = played(&s, "R9,1,0;R4,2,0;R2,1,1");
        assert_eq!(t.errors[1], ERROR_CLUE);
        // A turn next to a black clue.
        let t = played(&s, "R9,0,0;R12,1,0;R2,0,1;R2,1,1");
        assert_eq!(t.errors[0], ERROR_CLUE);
        // A white clue with a straight on both sides.
        let t = played(&game("5x5", "bWv"), "R5,2,0;R5,1,0;R5,3,0;R1,0,0;R4,4,0");
        assert_eq!(t.errors[2], ERROR_CLUE);
        // Three lines at a square.
        let t = played(&s, "R13,2,2;R1,1,2;R4,3,2;R2,2,3");
        assert_eq!(t.errors[12], 13);
        assert!(!t.completed);
        // A second loop, the smaller.
        let small = "R9,0,0;R12,1,0;R3,0,1;R6,1,1";
        let large = "R9,2,2;R5,3,2;R12,4,2;R10,2,3;R10,4,3;R3,2,4;R5,3,4;R6,4,4";
        let t = played(&game("5x5", "y"), &format!("{small};{large}"));
        assert!(!t.completed);
        assert_eq!((t.errors[0], t.errors[1], t.errors[5], t.errors[6]), (9, 12, 3, 6));
        assert!(t.errors[10..].iter().all(|&e| e == 0));
    }

    /// The solver's verdict on a description at a level of difficulty,
    /// and the loop it found.
    fn solved(p: &str, desc: &str, diff: i32) -> (i32, String) {
        let state = game(p, desc);
        let mut lines = vec![0u8; state.lines.len()];
        let ret = pearl_solve(state.shared.w, state.shared.h, &state.shared.clues, &mut lines, diff, false);
        (ret, lines.iter().map(|&l| char::from_digit(l as u32, 16).unwrap().to_ascii_uppercase()).collect())
    }

    #[test]
    fn large_boards_are_made_at_the_difficulty_asked_for() {
        for (p, seeds) in [
            ("17x6de", 2),
            ("5x21dt", 2),
            ("21x5de", 2),
            ("11x10dt", 2),
            ("13x13de", 3),
            ("13x13dt", 3),
            ("29x5de", 2),
            ("6x25dt", 2),
            ("20x15de", 2),
            ("20x15dt", 2),
            ("30x30de", 1),
            ("30x30dt", 1),
        ] {
            let pr = params(p);
            for seed in 0..seeds {
                let seed = format!("large{seed}");
                let (desc, aux) = with_original_generators(false, || rust_desc(p, &seed));
                // The solver finds the loop the generator made, at the
                // level asked for and no lower.
                assert_eq!(solved(p, &desc, pr.difficulty), (1, aux.clone()), "{p} {seed}");
                if pr.difficulty > DIFF_EASY {
                    assert_eq!(solved(p, &desc, DIFF_EASY).0, 2, "{p} {seed}");
                }
                // The loop takes up most of the board.
                let on = aux.bytes().filter(|&c| c != b'0').count();
                assert!(on * 3 > aux.len() * 2, "{p} {seed}: {on} of {}", aux.len());
                // No white clue can be spared.
                let state = game(p, &desc);
                let mut clues = state.shared.clues.clone();
                let mut fast = Fast::new(pr.w, pr.h);
                let mut whites = 0;
                for i in 0..clues.len() {
                    if clues[i] == STRAIGHT {
                        whites += 1;
                        clues[i] = NOCLUE;
                        fast.load(&clues);
                        assert_eq!(fast.run(pr.difficulty), 2, "{p} {seed} clue {i}");
                        clues[i] = STRAIGHT;
                    }
                }
                assert!(whites > 0);
                // The same seed makes the same puzzle.
                assert_eq!(with_original_generators(false, || rust_desc(p, &seed)).0, desc);
            }
        }
    }

    #[test]
    fn the_original_generator_can_be_asked_for() {
        // 102 squares is the smallest board made the new way.
        let (p, seed) = ("17x6de", "original");
        let c_made = c_desc(p, seed);
        assert_eq!(with_original_generators(true, || rust_desc(p, seed)), c_made, "{p}");
        assert_ne!(with_original_generators(false, || rust_desc(p, seed)), c_made, "{p}");
        // 100 is made as the C makes it either way,
        let (p, seed) = ("10x10dt", "original");
        let c_made = c_desc(p, seed);
        assert_eq!(with_original_generators(false, || rust_desc(p, seed)), c_made, "{p}");
        assert_eq!(with_original_generators(true, || rust_desc(p, seed)), c_made, "{p}");
        // and so is any board that need not be soluble.
        let (p, seed) = ("20x20den", "original");
        assert_eq!(with_original_generators(false, || rust_desc(p, seed)), c_desc(p, seed), "{p}");
    }

    #[test]
    fn loops_are_single_and_fill_the_clues() {
        for (w, h) in [(5, 5), (6, 9), (12, 12), (25, 7), (40, 40)] {
            let mut rs = RandomState::new(format!("loop{w}x{h}").as_bytes());
            for _ in 0..4 {
                let grid = pearl_loopgen(w, h, &mut rs);
                // Every square on the loop has two ways out, each met
                // from the other side, and the loop is one.
                let on: Vec<usize> = (0..grid.len()).filter(|&i| grid[i] != 0).collect();
                let mut seen = 0;
                let (mut at, mut from) = (on[0], 0u32);
                loop {
                    let l = grid[at] as u32;
                    assert_eq!(NBITS[l as usize], 2);
                    let d = DIRS.into_iter().find(|&d| l & d != 0 && d != from).unwrap();
                    let (x, y) = (at as i32 % w + dx(d), at as i32 / w + dy(d));
                    assert!(x >= 0 && x < w && y >= 0 && y < h);
                    at = (y * w + x) as usize;
                    assert!(grid[at] as u32 & flip(d) != 0);
                    from = flip(d);
                    seen += 1;
                    if at == on[0] {
                        break;
                    }
                }
                assert_eq!(seen, on.len());
                // Its clues describe it: a state with those lines is
                // finished.
                let clues = maximal_clues(w, h, &grid);
                let mut state = Pearl::new_game(
                    &Params { w, h, difficulty: 0, nosolve: false },
                    encode_desc(&clues).as_bytes(),
                );
                state.lines.copy_from_slice(&grid);
                assert!(check_completion(&mut state, true) && state.completed);
                assert!(state.errors.iter().all(|&e| e == 0));
            }
        }
    }

    #[test]
    fn the_quick_solver_agrees_with_the_solver() {
        let mut outcomes = [[0; 3]; 2];
        for (p, n) in [("6x6", 40), ("8x8", 60), ("10x7", 40), ("12x12", 30), ("20x15", 12), ("30x30", 4)] {
            let pr = params(p);
            let (w, h) = (pr.w, pr.h);
            let mut rs = RandomState::new(p.as_bytes());
            let mut fast = Fast::new(w, h);
            for _ in 0..n {
                let grid = pearl_loopgen(w, h, &mut rs);
                let mut clues = maximal_clues(w, h, &grid);
                // With every clue, with more and more taken away, and
                // at the end with some put where they do not belong.
                for round in 0..8 {
                    for diff in 0..DIFFCOUNT {
                        let (ret, ws) = solve_workspace(w, h, &clues, diff);
                        fast.load(&clues);
                        assert_eq!(fast.run(diff), ret, "{p} {clues:?} {diff}");
                        outcomes[diff as usize][ret as usize] += 1;
                        if ret == 2 {
                            assert_eq!(fast.ws, ws, "{p} {clues:?} {diff}");
                        } else if ret == 1 {
                            for s in 0..clues.len() {
                                assert_eq!(fast.ws[fast.sq(s)], ws[fast.sq(s)], "{p} {clues:?} {diff}");
                            }
                        }
                    }
                    if round < 6 {
                        for _ in 0..(clues.len() / 12).max(1) << round.min(3) {
                            let i = rs.upto(clues.len() as c_ulong) as usize;
                            clues[i] = NOCLUE;
                        }
                    } else {
                        for _ in 0..2 {
                            let i = rs.upto(clues.len() as c_ulong) as usize;
                            clues[i] = 1 + rs.upto(2) as u8;
                        }
                    }
                }
            }
        }
        assert!(outcomes.iter().all(|o| o[0] > 20 && o[1] > 10 && o[2] > 100), "{outcomes:?}");
    }
}
