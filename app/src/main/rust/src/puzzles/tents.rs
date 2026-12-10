//! Tents: put a tent beside every tree, no two tents touching even at a
//! corner, with as many in each row and column as the numbers say.
//!
//! Ported from `tents.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::matching::matching;
use crate::random::RandomState;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;

const DIFF_EASY: i32 = 0;
const DIFF_TRICKY: i32 = 1;
const DIFFCOUNT: i32 = 2;
const DIFFNAMES: [&str; 2] = ["Easy", "Tricky"];
const DIFFCHARS: &[u8] = b"et";

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_GRASS: i32 = 2;
const COL_TREETRUNK: i32 = 3;
const COL_TREELEAF: i32 = 4;
const COL_TENT: i32 = 5;
const COL_ERROR: i32 = 6;
const COL_ERRTEXT: i32 = 7;
const COL_ERRTRUNK: i32 = 8;
const NCOLOURS: usize = 9;

const BLANK: u8 = 0;
const TREE: u8 = 1;
const TENT: u8 = 2;
const NONTENT: u8 = 3;
const MAGIC: u8 = 4;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    diff: i32,
}

const PRESETS: [(i32, i32, i32); 6] = [
    (8, 8, DIFF_EASY),
    (8, 8, DIFF_TRICKY),
    (10, 10, DIFF_EASY),
    (10, 10, DIFF_TRICKY),
    (15, 15, DIFF_EASY),
    (15, 15, DIFF_TRICKY),
];

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    grid: Vec<u8>,
    /// The numbers of tents in the columns, then in the rows.
    numbers: Rc<Vec<i32>>,
    completed: bool,
    used_solve: bool,
}

/// Up, left, right and down, which is the order of the squares beside a
/// square in the grid. Links are numbered from 1 in this order, and 0 is
/// no link.
const DIRS: [(i32, i32); 4] = [(0, -1), (-1, 0), (1, 0), (0, 1)];
const MAXDIR: usize = 5;

/// The link from the other end.
fn flip(d: usize) -> usize {
    MAXDIR - d
}

/// The squares beside `(x, y)` that are on the grid, with the direction
/// each is in.
fn beside(w: i32, h: i32, x: i32, y: i32) -> impl Iterator<Item = (usize, usize)> {
    (1..MAXDIR).filter_map(move |d| {
        let (x2, y2) = (x + DIRS[d - 1].0, y + DIRS[d - 1].1);
        (x2 >= 0 && x2 < w && y2 >= 0 && y2 < h).then(|| (d, (y2 * w + x2) as usize))
    })
}

/// What a row's number says of the row and of the rows either side: the
/// part of the solver that looks at every way of putting the tents the
/// row still needs into its blank squares.
///
/// The C does look at every way, which is more ways than can be gone
/// through once a row has a few dozen blank squares. Here the same
/// answers are had by counting from each end of the row instead.
struct Line {
    /// How many 64-bit words hold one set of numbers of tents.
    words: usize,
    /// The blank squares, as places along the row.
    locs: Vec<usize>,
    /// For each blank square, without a tent and then with one, the
    /// numbers of tents there can be in the row up to and including it.
    upto: Vec<u64>,
    /// And the numbers there can be up to it, counting the square itself
    /// only if it has a tent, given what must still fit after it.
    rest: Vec<u64>,
    /// What is true of each square of the row however the tents go
    /// (`MAGIC` where it is not a blank square), and of each square of
    /// the rows beside it: `NONTENT` if a tent is always next to it.
    main: Vec<u8>,
    side: Vec<u8>,
}

impl Line {
    fn new(max: usize) -> Line {
        Line {
            words: 1,
            locs: Vec::with_capacity(max),
            upto: Vec::new(),
            rest: Vec::new(),
            main: vec![MAGIC; max],
            side: vec![BLANK; max],
        }
    }

    fn upto(&self, j: usize, tent: bool) -> &[u64] {
        let at = (2 * j + tent as usize) * self.words;
        &self.upto[at..at + self.words]
    }

    fn rest(&self, j: usize, tent: bool) -> &[u64] {
        let at = (2 * j + tent as usize) * self.words;
        &self.rest[at..at + self.words]
    }

    /// Whether the tents can go so that the blank squares from `a` to
    /// `b`, which are at most three, have none.
    fn can_be_clear(&self, a: usize, b: usize) -> bool {
        self.upto(a, false).iter().zip(self.rest(b, false)).any(|(&x, &y)| x & y != 0)
    }

    /// Whether the tents can go so that blank square `j` has one.
    fn can_be_tent(&self, j: usize) -> bool {
        let (upto, rest) = (self.upto(j, true), self.rest(j, true));
        (0..self.words).any(|i| {
            let carried = if i > 0 { rest[i - 1] >> 63 } else { 0 };
            upto[i] & (rest[i] << 1 | carried) != 0
        })
    }

    /// Works out `main` and (if `sides`) `side` for a row of `len`
    /// squares whose blank squares are in `locs`, with `k` tents still to
    /// go in them. Says whether the tents can go in at all.
    fn look(&mut self, len: usize, k: i32, sides: bool) -> bool {
        let n = self.locs.len();
        // (The C sets out its first way with a tent in each of the first
        // `k` blank squares, which is all of them if there are fewer,
        // and none if `k` is less than nothing.)
        let k = k.clamp(0, n as i32) as usize;
        let words = k / 64 + 1;
        self.words = words;
        self.upto.clear();
        self.upto.resize(2 * n * words, 0);
        self.rest.clear();
        self.rest.resize(2 * n * words, 0);
        let top = k / 64;
        let mask = if k % 64 == 63 { !0 } else { (1u64 << (k % 64 + 1)) - 1 };

        self.upto[0] = 1;
        if k >= 1 {
            self.upto[words] = 2;
        }
        for j in 1..n {
            let adjacent = self.locs[j] == self.locs[j - 1] + 1;
            let (before, now) = self.upto.split_at_mut(2 * j * words);
            let (clear, tent) =
                (&before[(2 * j - 2) * words..(2 * j - 1) * words], &before[(2 * j - 1) * words..]);
            let mut carry = 0;
            for i in 0..words {
                now[i] = clear[i] | tent[i];
                let from = if adjacent { clear[i] } else { now[i] };
                now[words + i] = from << 1 | carry;
                carry = from >> 63;
            }
            now[words + top] &= mask;
        }

        let last = 2 * (n - 1) * words;
        self.rest[last + k / 64] = 1 << (k % 64);
        if k >= 1 {
            self.rest[last + words + (k - 1) / 64] = 1 << ((k - 1) % 64);
        }
        for j in (0..n - 1).rev() {
            let adjacent = self.locs[j + 1] == self.locs[j] + 1;
            let (now, after) = self.rest.split_at_mut(2 * (j + 1) * words);
            let now = &mut now[2 * j * words..];
            let (clear, tent) = (&after[..words], &after[words..2 * words]);
            let mut carry = 0;
            for i in (0..words).rev() {
                now[i] = clear[i] | tent[i];
                let from = if adjacent { clear[i] } else { now[i] };
                now[words + i] = from >> 1 | carry;
                carry = from << 63;
            }
        }

        self.main[..len].fill(MAGIC);
        for j in 0..n {
            self.main[self.locs[j]] = match (self.can_be_tent(j), self.can_be_clear(j, j)) {
                (true, false) => TENT,
                (false, true) => NONTENT,
                (true, true) => BLANK,
                (false, false) => MAGIC,
            };
        }
        if self.main[self.locs[0]] == MAGIC {
            return false;
        }

        if sides {
            // A square of a row beside this one has a tent next to it
            // unless the blank squares within one of it are all clear.
            let mut a = 0;
            for jj in 0..len {
                while a < n && self.locs[a] + 1 < jj {
                    a += 1;
                }
                let mut b = a;
                while b < n && self.locs[b] <= jj + 1 {
                    b += 1;
                }
                self.side[jj] = if a < b && !self.can_be_clear(a, b - 1) { NONTENT } else { BLANK };
            }
        }
        true
    }
}

/// What the solver works in, kept between one puzzle and the next.
struct Scratch {
    /// The link of each tree to its tent, and of each tent to its tree.
    links: Vec<u8>,
    line: Line,
}

impl Scratch {
    fn new(w: i32, h: i32) -> Scratch {
        Scratch { links: vec![0; (w * h) as usize], line: Line::new(w.max(h) as usize) }
    }
}

/// The solver. Gives 0 if the puzzle cannot be solved, 1 if `soln` is
/// its solution, and 2 if it got stuck, as it does when there is more
/// than one. Below `DIFF_EASY` it only ties tents to trees.
fn tents_solve(
    w: i32,
    h: i32,
    grid: &[u8],
    numbers: &[i32],
    soln: &mut [u8],
    sc: &mut Scratch,
    diff: i32,
) -> i32 {
    let at = |x: i32, y: i32| (y * w + x) as usize;
    sc.links.fill(0);
    soln.copy_from_slice(grid);

    loop {
        let mut done_something = false;

        // A tent with only one unattached tree beside it can be tied to
        // that tree.
        for y in 0..h {
            for x in 0..w {
                if soln[at(x, y)] != TENT || sc.links[at(x, y)] != 0 {
                    continue;
                }
                let mut linkd = 0;
                let mut several = false;
                for (d, p2) in beside(w, h, x, y) {
                    if soln[p2] == TREE && sc.links[p2] == 0 {
                        if linkd != 0 {
                            several = true;
                            break;
                        }
                        linkd = d;
                    }
                }
                if several {
                    continue;
                }
                if linkd == 0 {
                    return 0; // The tent has no tree.
                }
                let (x2, y2) = (x + DIRS[linkd - 1].0, y + DIRS[linkd - 1].1);
                sc.links[at(x, y)] = linkd as u8;
                sc.links[at(x2, y2)] = flip(linkd) as u8;
                done_something = true;
            }
        }
        if done_something {
            continue;
        }
        if diff < 0 {
            break;
        }

        // A blank square with no unmatched tree beside it has no tent.
        for y in 0..h {
            for x in 0..w {
                if soln[at(x, y)] == BLANK
                    && !beside(w, h, x, y).any(|(_, p2)| soln[p2] == TREE && sc.links[p2] == 0)
                {
                    soln[at(x, y)] = NONTENT;
                    done_something = true;
                }
            }
        }
        if done_something {
            continue;
        }

        // Nor has a blank square next to a tent, even at a corner.
        for y in 0..h {
            for x in 0..w {
                if soln[at(x, y)] != BLANK {
                    continue;
                }
                let mut imposs = false;
                for y2 in (y - 1).max(0)..(y + 2).min(h) {
                    for x2 in (x - 1).max(0)..(x + 2).min(w) {
                        imposs |= soln[at(x2, y2)] == TENT;
                    }
                }
                if imposs {
                    soln[at(x, y)] = NONTENT;
                    done_something = true;
                }
            }
        }
        if done_something {
            continue;
        }

        // A tree with only one square beside it that is blank or an
        // unattached tent has its tent there.
        for y in 0..h {
            for x in 0..w {
                if soln[at(x, y)] != TREE || sc.links[at(x, y)] != 0 {
                    continue;
                }
                let (mut linkd, mut linkd2, mut nd) = (0, 0, 0);
                for (d, p2) in beside(w, h, x, y) {
                    if soln[p2] == BLANK || (soln[p2] == TENT && sc.links[p2] == 0) {
                        if linkd != 0 {
                            linkd2 = d;
                        } else {
                            linkd = d;
                        }
                        nd += 1;
                    }
                }

                if nd == 0 {
                    return 0; // The tree has no tent.
                } else if nd == 1 {
                    let p2 = at(x + DIRS[linkd - 1].0, y + DIRS[linkd - 1].1);
                    soln[p2] = TENT;
                    sc.links[at(x, y)] = linkd as u8;
                    sc.links[p2] = flip(linkd) as u8;
                    done_something = true;
                } else if nd == 2
                    && (DIRS[linkd - 1].0 == 0) != (DIRS[linkd2 - 1].0 == 0)
                    && diff >= DIFF_TRICKY
                {
                    // With two places for the tent that meet at a corner,
                    // the other square next to both has none.
                    let p2 = at(
                        x + DIRS[linkd - 1].0 + DIRS[linkd2 - 1].0,
                        y + DIRS[linkd - 1].1 + DIRS[linkd2 - 1].1,
                    );
                    if soln[p2] == BLANK {
                        soln[p2] = NONTENT;
                        done_something = true;
                    }
                }
            }
        }
        if done_something {
            continue;
        }

        // The numbers round the edge: what is the same in a row or column
        // however the tents it still needs are put in it, none next to
        // another.
        for i in 0..w + h {
            let (start, step, len, mut start1, mut start2);
            if i < w {
                start = i;
                step = w;
                len = h;
                start1 = if i > 0 { start - 1 } else { -1 };
                start2 = if i + 1 < w { start + 1 } else { -1 };
            } else {
                start = (i - w) * w;
                step = 1;
                len = w;
                start1 = if i > w { start - w } else { -1 };
                start2 = if i + 1 < w + h { start + w } else { -1 };
            }
            if diff < DIFF_TRICKY {
                // Easy does not look at what a row does to the next.
                start1 = -1;
                start2 = -1;
            }

            let mut k = numbers[i as usize];
            let line = &mut sc.line;
            line.locs.clear();
            for j in 0..len {
                match soln[(start + j * step) as usize] {
                    TENT => k -= 1,
                    BLANK => line.locs.push(j as usize),
                    _ => {}
                }
            }
            if line.locs.is_empty() {
                continue;
            }

            if !line.look(len as usize, k, start1 >= 0 || start2 >= 0) {
                return 0; // They cannot be put in at all.
            }

            for j in 0..len {
                for (tstart, known) in [
                    (start, line.main[j as usize]),
                    (start1, line.side[j as usize]),
                    (start2, line.side[j as usize]),
                ] {
                    if tstart < 0 || known == MAGIC || known == BLANK {
                        continue;
                    }
                    let pos = (tstart + j * step) as usize;
                    if soln[pos] == BLANK {
                        soln[pos] = known;
                        done_something = true;
                    }
                }
            }
        }

        if !done_something {
            break;
        }
    }

    // Solved if every square is settled and every tree and tent tied.
    for i in 0..(w * h) as usize {
        if soln[i] == BLANK || (soln[i] != NONTENT && sc.links[i] == 0) {
            return 2;
        }
    }
    1
}

/// The solver again, for a grid that is known to have a solution, going
/// only where something has changed. It comes to what `tents_solve`
/// comes to, in another order: every rule says something true of all
/// solutions, and what a rule can say it can still say (or has been
/// said) when more is known, so the order they are tried in does not
/// change where they stop.
struct Quick {
    w: i32,
    h: i32,
    soln: Vec<u8>,
    links: Vec<u8>,
    /// The squares to look at again, and whether each is listed.
    squares: Vec<u32>,
    listed: Vec<bool>,
    /// The columns and rows to look at again, likewise.
    lines: Vec<u32>,
    line_listed: Vec<bool>,
    line: Line,
}

impl Quick {
    fn new(w: i32, h: i32) -> Quick {
        let wh = (w * h) as usize;
        Quick {
            w,
            h,
            soln: vec![BLANK; wh],
            links: vec![0; wh],
            squares: Vec::new(),
            listed: vec![false; wh],
            lines: Vec::new(),
            line_listed: vec![false; (w + h) as usize],
            line: Line::new(w.max(h) as usize),
        }
    }

    /// Lists a square and those next to it.
    fn touch(&mut self, i: usize) {
        let (w, h) = (self.w, self.h);
        let (x, y) = (i as i32 % w, i as i32 / w);
        for y2 in (y - 1).max(0)..(y + 2).min(h) {
            for x2 in (x - 1).max(0)..(x + 2).min(w) {
                let j = (y2 * w + x2) as usize;
                if !self.listed[j] {
                    self.listed[j] = true;
                    self.squares.push(j as u32);
                }
            }
        }
    }

    fn set(&mut self, i: usize, what: u8) {
        self.soln[i] = what;
        self.touch(i);
        for line in [i as i32 % self.w, self.w + i as i32 / self.w] {
            if !self.line_listed[line as usize] {
                self.line_listed[line as usize] = true;
                self.lines.push(line as u32);
            }
        }
    }

    fn link(&mut self, i: usize, d: usize) {
        let j = (i as i32 + DIRS[d - 1].0 + DIRS[d - 1].1 * self.w) as usize;
        self.links[i] = d as u8;
        self.links[j] = flip(d) as u8;
        self.touch(i);
        self.touch(j);
    }

    /// The rules for one square.
    fn look_at(&mut self, i: usize, diff: i32) {
        let (w, h) = (self.w, self.h);
        let (x, y) = (i as i32 % w, i as i32 / w);
        match self.soln[i] {
            TENT if self.links[i] == 0 => {
                let mut trees =
                    beside(w, h, x, y).filter(|&(_, p2)| self.soln[p2] == TREE && self.links[p2] == 0);
                if let (Some((d, _)), None) = (trees.next(), trees.next()) {
                    self.link(i, d);
                }
            }
            BLANK => {
                let tree = beside(w, h, x, y).any(|(_, p2)| self.soln[p2] == TREE && self.links[p2] == 0);
                let mut tent = false;
                for y2 in (y - 1).max(0)..(y + 2).min(h) {
                    for x2 in (x - 1).max(0)..(x + 2).min(w) {
                        tent |= self.soln[(y2 * w + x2) as usize] == TENT;
                    }
                }
                if !tree || tent {
                    self.set(i, NONTENT);
                }
            }
            TREE if self.links[i] == 0 => {
                let (mut linkd, mut linkd2, mut nd) = (0, 0, 0);
                for (d, p2) in beside(w, h, x, y) {
                    if self.soln[p2] == BLANK || (self.soln[p2] == TENT && self.links[p2] == 0) {
                        if linkd != 0 {
                            linkd2 = d;
                        } else {
                            linkd = d;
                        }
                        nd += 1;
                    }
                }
                if nd == 1 {
                    let p2 = (i as i32 + DIRS[linkd - 1].0 + DIRS[linkd - 1].1 * w) as usize;
                    if self.soln[p2] == BLANK {
                        self.set(p2, TENT);
                    }
                    self.link(i, linkd);
                } else if nd == 2
                    && (DIRS[linkd - 1].0 == 0) != (DIRS[linkd2 - 1].0 == 0)
                    && diff >= DIFF_TRICKY
                {
                    let p2 = (i as i32
                        + DIRS[linkd - 1].0
                        + DIRS[linkd2 - 1].0
                        + (DIRS[linkd - 1].1 + DIRS[linkd2 - 1].1) * w) as usize;
                    if self.soln[p2] == BLANK {
                        self.set(p2, NONTENT);
                    }
                }
            }
            _ => {}
        }
    }

    /// The rule for one column or row.
    fn look_along(&mut self, i: i32, numbers: &[i32], diff: i32) {
        let (w, h) = (self.w, self.h);
        let (start, step, len) = if i < w { (i, w, h) } else { ((i - w) * w, 1, w) };
        // The lines either side, if there are any and Tricky looks.
        let other = if i < w { 1 } else { w };
        let first = if i < w { i > 0 } else { i > w };
        let last = if i < w { i + 1 < w } else { i + 1 < w + h };
        let sides = diff >= DIFF_TRICKY;

        let mut k = numbers[i as usize];
        self.line.locs.clear();
        for j in 0..len {
            match self.soln[(start + j * step) as usize] {
                TENT => k -= 1,
                BLANK => self.line.locs.push(j as usize),
                _ => {}
            }
        }
        if self.line.locs.is_empty() || !self.line.look(len as usize, k, sides) {
            return;
        }
        for j in 0..len {
            let pos = start + j * step;
            let known = self.line.main[j as usize];
            if known == TENT || known == NONTENT {
                self.set(pos as usize, known);
            }
            if sides && self.line.side[j as usize] == NONTENT {
                if first && self.soln[(pos - other) as usize] == BLANK {
                    self.set((pos - other) as usize, NONTENT);
                }
                if last && self.soln[(pos + other) as usize] == BLANK {
                    self.set((pos + other) as usize, NONTENT);
                }
            }
        }
    }

    /// Solves as far as the rules go. Says whether that is all the way.
    fn solve(&mut self, grid: &[u8], numbers: &[i32], diff: i32) -> bool {
        let wh = grid.len();
        self.soln.copy_from_slice(grid);
        self.links.fill(0);
        self.squares.clear();
        self.squares.extend((0..wh as u32).rev());
        self.listed.fill(true);
        self.lines.clear();
        self.lines.extend((0..(self.w + self.h) as u32).rev());
        self.line_listed.fill(true);

        loop {
            if let Some(i) = self.squares.pop() {
                self.listed[i as usize] = false;
                self.look_at(i as usize, diff);
            } else if let Some(i) = self.lines.pop() {
                self.line_listed[i as usize] = false;
                self.look_along(i as i32, numbers, diff);
            } else {
                break;
            }
        }
        (0..wh).all(|i| self.soln[i] != BLANK && (self.soln[i] == NONTENT || self.links[i] != 0))
    }
}

/// How `Maker::mend` goes about it: a move for each so many places the
/// solver is stuck, up to so many moves at once, each judged by the
/// places within so far of it.
const MEND_SHARE: usize = 40;
const MEND_MOST: usize = 1000;
const MEND_REACH: i32 = 5;

/// What the generator works in.
struct Maker {
    w: i32,
    h: i32,
    ntrees: usize,
    grid: Vec<u8>,
    puzzle: Vec<u8>,
    soln: Vec<u8>,
    numbers: Vec<i32>,
    order: Vec<i32>,
    treemap: Vec<i32>,
    /// The tree each tent was given.
    tree_of: Vec<i32>,
    /// How many tents are on or next to each square, when that is being
    /// kept.
    near: Vec<i8>,
    sc: Scratch,
    quick: Quick,
}

impl Maker {
    fn new(w: i32, h: i32) -> Maker {
        let wh = (w * h) as usize;
        Maker {
            w,
            h,
            ntrees: wh / 5,
            grid: vec![BLANK; wh],
            puzzle: vec![BLANK; wh],
            soln: vec![BLANK; wh],
            numbers: vec![0; (w + h) as usize],
            order: vec![0; wh],
            treemap: vec![-1; wh],
            tree_of: vec![-1; wh],
            near: vec![0; wh],
            sc: Scratch::new(w, h),
            quick: Quick::new(w, h),
        }
    }

    /// Puts tents on an empty grid by trying the squares in a random
    /// order, taking each that is not next to a tent. Says whether they
    /// all went in.
    fn place_tents(&mut self, rs: &mut RandomState) -> bool {
        let (w, h) = (self.w, self.h);
        let wh = (w * h) as usize;
        for i in 0..wh {
            self.order[i] = i as i32;
        }
        self.grid.fill(BLANK);

        let mut j = self.ntrees;
        let mut i = 0;
        // Until all are placed, or there are not squares enough left to
        // try.
        while j > 0 && i + j <= wh {
            let which = i + rs.upto((wh - i) as _) as usize;
            self.order.swap(which, i);
            let (x, y) = (self.order[i] % w, self.order[i] / w);
            if !self.tent_near(x, y) {
                self.grid[self.order[i] as usize] = TENT;
                j -= 1;
            }
            i += 1;
        }
        j == 0
    }

    /// Whether there is a tent on or next to a square.
    fn tent_near(&self, x: i32, y: i32) -> bool {
        let (w, h) = (self.w, self.h);
        for y2 in (y - 1).max(0)..(y + 2).min(h) {
            for x2 in (x - 1).max(0)..(x + 2).min(w) {
                if self.grid[(y2 * w + x2) as usize] == TENT {
                    return true;
                }
            }
        }
        false
    }

    /// Gives each tent a tree beside it, no two the same, if that can be
    /// done.
    fn place_trees(&mut self, rs: &mut RandomState) -> bool {
        let (w, h) = (self.w, self.h);
        let wh = (w * h) as usize;
        // The squares a tree could go in, numbered as they are met going
        // through the tents in the order the squares were tried.
        self.treemap.fill(-1);
        let mut nr = 0;
        for &i in &self.order {
            if self.grid[i as usize] == TENT {
                for (_, p2) in beside(w, h, i % w, i / w) {
                    if self.treemap[p2] == -1 {
                        self.treemap[p2] = nr;
                        nr += 1;
                    }
                }
            }
        }

        let mut adj: Vec<Vec<i32>> = Vec::with_capacity(self.ntrees);
        for i in 0..wh {
            if self.grid[i] == TENT {
                adj.push(beside(w, h, i as i32 % w, i as i32 / w).map(|(_, p2)| self.treemap[p2]).collect());
            }
        }

        let m = matching(self.ntrees, nr as usize, &mut adj, Some(rs));
        if m.count() < self.ntrees {
            return false;
        }
        for i in 0..wh {
            if self.treemap[i] != -1 && m.rtol[self.treemap[i] as usize] != -1 {
                self.grid[i] = TREE;
            }
        }
        // Which tree each tent was given.
        let mut l = 0;
        for i in 0..wh {
            if self.grid[i] == TENT {
                let r = m.ltor[l];
                l += 1;
                self.tree_of[i] = beside(w, h, i as i32 % w, i as i32 / w)
                    .find(|&(_, p2)| self.treemap[p2] == r)
                    .map_or(-1, |(_, p2)| p2 as i32);
            }
        }
        true
    }

    /// The squares within `r` of a square, up, down, along and both.
    fn within(&self, i: usize, r: i32) -> impl Iterator<Item = usize> {
        let (w, h) = (self.w, self.h);
        let (x, y) = (i as i32 % w, i as i32 / w);
        ((y - r).max(0)..(y + r + 1).min(h))
            .flat_map(move |y2| ((x - r).max(0)..(x + r + 1).min(w)).map(move |x2| (y2 * w + x2) as usize))
    }

    /// Puts a tent on a square, or (with -1) takes it off.
    fn tent(&mut self, i: usize, by: i8) {
        self.grid[i] = if by > 0 { TENT } else { BLANK };
        for j in self.within(i, 1) {
            self.near[j] += by;
        }
    }

    /// Counts the tents on and next to each square.
    fn count_near(&mut self) {
        self.near.fill(0);
        for i in 0..self.grid.len() {
            if self.grid[i] == TENT {
                for j in self.within(i, 1) {
                    self.near[j] += 1;
                }
            }
        }
    }

    /// Puts the tents on as `place_tents` does, and then, since on a
    /// large grid that leaves no room for the last of them (it gets
    /// about 187 on each thousand squares, where 200 are wanted), makes
    /// room: a tent is moved to a square next to it that is next to no
    /// other, and another is put wherever that leaves a gap, until all
    /// are on.
    fn place_tents_closely(&mut self, rs: &mut RandomState) {
        let wh = self.grid.len();
        loop {
            if self.place_tents(rs) {
                return;
            }
            let mut left = self.ntrees - self.grid.iter().filter(|&&g| g == TENT).count();
            self.count_near();
            let mut tries = 0;
            while left > 0 && tries < 2000 * wh {
                tries += 1;
                let c = rs.upto(wh as _) as usize;
                if self.grid[c] != BLANK || self.near[c] != 1 {
                    continue;
                }
                let t = self.within(c, 1).find(|&j| self.grid[j] == TENT).unwrap();
                self.tent(t, -1);
                self.tent(c, 1);
                for j in self.within(t, 2) {
                    if left > 0 && self.near[j] == 0 {
                        self.tent(j, 1);
                        left -= 1;
                    }
                }
            }
            if left == 0 {
                return;
            }
        }
    }

    /// Solves the puzzle the grid gives, and lists the squares the
    /// solver could not settle and the trees it could not tie to a tent.
    fn solve(&mut self, diff: i32, stuck: &mut Vec<u32>) -> bool {
        let (w, h) = (self.w, self.h);
        for x in 0..w {
            self.numbers[x as usize] =
                (0..h).filter(|y| self.grid[(y * w + x) as usize] == TENT).count() as i32;
        }
        for y in 0..h {
            self.numbers[(w + y) as usize] =
                (0..w).filter(|x| self.grid[(y * w + x) as usize] == TENT).count() as i32;
        }
        for (p, &g) in self.puzzle.iter_mut().zip(&self.grid) {
            *p = if g == TREE { TREE } else { BLANK };
        }
        let solved = self.quick.solve(&self.puzzle, &self.numbers, diff);
        stuck.clear();
        for i in 0..self.grid.len() {
            if self.quick.soln[i] == BLANK || (self.quick.soln[i] == TREE && self.quick.links[i] == 0) {
                stuck.push(i as u32);
            }
        }
        solved
    }

    /// Moves a tent near square `u`, or its tree, or both, to somewhere
    /// else that is allowed. Gives the tent and tree as they were and as
    /// they are, or nothing if nothing was moved.
    fn shift(&mut self, rs: &mut RandomState, u: usize) -> Option<[usize; 4]> {
        let (w, h) = (self.w, self.h);
        let nearby: Vec<usize> = self.within(u, 2).filter(|&j| self.grid[j] == TENT).collect();
        if nearby.is_empty() {
            return None;
        }
        let t = nearby[rs.upto(nearby.len() as _) as usize];
        let tree = self.tree_of[t] as usize;

        self.tent(t, -1);
        self.grid[tree] = BLANK;
        let q = if rs.upto(2) == 0 {
            t
        } else {
            let to: Vec<usize> =
                self.within(t, 2).filter(|&j| j != t && self.grid[j] == BLANK && self.near[j] == 0).collect();
            if to.is_empty() {
                t
            } else {
                to[rs.upto(to.len() as _) as usize]
            }
        };
        let trees: Vec<usize> = beside(w, h, q as i32 % w, q as i32 / w)
            .map(|(_, p2)| p2)
            .filter(|&p2| self.grid[p2] == BLANK && (q != t || p2 != tree))
            .collect();
        if trees.is_empty() {
            self.tent(t, 1);
            self.grid[tree] = TREE;
            return None;
        }
        let r = trees[rs.upto(trees.len() as _) as usize];
        self.tent(q, 1);
        self.grid[r] = TREE;
        self.tree_of[q] = r as i32;
        Some([t, tree, q, r])
    }

    /// Puts back what `shift` moved.
    fn unshift(&mut self, [t, tree, q, r]: [usize; 4]) {
        self.tent(q, -1);
        self.grid[r] = BLANK;
        self.tent(t, 1);
        self.grid[tree] = TREE;
        self.tree_of[t] = tree as i32;
    }

    /// Changes the tents and trees where the solver is stuck until it is
    /// not: a tent or its tree is moved, and the move is kept if the
    /// solver is then stuck in no more places round about than before.
    /// While it is stuck in many places, a move is made at several of
    /// them, far enough apart to be judged each on its own, between one
    /// solving and the next. Says whether it got there.
    fn mend(&mut self, rs: &mut RandomState, diff: i32) -> bool {
        let w = self.w;
        let wh = self.grid.len();
        let mut stuck = Vec::new();
        let mut after = Vec::new();
        if self.solve(diff, &mut stuck) {
            return true;
        }
        let mut is_stuck = vec![false; wh];
        let mut was_stuck = vec![false; wh];
        let mut moves: Vec<(usize, [usize; 4])> = Vec::new();
        let mut patience = 200 * stuck.len() + 2000;

        while patience > 0 {
            patience -= 1;
            let many = (stuck.len() / MEND_SHARE).clamp(1, MEND_MOST);
            moves.clear();
            for _ in 0..if many == 1 { 1 } else { 3 * many } {
                let u = stuck[rs.upto(stuck.len() as _) as usize] as usize;
                let (ux, uy) = (u as i32 % w, u as i32 / w);
                let apart = |&(v, _): &(usize, [usize; 4])| {
                    (v as i32 % w - ux).abs().max((v as i32 / w - uy).abs()) > 2 * MEND_REACH + 1
                };
                if !moves.iter().all(apart) {
                    continue;
                }
                if let Some(moved) = self.shift(rs, u) {
                    moves.push((u, moved));
                    if moves.len() == many {
                        break;
                    }
                }
            }
            if moves.is_empty() {
                continue;
            }

            if self.solve(diff, &mut after) {
                return true;
            }
            for &i in &stuck {
                was_stuck[i as usize] = true;
            }
            for &i in &after {
                is_stuck[i as usize] = true;
            }
            let mut kept = 0;
            for k in 0..moves.len() {
                let (u, moved) = moves[k];
                let count = |stuck: &[bool]| self.within(u, MEND_REACH).filter(|&i| stuck[i]).count();
                if count(&is_stuck) <= count(&was_stuck) {
                    kept += 1;
                } else {
                    self.unshift(moved);
                }
            }
            for &i in &stuck {
                was_stuck[i as usize] = false;
            }
            for &i in &after {
                is_stuck[i as usize] = false;
            }
            if kept == moves.len() {
                core::mem::swap(&mut stuck, &mut after);
            } else if kept > 0 && self.solve(diff, &mut stuck) {
                return true;
            }
        }
        false
    }

    /// A square of a row or column with nothing in it, if there is one.
    fn square_of_empty_line(&self, rs: &mut RandomState) -> Option<usize> {
        let (w, h) = (self.w, self.h);
        for x in 0..w {
            if (0..h).all(|y| self.grid[(y * w + x) as usize] == BLANK) {
                return Some((rs.upto(h as _) as i32 * w + x) as usize);
            }
        }
        for y in 0..h {
            if (0..w).all(|x| self.grid[(y * w + x) as usize] == BLANK) {
                return Some((y * w + rs.upto(w as _) as i32) as usize);
            }
        }
        None
    }

    /// Makes a solution the other way, which works at any size. Says
    /// whether it is good.
    fn make_by_mending(&mut self, rs: &mut RandomState, diff: i32) -> bool {
        self.place_tents_closely(rs);
        if !self.place_trees(rs) {
            return false;
        }
        self.count_near();
        // Mended, and then while any row or column has nothing in it,
        // something near it moved and mended again.
        for _ in 0..4 * (self.w + self.h) {
            if !self.mend(rs, diff) {
                return false;
            }
            match self.square_of_empty_line(rs) {
                None => return self.is_good(diff),
                Some(u) => {
                    self.shift(rs, u);
                }
            }
        }
        false
    }

    /// Whether every row and column has something in it. (One without
    /// looks ugly, and gives nothing away: it has no trees and a zero.)
    fn no_line_is_empty(&self) -> bool {
        let (w, h) = (self.w, self.h);
        (0..w).all(|x| (0..h).any(|y| self.grid[(y * w + x) as usize] != BLANK))
            && (0..h).all(|y| (0..w).any(|x| self.grid[(y * w + x) as usize] != BLANK))
    }

    /// Counts the tents, and says whether the puzzle has one solution
    /// that takes the rules of the difficulty asked for and no fewer.
    fn is_good(&mut self, diff: i32) -> bool {
        let (w, h) = (self.w, self.h);
        for x in 0..w {
            self.numbers[x as usize] =
                (0..h).filter(|y| self.grid[(y * w + x) as usize] == TENT).count() as i32;
        }
        for y in 0..h {
            self.numbers[(w + y) as usize] =
                (0..w).filter(|x| self.grid[(y * w + x) as usize] == TENT).count() as i32;
        }
        for (p, &g) in self.puzzle.iter_mut().zip(&self.grid) {
            *p = if g == TREE { TREE } else { BLANK };
        }
        let easier = tents_solve(w, h, &self.puzzle, &self.numbers, &mut self.soln, &mut self.sc, diff - 1);
        let asked = tents_solve(w, h, &self.puzzle, &self.numbers, &mut self.soln, &mut self.sc, diff);
        easier == 2 && asked == 1
    }

    fn desc(&self) -> String {
        let mut ret = String::new();
        let mut run = 0;
        for &g in self.grid.iter().chain(&[TREE]) {
            if g == TREE {
                ret.push(if run == 0 { '_' } else { (run - 1 + b'a') as char });
                run = 0;
            } else {
                run += 1;
                while run > 25 {
                    ret.push('z');
                    run -= 25;
                }
            }
        }
        for n in &self.numbers {
            ret.push_str(&format!(",{n}"));
        }
        ret
    }

    fn aux(&self) -> String {
        solution_move(&self.grid, self.w)
    }
}

/// The move that fills a solution in.
fn solution_move(grid: &[u8], w: i32) -> String {
    let mut ret = String::from("S");
    for (i, &g) in grid.iter().enumerate() {
        if g == TENT {
            ret.push_str(&format!(";T{},{}", i as i32 % w, i as i32 / w));
        }
    }
    ret
}

/// How many grids are tried the C's way before grids are made the other
/// way: so many at 20x20, and at other sizes in proportion to the fifth
/// power of the area, inversely.
const C_TRIES: f64 = 3000.0;
const C_AREA: f64 = 400.0;

/// Makes a puzzle: its description and its solution.
///
/// The C's way is to make a solution, first the tents, none next to
/// another, and then a tree beside each, and to keep it if the puzzle it
/// gives has no other solution and is of the difficulty asked for. After
/// `tries` of those, if there is such a number, the tents are put on by
/// `place_tents_closely` and the solution is changed by `mend` until it
/// will do.
fn generate(params: &Params, rs: &mut RandomState, tries: Option<u64>) -> (String, String) {
    let (w, h) = (params.w, params.h);
    let mut diff = params.diff;
    if diff > DIFF_EASY && w <= 4 && h <= 4 {
        diff = DIFF_EASY; // There are no Tricky ones so small.
    }
    let mut maker = Maker::new(w, h);

    let mut tried = 0;
    loop {
        if tries.is_some_and(|tries| tried >= tries) {
            if maker.make_by_mending(rs, diff) {
                break;
            }
            continue;
        }
        tried += 1;
        if !maker.place_tents(rs) {
            continue;
        }
        if !maker.place_trees(rs) {
            continue;
        }
        if !maker.no_line_is_empty() {
            continue;
        }
        if maker.is_good(diff) {
            break;
        }
    }
    (maker.desc(), maker.aux())
}

const TOO_SHORT: &CStr = c"Not enough data to fill grid";
const TOO_LONG: &CStr = c"Too much data to fit in grid";

impl State {
    /// Reads a description that `validate_desc` has passed: `_` is a
    /// tree, `a` to `y` are 1 to 25 blank squares and then a tree, `z`
    /// is 25 blank squares, and `!` and `-` make the square before a
    /// tent and not a tent. The last is a tree one past the grid.
    fn from_desc(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w, params.h);
        let wh = w * h;
        let mut grid = vec![BLANK; wh as usize];
        let mut desc = desc;
        let mut i = 0i32;

        while let Some((&c, rest)) = desc.split_first() {
            desc = rest;
            let (run, kind) = match c {
                b'_' => (0, TREE),
                b'a'..=b'y' => ((c - b'a' + 1) as i32, TREE),
                b'z' => (25, BLANK),
                b'!' => (-1, TENT),
                _ => {
                    assert!(c == b'-');
                    (-1, NONTENT)
                }
            };
            i += run;
            assert!(i >= 0 && i <= wh);
            if i == wh {
                assert!(kind == TREE);
                break;
            } else if kind != BLANK {
                grid[i as usize] = kind;
                i += 1;
            }
        }

        let mut numbers = vec![0; (w + h) as usize];
        for n in numbers.iter_mut() {
            assert!(desc.first() == Some(&b','));
            desc = &desc[1..];
            *n = atoi(desc);
            desc = &desc[digits(desc)..];
        }
        assert!(desc.is_empty());

        State { w, h, grid, numbers: Rc::new(numbers), completed: false, used_solve: false }
    }

    /// Whether the tents are a solution.
    fn is_complete(&self) -> bool {
        let (w, h) = (self.w, self.h);
        let at = |x: i32, y: i32| self.grid[(y * w + x) as usize];
        let ntents = self.grid.iter().filter(|&&g| g == TENT).count();
        let ntrees = self.grid.iter().filter(|&&g| g == TREE).count();
        if ntents != ntrees {
            return false;
        }

        // The numbers.
        for x in 0..w {
            if (0..h).filter(|&y| at(x, y) == TENT).count() as i32 != self.numbers[x as usize] {
                return false;
            }
        }
        for y in 0..h {
            if (0..w).filter(|&x| at(x, y) == TENT).count() as i32 != self.numbers[(w + y) as usize] {
                return false;
            }
        }
        // No two tents next to each other.
        for y in 0..h {
            for x in 0..w {
                if x + 1 < w && at(x, y) == TENT && at(x + 1, y) == TENT {
                    return false;
                }
                if y + 1 < h && at(x, y) == TENT && at(x, y + 1) == TENT {
                    return false;
                }
                if x + 1 < w && y + 1 < h {
                    if at(x, y) == TENT && at(x + 1, y + 1) == TENT {
                        return false;
                    }
                    if at(x, y + 1) == TENT && at(x + 1, y) == TENT {
                        return false;
                    }
                }
            }
        }

        // And a tent beside each tree, no two the same.
        let mut ids = vec![0i32; (w * h) as usize];
        let mut n = 0;
        for (i, &g) in self.grid.iter().enumerate() {
            if g == TENT {
                ids[i] = n;
                n += 1;
            }
        }
        let mut adj: Vec<Vec<i32>> = Vec::with_capacity(ntrees);
        for y in 0..h {
            for x in 0..w {
                if at(x, y) == TREE {
                    adj.push(
                        beside(w, h, x, y)
                            .filter(|&(_, p2)| self.grid[p2] == TENT)
                            .map(|(_, p2)| ids[p2])
                            .collect(),
                    );
                }
            }
        }
        matching(ntrees, ntrees, &mut adj, None).count() == ntrees
    }

    /// Where to show mistakes: bits for each square, then whether each
    /// column's number is wrong, then each row's.
    ///
    /// Tents next to each other and numbers that cannot be met are plain.
    /// For trees and tents that cannot be paired, the trees and tents
    /// beside each other are taken in connected groups, and the tents of
    /// a group with more tents than trees are marked; and then again with
    /// blank squares counted as tents, when the trees of a group with
    /// more trees are. (That misses some groups that cannot be paired,
    /// but those have a tree with three tents beside it, two of which
    /// touch at a corner.)
    fn find_errors(&self, grid: &[u8]) -> Vec<i32> {
        let (w, h) = (self.w, self.h);
        let wh = (w * h) as usize;
        let at = |x: i32, y: i32| (y * w + x) as usize;
        let mut ret = vec![0i32; wh + (w + h) as usize];

        for y in 0..h {
            for x in 0..w {
                if y + 1 < h
                    && x + 1 < w
                    && ((grid[at(x, y)] == TENT && grid[at(x + 1, y + 1)] == TENT)
                        || (grid[at(x, y + 1)] == TENT && grid[at(x + 1, y)] == TENT))
                {
                    ret[at(x, y)] |= 1 << ERR_ADJ_BOTRIGHT;
                    ret[at(x, y + 1)] |= 1 << ERR_ADJ_TOPRIGHT;
                    ret[at(x + 1, y)] |= 1 << ERR_ADJ_BOTLEFT;
                    ret[at(x + 1, y + 1)] |= 1 << ERR_ADJ_TOPLEFT;
                }
                if y + 1 < h && grid[at(x, y)] == TENT && grid[at(x, y + 1)] == TENT {
                    ret[at(x, y)] |= 1 << ERR_ADJ_BOT;
                    ret[at(x, y + 1)] |= 1 << ERR_ADJ_TOP;
                }
                if x + 1 < w && grid[at(x, y)] == TENT && grid[at(x + 1, y)] == TENT {
                    ret[at(x, y)] |= 1 << ERR_ADJ_RIGHT;
                    ret[at(x + 1, y)] |= 1 << ERR_ADJ_LEFT;
                }
            }
        }

        let wrong = |squares: &mut dyn Iterator<Item = usize>, number: i32| {
            let (mut ntents, mut maybetents) = (0, 0);
            for i in squares {
                match grid[i] {
                    TENT => ntents += 1,
                    BLANK => maybetents += 1,
                    _ => {}
                }
            }
            (ntents > number || ntents + maybetents < number) as i32
        };
        for x in 0..w {
            ret[wh + x as usize] = wrong(&mut (0..h).map(|y| at(x, y)), self.numbers[x as usize]);
        }
        for y in 0..h {
            ret[wh + (w + y) as usize] = wrong(&mut (0..w).map(|x| at(x, y)), self.numbers[(w + y) as usize]);
        }

        let mut dsf = Dsf::new(wh);
        let mut tmp = vec![0i32; wh];
        for blanks_too in [false, true] {
            let tent = |g: u8| g == TENT || (blanks_too && g == BLANK);
            dsf.reinit();
            for y in 0..h {
                for x in 0..w - 1 {
                    let (a, b) = (grid[at(x, y)], grid[at(x + 1, y)]);
                    if (a == TREE && tent(b)) || (tent(a) && b == TREE) {
                        dsf.merge(at(x, y), at(x + 1, y));
                    }
                }
            }
            for y in 0..h - 1 {
                for x in 0..w {
                    let (a, b) = (grid[at(x, y)], grid[at(x, y + 1)]);
                    if (a == TREE && tent(b)) || (tent(a) && b == TREE) {
                        dsf.merge(at(x, y), at(x, y + 1));
                    }
                }
            }
            // Trees less tents in each group.
            tmp.fill(0);
            for i in 0..wh {
                let c = dsf.canonify(i);
                if grid[i] == TREE {
                    tmp[c] += 1;
                } else if tent(grid[i]) {
                    tmp[c] -= 1;
                }
            }
            for i in 0..wh {
                let c = dsf.canonify(i);
                if blanks_too {
                    if grid[i] == TREE && tmp[c] > 0 {
                        ret[i] |= 1 << ERR_OVERCOMMITTED;
                    }
                } else if grid[i] == TENT && tmp[c] < 0 {
                    ret[i] |= 1 << ERR_OVERCOMMITTED;
                }
            }
        }
        ret
    }
}

pub struct Ui {
    /// Where a drag started and where it is now, in squares.
    dsx: i32,
    dsy: i32,
    dex: i32,
    dey: i32,
    /// The button being dragged with, or -1.
    drag_button: i32,
    /// Not dragged off the grid, which cancels.
    drag_ok: bool,
    cx: i32,
    cy: i32,
    cdisp: bool,
}

impl Ui {
    /// What a square would be once the drag in progress is let go.
    ///
    /// (This is the C built for a stylus, as it is for Android: a click
    /// goes round all three, and a drag with either button makes blank
    /// squares not tents.)
    fn drag_xform(&self, x: i32, y: i32, v: u8) -> u8 {
        let (xmin, xmax) = (self.dsx.min(self.dex), self.dsx.max(self.dex));
        let (ymin, ymax) = (self.dsy.min(self.dey), self.dsy.max(self.dey));

        if x < xmin || x > xmax || y < ymin || y > ymax {
            return v;
        }
        if v == TREE {
            return v;
        }

        if xmin == xmax && ymin == ymax {
            if self.drag_button == ffi::LEFT_BUTTON {
                match v {
                    BLANK => TENT,
                    TENT => NONTENT,
                    _ => BLANK,
                }
            } else {
                match v {
                    BLANK => NONTENT,
                    NONTENT => TENT,
                    _ => BLANK,
                }
            }
        } else if v == BLANK {
            NONTENT
        } else {
            v
        }
    }
}

pub struct DrawState {
    tilesize: i32,
    /// (Never set, so the lines of the grid are drawn every time.)
    started: bool,
    drawn: Vec<i32>,
    numbersdrawn: Vec<i32>,
    /// Where the cursor was last drawn, or -1.
    cx: i32,
    cy: i32,
}

const FLASH_TIME: f32 = 0.30;

const ERR_ADJ_TOPLEFT: i32 = 4;
const ERR_ADJ_TOP: i32 = 5;
const ERR_ADJ_TOPRIGHT: i32 = 6;
const ERR_ADJ_LEFT: i32 = 7;
const ERR_ADJ_RIGHT: i32 = 8;
const ERR_ADJ_BOTLEFT: i32 = 9;
const ERR_ADJ_BOT: i32 = 10;
const ERR_ADJ_BOTRIGHT: i32 = 11;
const ERR_OVERCOMMITTED: i32 = 12;

impl DrawState {
    fn tlborder(&self) -> i32 {
        self.tilesize / 2
    }

    fn brborder(&self) -> i32 {
        self.tilesize * 3 / 2
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.tlborder()
    }

    fn fromcoord(&self, x: i32) -> i32 {
        (x - self.tlborder() + self.tilesize) / self.tilesize - 1
    }

    /// A diamond with an exclamation mark in it.
    fn draw_err_adj(&self, dr: &mut Drawing, x: i32, y: i32) {
        let ts = self.tilesize;
        let coords = [x - ts * 2 / 5, y, x, y - ts * 2 / 5, x + ts * 2 / 5, y, x, y + ts * 2 / 5];
        dr.polygon(&coords, COL_ERROR, COL_GRID);

        let xext = ts / 16;
        let yext = ts * 2 / 5 - (xext * 2 + 2);
        dr.rect(x - xext, y - yext, xext * 2 + 1, yext * 2 + 1 - (xext * 3), COL_ERRTEXT);
        dr.rect(x - xext, y + yext - xext * 2 + 1, xext * 2 + 1, xext * 2, COL_ERRTEXT);
    }

    fn draw_tile(&self, dr: &mut Drawing, x: i32, y: i32, v: i32, cur: bool) {
        let ts = self.tilesize;
        let (tx, ty) = (self.coord(x), self.coord(y));
        let (cx, cy) = (tx + ts / 2, ty + ts / 2);
        let err = v & !15;
        let v = (v & 15) as u8;
        let overcommitted = err & (1 << ERR_OVERCOMMITTED) != 0;

        dr.clip(tx, ty, ts, ts);

        dr.rect(tx, ty, ts, ts, COL_GRID);
        dr.rect(tx + 1, ty + 1, ts - 1, ts - 1, if v == BLANK { COL_BACKGROUND } else { COL_GRASS });

        if v == TREE {
            dr.rect(
                cx - ts / 15,
                ty + ts * 3 / 10,
                2 * (ts / 15) + 1,
                ts * 9 / 10 - ts * 3 / 10,
                if overcommitted { COL_ERRTRUNK } else { COL_TREETRUNK },
            );
            let col = if overcommitted { COL_ERROR } else { COL_TREELEAF };
            dr.circle(cx, ty + ts * 4 / 10, ts / 4, col, col);
            dr.circle(cx + ts / 5, ty + ts / 4, ts / 8, col, col);
            dr.circle(cx - ts / 5, ty + ts / 4, ts / 8, col, col);
            dr.circle(cx + ts / 4, ty + ts * 6 / 13, ts / 8, col, col);
            dr.circle(cx - ts / 4, ty + ts * 6 / 13, ts / 8, col, col);
        } else if v == TENT {
            let coords = [cx - ts / 3, cy + ts / 3, cx + ts / 3, cy + ts / 3, cx, cy - ts / 3];
            let col = if overcommitted { COL_ERROR } else { COL_TENT };
            dr.polygon(&coords, col, col);
        }

        for (bit, ex, ey) in [
            (ERR_ADJ_TOPLEFT, tx, ty),
            (ERR_ADJ_TOP, tx + ts / 2, ty),
            (ERR_ADJ_TOPRIGHT, tx + ts, ty),
            (ERR_ADJ_LEFT, tx, ty + ts / 2),
            (ERR_ADJ_RIGHT, tx + ts, ty + ts / 2),
            (ERR_ADJ_BOTLEFT, tx, ty + ts),
            (ERR_ADJ_BOT, tx + ts / 2, ty + ts),
            (ERR_ADJ_BOTRIGHT, tx + ts, ty + ts),
        ] {
            if err & (1 << bit) != 0 {
                self.draw_err_adj(dr, ex, ey);
            }
        }

        if cur {
            let coff = ts / 8;
            dr.rect_outline(tx + coff, ty + coff, ts - coff * 2 + 1, ts - coff * 2 + 1, COL_GRID);
        }

        dr.unclip();
        dr.update(tx + 1, ty + 1, ts - 1, ts - 1);
    }
}

pub struct Tents;

impl Game for Tents {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Tents";
    const WINHELP_TOPIC: &'static CStr = c"games.tents";
    const HTMLHELP_TOPIC: &'static CStr = c"tents";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 8, h: 8, diff: DIFF_EASY }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let &(w, h, diff) = usize::try_from(i).ok().and_then(|i| PRESETS.get(i))?;
        Some((format!("{w}x{h} {}", DIFFNAMES[diff as usize]), Params { w, h, diff }))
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
        if s.first() == Some(&b'd') {
            s = &s[1..];
            for (i, &c) in DIFFCHARS.iter().enumerate() {
                if s.first() == Some(&c) {
                    ret.diff = i as i32;
                }
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut buf = format!("{}x{}", params.w, params.h);
        if full {
            buf.push('d');
            buf.push(DIFFCHARS[params.diff as usize] as char);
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
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), diff: cfg.choice(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        // Anything under 4x4 runs into trouble of one kind or another.
        if params.w < 4 || params.h < 4 {
            return Some(c"Width and height must both be at least four");
        }
        if params.w > (i32::MAX - 1) / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        // The C's way gets rarer as the grid gets larger, and stops: at
        // 20x20 about one grid in 30 is a puzzle, at 25x25 one in 1,300
        // and at 30x30 one in 60,000, and above about 50x50 the tents no
        // longer all go on. So here, unless the original way is asked
        // for, it is tried only so many times (3,000 at 20x20, 320 at
        // 25x25, 50 at 30x30).
        let tries = (!original_generators()).then(|| {
            let r = C_AREA / (params.w as f64 * params.h as f64);
            ((C_TRIES * r * r * r * r * r) as u64).max(1)
        });
        let (desc, aux) = generate(params, rs, tries);
        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let (w, h) = (params.w as i64, params.h as i64);
        let mut desc = desc;
        let mut area = 0i64;

        while let Some((&c, rest)) = desc.split_first() {
            match c {
                b',' => break,
                b'_' => area += 1,
                b'a'..=b'y' => area += (c - b'a') as i64 + 2,
                b'z' => area += 25,
                b'!' | b'-' => {
                    if area == 0 || area > w * h {
                        return Some(c"Tent or non-tent placed off the grid");
                    }
                }
                _ => return Some(c"Invalid character in grid specification"),
            }
            desc = rest;
        }
        if area < w * h + 1 {
            return Some(TOO_SHORT);
        } else if area > w * h + 1 {
            return Some(TOO_LONG);
        }

        for _ in 0..w + h {
            match desc.first() {
                None => return Some(c"Not enough numbers given after grid specification"),
                Some(&b',') => {}
                Some(_) => return Some(c"Invalid character in number list"),
            }
            desc = &desc[1..];
            desc = &desc[digits(desc)..];
        }
        if !desc.is_empty() {
            return Some(c"Unexpected additional data at end of game description");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        State::from_desc(params, desc)
    }

    fn solve(orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            // The solution is known already.
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }
        let (w, h) = (orig.w, orig.h);
        let mut soln = vec![BLANK; (w * h) as usize];
        let mut sc = Scratch::new(w, h);
        match tents_solve(w, h, &orig.grid, &orig.numbers, &mut soln, &mut sc, DIFFCOUNT - 1) {
            1 => Ok(solution_move(&soln, w)),
            0 => Err(c"This puzzle is not self-consistent"),
            _ => Err(c"Unable to find a unique solution for this puzzle"),
        }
    }

    fn can_format_as_text_now(params: &Params) -> bool {
        params.w <= 1998 && params.h <= 1998 // 999 tents
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w as usize, state.h as usize);
        let (cw, ch) = (4, 2);
        let (gw, gh) = ((w + 1) * cw + 2, (h + 1) * ch + 1);
        let len = gw * gh;
        let mut board = vec![b' '; len - 1];
        board[len - 2] = b'\n';

        for r in 0..=h {
            for c in 0..=w {
                let cell = r * ch * gw + cw * c;
                let center = cell + gw * ch / 2 + cw / 2;
                let mut n = 1000;

                if r == h && c == w {
                    // The corner.
                } else if c == w {
                    n = state.numbers[w + r];
                } else if r == h {
                    n = state.numbers[c];
                } else {
                    match state.grid[r * w + c] {
                        BLANK => board[center] = b'.',
                        TREE => board[center] = b'T',
                        TENT => board[center - 1..center + 2].copy_from_slice(b"//\\"),
                        _ => {}
                    }
                }

                if n < 100 {
                    board[center] = b'0' + (n % 10) as u8;
                    if n >= 10 {
                        board[center - 1] = b'0' + (n / 10) as u8;
                    }
                } else if n < 1000 {
                    board[center + 1] = b'0' + (n % 10) as u8;
                    board[center] = b'0' + (n / 10 % 10) as u8;
                    board[center - 1] = b'0' + (n / 100) as u8;
                }

                board[cell] = b'+';
                board[cell + 1..cell + cw].fill(b'-');
                for i in 1..ch {
                    board[cell + i * gw] = b'|';
                }
            }

            for c in 0..ch {
                board[(r * ch + c) * gw + gw - 2] = if c == 0 {
                    b'+'
                } else if r < h {
                    b'|'
                } else {
                    b' '
                };
                board[(r * ch + c) * gw + gw - 1] = b'\n';
            }
        }

        board[len - gw..len - 2 - cw].fill(b'-');
        for c in 0..=w {
            board[len - gw + cw * c] = b'+';
        }
        String::from_utf8_lossy(&board).into_owned()
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: this reads an environment variable.
        let cdisp = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 };
        Ui { dsx: -1, dsy: -1, dex: -1, dey: -1, drag_button: -1, drag_ok: false, cx: 0, cy: 0, cdisp }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cdisp = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.used_solve && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        let v = state.grid[(ui.cy * state.w + ui.cx) as usize];
        if (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) && ui.cdisp {
            match v {
                BLANK => return if button == ffi::CURSOR_SELECT { c"Tent" } else { c"Green" },
                TENT | NONTENT => return c"Clear",
                _ => {}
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
        let (w, h) = (state.w, state.h);
        let shift = button & ffi::MOD_SHFT != 0;
        let control = button & ffi::MOD_CTRL != 0;
        let button = button & !ffi::MOD_MASK;
        let square = |x: i32, y: i32| ds.map_or((-1, -1), |ds| (ds.fromcoord(x), ds.fromcoord(y)));

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let (x, y) = square(x, y);
            if x < 0 || y < 0 || x >= w || y >= h {
                return Move::Unused;
            }
            ui.drag_button = button;
            ui.dsx = x;
            ui.dex = x;
            ui.dsy = y;
            ui.dey = y;
            ui.drag_ok = true;
            ui.cdisp = false;
            return Move::UiUpdate;
        }

        let drag = (ffi::LEFT_DRAG..=ffi::RIGHT_DRAG).contains(&button);
        let release = (ffi::LEFT_RELEASE..=ffi::RIGHT_RELEASE).contains(&button);
        if (drag || release) && ui.drag_button > 0 {
            let (mut x, mut y) = square(x, y);
            if x < 0 || y < 0 || x >= w || y >= h {
                ui.drag_ok = false;
            } else {
                // A drag is along one row or column: whichever it has
                // gone less far from is the one it stays in.
                if (x - ui.dsx).abs() < (y - ui.dsy).abs() {
                    x = ui.dsx;
                } else {
                    y = ui.dsy;
                }
                ui.dex = x;
                ui.dey = y;
                ui.drag_ok = true;
            }

            if drag {
                return Move::UiUpdate;
            }

            // Let go.
            if !ui.drag_ok {
                ui.drag_button = -1;
                return Move::UiUpdate; // Cancelled.
            }

            let (xmin, xmax) = (ui.dsx.min(ui.dex), ui.dsx.max(ui.dex));
            let (ymin, ymax) = (ui.dsy.min(ui.dey), ui.dsy.max(ui.dey));
            let mut buf = String::new();
            for y in ymin..=ymax {
                for x in xmin..=xmax {
                    let was = state.grid[(y * w + x) as usize];
                    let v = ui.drag_xform(x, y, was);
                    if was != v {
                        if !buf.is_empty() {
                            buf.push(';');
                        }
                        let c = match v {
                            BLANK => 'B',
                            TENT => 'T',
                            _ => 'N',
                        };
                        buf.push_str(&format!("{c}{x},{y}"));
                    }
                }
            }

            ui.drag_button = -1;
            return if buf.is_empty() { Move::UiUpdate } else { Move::Make(buf) };
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let from = (ui.cx + w * ui.cy) as usize;
            let ret = move_cursor(button, &mut ui.cx, &mut ui.cy, w, h, false, Some(&mut ui.cdisp));
            if shift || control {
                let to = (ui.cx + w * ui.cy) as usize;
                // The squares gone from and to are made not tents, if
                // blank (or with Ctrl, if tents).
                let mut buf = String::new();
                for &i in &[from, to][..1 + (from != to) as usize] {
                    if state.grid[i] == BLANK || (control && state.grid[i] == TENT) {
                        if !buf.is_empty() {
                            buf.push(';');
                        }
                        buf.push_str(&format!("N{},{}", i as i32 % w, i as i32 / w));
                    }
                }
                if !buf.is_empty() {
                    return Move::Make(buf);
                }
            }
            return ret;
        }

        if ui.cdisp {
            let v = state.grid[(ui.cy * w + ui.cx) as usize];
            let mut rep = None;
            if v != TREE {
                if button == ffi::CURSOR_SELECT {
                    rep = Some(if v == BLANK { 'T' } else { 'B' });
                } else if button == ffi::CURSOR_SELECT2 {
                    rep = Some(if v == BLANK { 'N' } else { 'B' });
                } else if button == 'T' as i32 || button == 'N' as i32 || button == 'B' as i32 {
                    rep = Some(button as u8 as char);
                }
            }
            if let Some(rep) = rep {
                return Move::Make(format!("{rep}{},{}", ui.cx, ui.cy));
            }
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            ui.cdisp = true;
            return Move::UiUpdate;
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (state.w, state.h);
        let mut ret = state.clone();
        let mut mv = mv;

        while let Some((&c, rest)) = mv.split_first() {
            mv = rest;
            if c == b'S' {
                ret.used_solve = true;
                // Nothing is a tent but what the rest of the move makes
                // one.
                for g in ret.grid.iter_mut() {
                    if *g != TREE {
                        *g = NONTENT;
                    }
                }
            } else if matches!(c, b'B' | b'T' | b'N') {
                let (x, rest) = scan_int(mv)?;
                let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                mv = rest;
                if x < 0 || y < 0 || x >= w || y >= h {
                    return None;
                }
                let i = (y * w + x) as usize;
                if ret.grid[i] == TREE {
                    return None;
                }
                ret.grid[i] = match c {
                    b'B' => BLANK,
                    b'T' => TENT,
                    _ => NONTENT,
                };
            } else {
                return None;
            }
            if mv.first() == Some(&b';') {
                mv = &mv[1..];
            } else if !mv.is_empty() {
                return None;
            }
        }

        if ret.is_complete() {
            ret.completed = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let borders = tilesize / 2 + tilesize * 3 / 2;
        (borders + tilesize * params.w, borders + tilesize * params.h)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        ret[..3].copy_from_slice(&fe.default_colour());
        for (colour, rgb) in [
            (COL_GRID, [0.0, 0.0, 0.0]),
            (COL_GRASS, [0.7, 1.0, 0.5]),
            (COL_TREETRUNK, [0.6, 0.4, 0.0]),
            (COL_TREELEAF, [0.0, 0.7, 0.0]),
            (COL_TENT, [0.8, 0.7, 0.0]),
            (COL_ERROR, [1.0, 0.0, 0.0]),
            (COL_ERRTEXT, [1.0, 1.0, 1.0]),
            (COL_ERRTRUNK, [0.6, 0.0, 0.0]),
        ] {
            ret[colour as usize * 3..colour as usize * 3 + 3].copy_from_slice(&rgb);
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            tilesize: 0,
            started: false,
            drawn: vec![MAGIC as i32; (state.w * state.h) as usize],
            numbersdrawn: vec![2; (state.w + state.h) as usize],
            cx: -1,
            cy: -1,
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
        let wh = (w * h) as usize;
        let ts = ds.tilesize;
        let (cx, cy) = if ui.cdisp { (ui.cx, ui.cy) } else { (-1, -1) };
        let cmoved = cx != ds.cx || cy != ds.cy;

        if !ds.started {
            for y in 0..=h {
                dr.line(ds.coord(0), ds.coord(y), ds.coord(w), ds.coord(y), COL_GRID);
            }
            for x in 0..=w {
                dr.line(ds.coord(x), ds.coord(0), ds.coord(x), ds.coord(h), COL_GRID);
            }
        }

        let flashing = flash_time > 0.0 && (flash_time * 3.0 / FLASH_TIME) as i32 != 1;

        // Mistakes are shown as they would be with the square a drag
        // started on changed, but not the rest of the drag.
        let dragging = ui.drag_button >= 0;
        let errors = if dragging {
            let mut tmpgrid = state.grid.clone();
            let i = (ui.dsy * w + ui.dsx) as usize;
            tmpgrid[i] = ui.drag_xform(ui.dsx, ui.dsy, tmpgrid[i]);
            state.find_errors(&tmpgrid)
        } else {
            state.find_errors(&state.grid)
        };

        for y in 0..h {
            for x in 0..w {
                let i = (y * w + x) as usize;
                let mut v = state.grid[i];
                // (Whether or not the drag has gone off the grid: it is
                // nicer not to have its effects flicker.)
                if dragging {
                    v = ui.drag_xform(x, y, v);
                }
                if flashing && (v == TREE || v == TENT) {
                    v = NONTENT;
                }
                let credraw = cmoved && ((x == cx && y == cy) || (x == ds.cx && y == ds.cy));
                let v = v as i32 | errors[i];

                if ds.drawn[i] != v || credraw {
                    ds.draw_tile(dr, x, y, v, x == cx && y == cy);
                    ds.drawn[i] = v;
                }
            }
        }

        // The numbers, when whether they are in error changes.
        for x in 0..w {
            let err = errors[wh + x as usize];
            if ds.numbersdrawn[x as usize] != err {
                dr.rect(ds.coord(x), ds.coord(h) + 1, ts, ds.brborder() - 1, COL_BACKGROUND);
                dr.text(
                    ds.coord(x) + ts / 2,
                    ds.coord(h + 1),
                    ffi::FONT_VARIABLE,
                    ts / 2,
                    ffi::ALIGN_HCENTRE | ffi::ALIGN_VNORMAL,
                    if err != 0 { COL_ERROR } else { COL_GRID },
                    &format!("{}", state.numbers[x as usize]),
                );
                dr.update(ds.coord(x), ds.coord(h) + 1, ts, ds.brborder() - 1);
                ds.numbersdrawn[x as usize] = err;
            }
        }
        for y in 0..h {
            let err = errors[wh + (w + y) as usize];
            if ds.numbersdrawn[(w + y) as usize] != err {
                dr.rect(ds.coord(w) + 1, ds.coord(y), ds.brborder() - 1, ts, COL_BACKGROUND);
                dr.text(
                    ds.coord(w + 1),
                    ds.coord(y) + ts / 2,
                    ffi::FONT_VARIABLE,
                    ts / 2,
                    ffi::ALIGN_HRIGHT | ffi::ALIGN_VCENTRE,
                    if err != 0 { COL_ERROR } else { COL_GRID },
                    &format!("{}", state.numbers[(w + y) as usize]),
                );
                dr.update(ds.coord(w) + 1, ds.coord(y), ds.brborder() - 1, ts);
                ds.numbersdrawn[(w + y) as usize] = err;
            }
        }

        if cmoved {
            ds.cx = cx;
            ds.cy = cy;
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
        ui.cdisp.then(|| (ds.coord(ui.cx), ds.coord(ui.cy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

crate::export_game!(tents, Tents);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): evening at the camp
// site. The moon comes up, a fire is lit in front of every tent with its
// smoke drifting off, and the fireflies come out.

use crate::celebrate as party;

fn scene_length(_state: &State) -> f32 {
    3.6
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    if ts < 6.0 {
        return;
    }
    let (w, h) = (state.w as f32 * ts, state.h as f32 * ts);
    let (x0, y0) = (ds.coord(0) as f32, ds.coord(0) as f32);

    // The moon climbs up the right-hand side and across, a crescent.
    let up = party::ease_out(party::phase(t, 0.0, 2.2));
    let r = ts * 0.42;
    let mx = x0 + w - ts * 0.6 - w * 0.25 * up;
    let my = y0 + h * 0.5 - (h * 0.5 - ts * 0.6) * up;
    party::crescent(dr, mx, my, r, party::GOLD);
    for k in 0..6u32 {
        let at = 0.5 + 0.35 * k as f32;
        let sx = x0 + w * party::chance(k, 31);
        let sy = y0 + h * 0.45 * party::chance(k, 32);
        let twinkle = party::phase(t, at, at + 0.9);
        party::glint(dr, sx, sy, ts * 0.3, twinkle, party::GOLD);
    }

    // The fires are lit one after another, the first tents first.
    let count = state.grid.iter().filter(|&&v| v == TENT).count().max(1) as f32;
    let mut nth = 0.0;
    for y in 0..state.h {
        for x in 0..state.w {
            if state.grid[(y * state.w + x) as usize] != TENT {
                continue;
            }
            let lit = 0.3 + 1.5 * nth / count;
            nth += 1.0;
            if t < lit {
                continue;
            }
            let seed = (y * state.w + x) as u32;
            let cx = ds.coord(x) as f32 + ts * 0.5;
            let base = ds.coord(y) as f32 + ts * 0.97;
            // Smoke, a new puff every so often, each drifting up.
            let since = t - lit;
            let last = (since / 0.5) as i32;
            for k in (last - 2).max(0)..=last {
                let age = (since - k as f32 * 0.5) / 1.4;
                let drift = ts * 0.5 * age;
                party::puff(
                    dr,
                    cx + drift * 0.4,
                    base - ts * 0.4 - drift,
                    ts * 0.6,
                    age,
                    seed + k as u32,
                    party::PALE,
                );
            }
            // Two logs and the flame, which catches and grows.
            let log = (ts / 12.0).max(1.0);
            dr.thick_line(log, cx - ts * 0.2, base, cx + ts * 0.2, base - ts * 0.08, party::WOOD);
            dr.thick_line(log, cx - ts * 0.2, base - ts * 0.08, cx + ts * 0.2, base, party::WOOD);
            let grown = party::ease_out(party::phase(since, 0.0, 0.4));
            party::flame(dr, cx, base - ts * 0.03, ts * 0.42 * grown, t, seed);
        }
    }

    // Fireflies wander about and wink.
    let flies = ((state.w * state.h) as u32 / 4).clamp(6, 60);
    for k in 0..flies {
        let out = 1.2 + 1.5 * party::chance(k, 41);
        if t < out {
            continue;
        }
        let since = t - out;
        let fx = x0
            + w * party::chance(k, 42)
            + ts * 0.5 * party::sin(party::TURN * (since * 0.4 + party::chance(k, 43)));
        let fy = y0
            + h * party::chance(k, 44)
            + ts * 0.4 * party::cos(party::TURN * (since * 0.3 + party::chance(k, 45)));
        let wink = party::sin(party::TURN * (since * 1.1 + party::chance(k, 46)));
        if wink > -0.3 {
            let r = (ts * 0.07 * (1.0 + wink)).max(1.0);
            dr.circle(fx as i32, fy as i32, (r * 1.8) as i32, party::GOLD, party::GOLD);
            dr.circle(fx as i32, fy as i32, r as i32, party::WHITE, party::WHITE);
        }
    }
    dr.update(0, 0, state.w * ds.tilesize + 2 * ds.tilesize, state.h * ds.tilesize + 2 * ds.tilesize);
}

pub static SCENE: party::Scene = crate::scene!(c"Tents", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::compare;
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_tents: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_tents) }
    }

    fn params(text: &str) -> Params {
        let mut p = Tents::default_params();
        Tents::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Tents::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Tents::new_desc(&p, &mut rs, false);
        assert_eq!(Tents::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
        let text = |state: &State| (Tents::text_format(state), Tents::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Tents::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(text(&state));
        }
        Ok(out)
    }

    /// What the C's Solve gives for a description, or its complaint.
    fn c_solve(p: &str, desc: &str) -> Result<String, String> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut error: *const c_char = core::ptr::null();
            let mv = g.solve.unwrap()(state, state, core::ptr::null(), &mut error);
            let out = if mv.is_null() {
                Err(CStr::from_ptr(error).to_str().unwrap().into())
            } else {
                let text = CStr::from_ptr(mv).to_str().unwrap().into();
                free(mv as *mut c_void);
                Ok(text)
            };
            g.free_game.unwrap()(state);
            out
        })
    }

    fn rust_solve(p: &str, desc: &str) -> Result<String, String> {
        let s = game(p, desc);
        Tents::solve(&s, &s, None).map_err(|e| e.to_str().unwrap().into())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Tents::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Tents::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Tents::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// A description of a grid drawn with `T` for a tree, `!` for a tent
    /// and `-` for a square marked as having none, with the numbers the
    /// tents `A` and `!` give (`A` being a tent of the solution that is
    /// not on the board).
    fn drawn(rows: &[&str]) -> (String, String) {
        let (w, h) = (rows[0].len(), rows.len());
        let mut desc = String::new();
        let mut run = 0;
        let tree = |desc: &mut String, run: &mut u8| {
            while *run > 25 {
                desc.push('z');
                *run -= 25;
            }
            desc.push(if *run == 0 { '_' } else { (*run - 1 + b'a') as char });
            *run = 0;
        };
        for row in rows {
            assert_eq!(row.len(), w);
            for c in row.bytes() {
                match c {
                    b'T' => tree(&mut desc, &mut run),
                    b'!' | b'-' => {
                        // A mark is written as a tree and then changed.
                        tree(&mut desc, &mut run);
                        desc.push(c as char);
                    }
                    _ => run += 1,
                }
            }
        }
        tree(&mut desc, &mut run);
        let tent = |c: u8| c == b'!' || c == b'A';
        for x in 0..w {
            desc.push_str(&format!(",{}", rows.iter().filter(|r| tent(r.as_bytes()[x])).count()));
        }
        for row in rows {
            desc.push_str(&format!(",{}", row.bytes().filter(|&c| tent(c)).count()));
        }
        (format!("{w}x{h}"), desc)
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, &(w, h, diff)) in PRESETS.iter().enumerate() {
            let p = Tents::encode_params(&Params { w, h, diff }, true);
            for seed in 0..3 {
                compare(c(), &tents, Some(&p), &format!("preset{i}-{seed}"), seed, 300, "TNB");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["4x4de", "4x4dt", "5x4de", "4x7dt", "6x9dt", "12x9de", "13x13dt", "20x6de"] {
            for seed in 0..3 {
                compare(c(), &tents, Some(p), &format!("other{seed}"), seed, 250, "TNB");
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("4x4de", 6),
            ("4x4dt", 4),
            ("5x4dt", 4),
            ("4x5de", 4),
            ("6x6dt", 4),
            ("8x8de", 4),
            ("8x8dt", 4),
            ("7x11dt", 3),
            ("10x10de", 3),
            ("10x10dt", 3),
            ("15x15de", 2),
            ("15x15dt", 2),
            ("20x20dt", 2),
            ("26x9de", 2),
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
            "8x8de",
            "8",
            "4x4",
            "3x4",
            "4x3",
            "0x0",
            "-3x4",
            "4x4dt",
            "5x5dx",
            "5x5d",
            "5x5dte",
            "46341x46341",
            "46340x46341",
            "2147483647x4",
            "4x2147483647",
            "536870911x4",
            "536870912x4",
            "100000x100000",
        ] {
            for full in [false, true] {
                let ours = Tents::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
                let theirs: String = with_c_params(p, |cp| unsafe {
                    let t = c().0.encode_params.unwrap()(cp, full);
                    let out = CStr::from_ptr(t).to_str().unwrap().into();
                    free(t as *mut c_void);
                    out
                });
                assert_eq!(Tents::encode_params(&params(p), full), theirs, "{p}");
            }
        }
        for i in -1..8 {
            assert_eq!(Tents::fetch_preset(i).is_some(), (0..6).contains(&i));
        }
        assert_eq!(Tents::fetch_preset(3), Some(("10x10 Tricky".into(), params("10x10dt"))));
    }

    #[test]
    fn validate_desc_matches_c() {
        for (p, desc) in [
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,0"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,0,3"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,0,"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,"),
            ("4x4", "_d_d_a"),
            ("4x4", "_d_d_a,"),
            ("4x4", "_d_d_a,,,,,,,,"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,x"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,-1"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,0x"),
            ("4x4", "_d_d_a,1,0,1,0,1,0,1,00000000000000000000000000001"),
            ("4x4", "_d_d_,1,0,1,0,1,0,1,0"),
            ("4x4", "_d_d_b,1,0,1,0,1,0,1,0"),
            ("4x4", "_d_d_a_,1,0,1,0,1,0,1,0"),
            ("4x4", "p,0,0,0,0,0,0,0,0"),
            ("4x4", "o,0,0,0,0,0,0,0,0"),
            ("4x4", "q,0,0,0,0,0,0,0,0"),
            ("4x4", "z,0,0,0,0,0,0,0,0"),
            ("4x4", "!p,0,0,0,0,0,0,0,0"),
            ("4x4", "-p,0,0,0,0,0,0,0,0"),
            ("4x4", "p!,0,0,0,0,0,0,0,0"),
            ("4x4", "p-,0,0,0,0,0,0,0,0"),
            ("4x4", "_!c_-j,1,0,0,0,1,0,0,0"),
            ("4x4", "_!!c_--j,1,0,0,0,1,0,0,0"),
            ("4x4", "_a!b_-j,1,0,0,0,1,0,0,0"),
            ("4x4", "_d_d_a!,1,0,1,0,1,0,1,0"),
            ("4x4", "_d_d_A,1,0,1,0,1,0,1,0"),
            ("4x4", "_d_d a,1,0,1,0,1,0,1,0"),
            ("4x4", ""),
            ("4x4", ",1,0,1,0,1,0,1,0"),
            ("6x6", "zj,0,0,0,0,0,0,0,0,0,0,0,0"),
            ("6x6", "zk,0,0,0,0,0,0,0,0,0,0,0,0"),
            ("6x6", "yj,0,0,0,0,0,0,0,0,0,0,0,0"),
            ("6x6", "zzzj,0,0,0,0,0,0,0,0,0,0,0,0"),
            ("6x6", "y!j-,0,0,0,0,0,0,0,0,0,0,0,0"),
        ] {
            let ours = Tents::validate_desc(&params(p), desc.as_bytes()).map(|e| e.to_str().unwrap().into());
            assert_eq!(ours, c_validate_desc(p, desc.as_bytes()), "{p}:{desc}");
            if ours.is_none() {
                assert_eq!(rust_play(p, desc, &[]), c_play(p, desc, &[]), "{p}:{desc}");
            }
        }
    }

    #[test]
    fn every_move_is_taken_or_refused_as_by_the_c() {
        let mut boards: Vec<(String, String)> = vec![("4x4".into(), "_!c_-j,1,0,0,0,1,0,0,0".into())];
        for p in ["4x4de", "5x6dt", "8x8de"] {
            for seed in 0..2 {
                boards.push((p.into(), rust_desc(p, &format!("moves{seed}")).0));
            }
        }
        for (p, desc) in &boards {
            let start = game(p, desc);
            let (w, h) = (start.w, start.h);
            let aux = Tents::solve(&start, &start, None).ok();
            let mut all: Vec<String> = vec!["".into(), "S".into(), "S;".into(), "Sjunk".into(), ";".into()];
            for y in -1..=h {
                for x in -1..=w {
                    for c in ['B', 'T', 'N', 'x'] {
                        all.push(format!("{c}{x},{y}"));
                    }
                }
            }
            all.extend(
                [
                    "T0,0;N1,0",
                    "T1,1;",
                    "T1,1;;",
                    "T 1, 1",
                    "T1,1junk",
                    "T1",
                    "T1,",
                    "T,1",
                    "S;T1,1",
                    "T1,1;S",
                    "S;S",
                    "T99,0",
                    "T0,99",
                    "TT0,0",
                    "T-0,0",
                    "T+1,+1",
                    "T01,001",
                    "b1,1",
                ]
                .map(String::from),
            );
            all.extend(aux.clone());

            let mut line: Vec<String> = Vec::new();
            let mut state = start.clone();
            for step in 0..10usize {
                let refs: Vec<&str> = line.iter().map(String::as_str).collect();
                for mv in &all {
                    let mut with = refs.clone();
                    with.push(mv);
                    assert_eq!(rust_play(p, desc, &with), c_play(p, desc, &with), "{p}:{desc} {with:?}");
                }
                let n = all.len();
                let Some(mv) = (0..n)
                    .map(|k| &all[(k + step * 37 + 5) % n])
                    .find(|mv| !mv.starts_with('S') && Tents::execute_move(&state, mv.as_bytes()).is_some())
                else {
                    break;
                };
                state = played(&state, mv);
                line.push(mv.clone());
            }

            // And the solution put in a tent at a time.
            if let Some(aux) = &aux {
                let each: Vec<&str> = aux.split(';').skip(1).collect();
                let theirs = c_play(p, desc, &each).unwrap();
                assert_eq!(rust_play(p, desc, &each).unwrap(), theirs, "{p}:{desc}");
                assert_eq!(theirs.last().unwrap().1, 1);
                assert!(theirs[..theirs.len() - 1].iter().all(|t| t.1 == 0));
            }
        }
    }

    #[test]
    fn solving_gives_the_generated_solution() {
        for p in ["4x4de", "8x8de", "8x8dt", "10x10dt", "15x15dt", "9x14de"] {
            for seed in 0..3 {
                let (desc, aux) = rust_desc(p, &format!("solve{seed}"));
                assert_eq!(rust_solve(p, &desc), Ok(aux.clone()), "{p}:{desc}");
                assert_eq!(c_solve(p, &desc), Ok(aux.clone()), "{p}:{desc}");
                let s = game(p, &desc);
                // What is known already is handed back as it is.
                assert_eq!(Tents::solve(&s, &s, Some(b"S;T0,0")), Ok("S;T0,0".into()));
                let done = played(&s, &aux);
                assert!(done.completed && done.used_solve);
                assert!(done.grid.iter().all(|&g| g != BLANK));
            }
        }
    }

    /// Descriptions may have tents and marks on the board already, right
    /// or wrong, and the solver starts from them.
    #[test]
    fn solve_matches_c_on_boards_drawn_by_hand() {
        let boards: [&[&str]; 14] = [
            &["TA..", "....", "..AT", "...."],
            &["T!..", "....", "..AT", "...."],
            &["T!..", "....", "..!T", "...."],
            // A tent with no tree.
            &["TA.!", "....", "..AT", "...."],
            // A tree with nowhere for its tent.
            &["T-..", "-...", "..AT", "...."],
            // Two tents touching.
            &["T!..", ".T!.", "....", "...."],
            // More tents in a row than its number, and fewer squares
            // than it needs.
            &["T!!T", "....", "....", "...."],
            &["TA-T", "A---", "....", "...."],
            // Two answers.
            &["AT..", "....", ".TA.", "...."],
            &["AT...", ".....", ".TA..", ".....", "...TA"],
            &["TA.TA.", "......", "ATA.T.", "..T.A.", "T.....", "A..AT."],
            &["TA.TA.", "--.-..", "ATA.T.", "..T.!.", "T.....", "A..AT."],
            &["TATAT", ".A...", "AT.AT", ".TA..", "A...T", "T..AT", "..A.A", ".T.T."],
            &["T!T!T", ".!...", "!T.!T", ".T!..", "!...T", "T..!T", "..!.!", ".T.T."],
        ];
        let mut answers = [0; 3];
        for rows in boards {
            let (p, desc) = drawn(rows);
            let ours = rust_solve(&p, &desc);
            assert_eq!(ours, c_solve(&p, &desc), "{p}:{desc}");
            answers[match &ours {
                Ok(_) => 0,
                Err(e) if e.contains("consistent") => 1,
                Err(_) => 2,
            }] += 1;
        }
        assert!(answers.iter().all(|&n| n >= 2), "{answers:?}");

        // And the same at random: solutions with some trees moved or
        // marks put in.
        let mut rs = RandomState::new(b"drawn");
        let mut answers = [0; 3];
        for round in 0..400 {
            let p = ["4x4de", "5x7dt", "8x8dt", "6x5de"][round % 4];
            // From a puzzle, or from tents and trees that need not make
            // one.
            let s = if round % 2 == 0 {
                let (desc, aux) = rust_desc(p, &format!("drawn{}", round / 8));
                played(&game(p, &desc), &aux)
            } else {
                let pp = params(p);
                let mut maker = Maker::new(pp.w, pp.h);
                while !(maker.place_tents(&mut rs) && maker.place_trees(&mut rs)) {}
                maker.is_good(pp.diff);
                let mut s = game(p, &maker.desc());
                s.grid.copy_from_slice(&maker.grid);
                s
            };
            let (w, h) = (s.w as usize, s.h as usize);
            let mut rows: Vec<Vec<u8>> = (0..h)
                .map(|y| {
                    (0..w)
                        .map(|x| match s.grid[y * w + x] {
                            TREE => b'T',
                            TENT => b'A',
                            _ => b'.',
                        })
                        .collect()
                })
                .collect();
            for _ in 0..rs.upto(3) {
                let (x, y) = (rs.upto(w as _) as usize, rs.upto(h as _) as usize);
                rows[y][x] = match (rows[y][x], rs.upto(3)) {
                    (b'T', 0) => b'.',
                    (b'T', _) => b'T',
                    (b'A', 0) => b'!',
                    (b'A', 1) => b'-',
                    (b'A', _) => b'.',
                    (_, 0) => b'!',
                    (_, 1) => b'-',
                    _ => b'T',
                };
            }
            let rows: Vec<&str> = rows.iter().map(|r| core::str::from_utf8(r).unwrap()).collect();
            let (p, desc) = drawn(&rows);
            let ours = rust_solve(&p, &desc);
            assert_eq!(ours, c_solve(&p, &desc), "{p}:{desc}");
            answers[match &ours {
                Ok(_) => 0,
                Err(e) if e.contains("consistent") => 1,
                Err(_) => 2,
            }] += 1;
        }
        assert!(answers.iter().all(|&n| n >= 10), "{answers:?}");
    }

    /// What the C works out for a row by going through every way of
    /// putting its tents in.
    fn every_way(len: usize, locs: &[usize], k: i32) -> Option<(Vec<u8>, Vec<u8>)> {
        let n = locs.len();
        let mut place: Vec<u8> = (0..n).map(|j| if (j as i32) < k { TENT } else { NONTENT }).collect();
        let mut mrow = vec![MAGIC; 3 * len];
        loop {
            let valid = (0..n.saturating_sub(1))
                .all(|j| !(place[j] == TENT && place[j + 1] == TENT && locs[j + 1] == locs[j] + 1));
            if valid {
                let mut trow = vec![MAGIC; len];
                trow.extend(vec![BLANK; 2 * len]);
                for j in 0..n {
                    trow[locs[j]] = place[j];
                    if place[j] == TENT {
                        for jj in locs[j].saturating_sub(1)..(locs[j] + 2).min(len) {
                            trow[len + jj] = NONTENT;
                            trow[2 * len + jj] = NONTENT;
                        }
                    }
                }
                for j in 0..3 * len {
                    if trow[j] == MAGIC {
                        continue;
                    }
                    mrow[j] = if mrow[j] == MAGIC || mrow[j] == trow[j] { trow[j] } else { BLANK };
                }
            }

            // The next way: the last tent that can move along one does,
            // and those after it come back next to it.
            let mut p = 0;
            let mut j = n as i32 - 1;
            while j > 0 {
                let ju = j as usize;
                if place[ju] == TENT {
                    p += 1;
                }
                if place[ju] == NONTENT && place[ju - 1] == TENT {
                    place[ju - 1] = NONTENT;
                    place[ju] = TENT;
                    let mut at = ju;
                    for _ in 0..p {
                        at += 1;
                        place[at] = TENT;
                    }
                    for q in place[at + 1..].iter_mut() {
                        *q = NONTENT;
                    }
                    break;
                }
                j -= 1;
            }
            if j <= 0 {
                break;
            }
        }
        if mrow[locs[0]] == MAGIC {
            return None;
        }
        assert_eq!(mrow[len..2 * len], mrow[2 * len..]);
        Some((mrow[..len].to_vec(), mrow[len..2 * len].to_vec()))
    }

    #[test]
    fn a_row_is_read_as_by_going_through_every_way() {
        let mut rs = RandomState::new(b"rows");
        let mut line = Line::new(80);
        let (mut possible, mut impossible, mut forced) = (0, 0, 0);
        for round in 0..6000 {
            let len = 1 + rs.upto(if round % 50 == 0 { 20 } else { 12 }) as usize;
            let density = 1 + rs.upto(4);
            let locs: Vec<usize> = (0..len).filter(|_| rs.upto(4) < density).collect();
            if locs.is_empty() {
                continue;
            }
            let k = rs.upto(locs.len() as u64 + 4) as i32 - 2;
            line.locs.clear();
            line.locs.extend(&locs);
            let ours =
                line.look(len, k, true).then(|| (line.main[..len].to_vec(), line.side[..len].to_vec()));
            assert_eq!(ours, every_way(len, &locs, k), "{len} {locs:?} {k}");
            match &ours {
                Some((main, side)) => {
                    possible += 1;
                    forced += main.iter().chain(side).filter(|&&m| m == TENT || m == NONTENT).count();
                }
                None => impossible += 1,
            }
        }
        assert!(possible > 1000 && impossible > 1000 && forced > 1000, "{possible} {impossible} {forced}");

        // Rows too long to go through, with more tents than fit in one
        // 64-bit word.
        for (len, k, gap) in [(70, 35, 1), (400, 130, 2), (400, 200, 1), (399, 200, 1), (300, 64, 3)] {
            let mut line = Line::new(len);
            line.locs.extend((0..len).filter(|j| j % (gap + 1) != gap || gap == 1));
            let ok = line.look(len, k, true);
            // Every other square of all of them is the one way to fit
            // half, when there is an odd number.
            if gap == 1 {
                assert_eq!(ok, k as usize <= len.div_ceil(2), "{len} {k}");
                if ok && len % 2 == 1 && k as usize == len.div_ceil(2) {
                    assert!((0..len).all(|j| line.main[j] == if j % 2 == 0 { TENT } else { NONTENT }));
                    assert!(line.side[..len].iter().all(|&m| m == NONTENT));
                } else if ok {
                    assert!(line.main[..len].iter().all(|&m| m == BLANK));
                }
            } else {
                assert!(ok);
            }
        }
    }

    /// A solution that need not make a puzzle.
    fn any_solution(p: &str, rs: &mut RandomState, closely: bool) -> Maker {
        let pp = params(p);
        let mut maker = Maker::new(pp.w, pp.h);
        loop {
            if closely {
                maker.place_tents_closely(rs);
            } else if !maker.place_tents(rs) {
                continue;
            }
            if maker.place_trees(rs) {
                return maker;
            }
        }
    }

    /// No two tents next to each other, a fifth of the squares of each
    /// kind, and each tent's tree beside it and its own.
    fn assert_legal(maker: &Maker, what: &str) {
        let (w, h) = (maker.w, maker.h);
        let wh = (w * h) as usize;
        let mut trees = vec![false; wh];
        for i in 0..wh {
            if maker.grid[i] != TENT {
                continue;
            }
            assert_eq!(maker.within(i, 1).filter(|&j| maker.grid[j] == TENT).count(), 1, "{what}");
            let tree = maker.tree_of[i] as usize;
            assert_eq!(maker.grid[tree], TREE, "{what}");
            assert!(beside(w, h, i as i32 % w, i as i32 / w).any(|(_, p2)| p2 == tree), "{what}");
            assert!(!core::mem::replace(&mut trees[tree], true), "{what}");
        }
        for kind in [TENT, TREE] {
            assert_eq!(maker.grid.iter().filter(|&&g| g == kind).count(), wh / 5, "{what}");
        }
    }

    #[test]
    fn tents_are_put_closely_where_they_would_not_all_go_on() {
        let mut rs = RandomState::new(b"closely");
        for p in ["8x8", "30x30", "45x45", "70x70", "120x60", "4x90", "200x7"] {
            for _ in 0..3 {
                let maker = any_solution(p, &mut rs, true);
                assert_legal(&maker, p);
            }
        }
        // At 70x70 they never all go on the C's way.
        let mut maker = Maker::new(70, 70);
        assert!((0..200).all(|_| !maker.place_tents(&mut rs)));
    }

    #[test]
    fn the_quick_solver_stops_where_the_solver_does() {
        let mut rs = RandomState::new(b"quick");
        let mut verdicts = [0; 2];
        for round in 0..300 {
            let p = ["4x4", "6x5", "8x8", "10x10", "13x9", "15x15", "20x20", "33x33", "9x40"][round % 9];
            let mut maker = any_solution(p, &mut rs, round % 2 == 0);
            let (w, h) = (maker.w, maker.h);
            for diff in [DIFF_EASY, DIFF_TRICKY] {
                let mut stuck = Vec::new();
                let solved = maker.solve(diff, &mut stuck);
                let ret =
                    tents_solve(w, h, &maker.puzzle, &maker.numbers, &mut maker.soln, &mut maker.sc, diff);
                assert_eq!(ret, if solved { 1 } else { 2 }, "{p} {round}");
                assert_eq!(solved, stuck.is_empty());
                assert_eq!(maker.quick.soln, maker.soln, "{p} {round}");
                assert_eq!(maker.quick.links, maker.sc.links, "{p} {round}");
                verdicts[solved as usize] += 1;
            }
        }
        assert!(verdicts.iter().all(|&n| n > 50), "{verdicts:?}");
    }

    #[test]
    fn puzzles_made_the_other_way_are_good() {
        for (p, seeds) in [
            ("4x4de", 3),
            ("4x4dt", 2),
            ("5x4dt", 3),
            ("8x8de", 3),
            ("8x8dt", 3),
            ("15x15dt", 2),
            ("25x25de", 2),
            ("40x40dt", 2),
            ("4x60de", 2),
            ("90x5dt", 2),
            ("70x70dt", 1),
        ] {
            for seed in 0..seeds {
                let pr = params(p);
                let mut rs = RandomState::new(format!("other{seed}").as_bytes());
                let (desc, aux) = generate(&pr, &mut rs, Some(0));
                assert_eq!(c_validate_desc(p, desc.as_bytes()), None, "{p} {desc}");
                let s = game(p, &desc);
                assert_eq!(rust_solve(p, &desc), Ok(aux.clone()), "{p} {desc}");
                let (w, h) = (s.w, s.h);
                assert_eq!(s.grid.iter().filter(|&&g| g == TREE).count(), (w * h / 5) as usize);
                // It needs the rules of its difficulty.
                if pr.diff > DIFF_EASY && (w > 4 || h > 4) {
                    let mut soln = s.grid.clone();
                    let mut sc = Scratch::new(w, h);
                    assert_eq!(tents_solve(w, h, &s.grid, &s.numbers, &mut soln, &mut sc, DIFF_EASY), 2);
                }
                // No row or column is empty.
                let done = played(&s, &aux);
                assert!((0..w).all(|x| (0..h).any(|y| done.grid[(y * w + x) as usize] != NONTENT)));
                assert!((0..h).all(|y| (0..w).any(|x| done.grid[(y * w + x) as usize] != NONTENT)));

                // And the C takes the solution for one. (Its solver
                // goes through every way of filling a row, which is
                // too many in a long one.)
                if w.max(h) <= 25 {
                    assert_eq!(c_solve(p, &desc), Ok(aux.clone()), "{p} {desc}");
                }
                let theirs = c_play(p, &desc, &[&aux]);
                assert_eq!(rust_play(p, &desc, &[&aux]), theirs, "{p} {desc}");
                assert_eq!(theirs.unwrap()[1].1, 1, "{p} {desc}");
            }
        }
    }

    #[test]
    fn large_puzzles_are_made_without_the_tries_the_c_needs() {
        for p in ["45x45dt", "100x100de", "6x150dt"] {
            let (desc, aux) = with_original_generators(false, || rust_desc(p, "large"));
            assert_eq!(rust_solve(p, &desc), Ok(aux), "{p}");
        }
    }

    #[test]
    fn the_original_generator_can_be_asked_for() {
        // Where the C's way does not take long the puzzle is the C's
        // either way.
        for (p, seed) in [("8x8dt", "a"), ("15x15de", "b"), ("20x20dt", "c")] {
            let original = with_original_generators(true, || rust_desc(p, seed));
            assert_eq!(original, c_desc(p, seed));
            assert_eq!(with_original_generators(false, || rust_desc(p, seed)), original);
        }
        with_original_generators(true, || compare(c(), &tents, Some("10x10dt"), "original", 3, 100, ""));
        // Without a limit on the tries it is the C's way and nothing
        // else, where the limit would have been reached.
        let pr = params("22x22dt");
        let unlimited = generate(&pr, &mut RandomState::new(b"limit3"), None);
        let limited = generate(&pr, &mut RandomState::new(b"limit3"), Some(2));
        assert_ne!(unlimited, limited);
        assert_eq!(rust_solve("22x22dt", &limited.0), Ok(limited.1));
        // It is no part of a game's parameters.
        assert_eq!(Tents::configure(&params("40x40")).len(), 3);
        assert_eq!(Tents::encode_params(&params("40x40dt"), true), "40x40dt");
    }

    fn ui() -> Ui {
        Ui { dsx: -1, dsy: -1, dex: -1, dey: -1, drag_button: -1, drag_ok: false, cx: 0, cy: 0, cdisp: false }
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        DrawState {
            tilesize,
            started: false,
            drawn: vec![MAGIC as i32; (state.w * state.h) as usize],
            numbersdrawn: vec![2; (state.w + state.h) as usize],
            cx: -1,
            cy: -1,
        }
    }

    /// Trees in two corners, with their tents beside them along the top
    /// and bottom.
    const SMALL: (&str, &str) = ("4x4", "_n_,0,1,1,0,1,0,0,1");

    #[test]
    fn a_touch_goes_round_and_a_drag_clears_a_line() {
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 32);
        let mut ui = ui();
        // The grid starts half a square in.
        let at = |x: i32| ds.coord(x) + 16;
        assert_eq!(
            (ds.fromcoord(at(0)), ds.fromcoord(at(3)), ds.fromcoord(15), ds.fromcoord(at(4))),
            (0, 3, -1, 4)
        );
        let go = |s: &State, ui: &mut Ui, x: i32, y: i32, b: i32| {
            Tents::interpret_move(s, ui, Some(&ds), at(x), at(y), b)
        };

        // Blank, tent, not a tent and blank again with one button, and
        // the other way round with the other.
        assert_eq!(go(&s, &mut ui, 1, 0, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(go(&s, &mut ui, 1, 0, ffi::LEFT_RELEASE), Move::Make("T1,0".into()));
        assert_eq!(ui.drag_button, -1);
        let tent = played(&s, "T1,0");
        go(&tent, &mut ui, 1, 0, ffi::LEFT_BUTTON);
        assert_eq!(go(&tent, &mut ui, 1, 0, ffi::LEFT_RELEASE), Move::Make("N1,0".into()));
        let not = played(&s, "N1,0");
        go(&not, &mut ui, 1, 0, ffi::LEFT_BUTTON);
        assert_eq!(go(&not, &mut ui, 1, 0, ffi::LEFT_RELEASE), Move::Make("B1,0".into()));
        go(&s, &mut ui, 1, 0, ffi::RIGHT_BUTTON);
        assert_eq!(go(&s, &mut ui, 1, 0, ffi::RIGHT_RELEASE), Move::Make("N1,0".into()));
        go(&not, &mut ui, 1, 0, ffi::RIGHT_BUTTON);
        assert_eq!(go(&not, &mut ui, 1, 0, ffi::RIGHT_RELEASE), Move::Make("T1,0".into()));
        go(&tent, &mut ui, 1, 0, ffi::RIGHT_BUTTON);
        assert_eq!(go(&tent, &mut ui, 1, 0, ffi::RIGHT_RELEASE), Move::Make("B1,0".into()));

        // A tree is not changed, and off the grid is nothing.
        go(&s, &mut ui, 0, 0, ffi::LEFT_BUTTON);
        assert_eq!(go(&s, &mut ui, 0, 0, ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(go(&s, &mut ui, 4, 0, ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!(go(&s, &mut ui, 0, -1, ffi::RIGHT_BUTTON), Move::Unused);
        assert_eq!(go(&s, &mut ui, 1, 1, ffi::LEFT_RELEASE), Move::Unused);
        assert_eq!(go(&s, &mut ui, 1, 1, ffi::LEFT_DRAG), Move::Unused);
        assert_eq!(go(&s, &mut ui, 1, 1, ffi::MIDDLE_BUTTON), Move::Unused);

        // A drag along a row makes its blank squares not tents and
        // leaves the rest, with either button; it keeps to the row or
        // column it has gone further along.
        let start = played(&s, "T1,1;N2,1");
        for (down, drag, up) in [
            (ffi::LEFT_BUTTON, ffi::LEFT_DRAG, ffi::LEFT_RELEASE),
            (ffi::RIGHT_BUTTON, ffi::RIGHT_DRAG, ffi::RIGHT_RELEASE),
        ] {
            go(&start, &mut ui, 0, 1, down);
            assert_eq!(go(&start, &mut ui, 2, 1, drag), Move::UiUpdate);
            assert_eq!(go(&start, &mut ui, 3, 2, drag), Move::UiUpdate);
            assert_eq!((ui.dex, ui.dey), (3, 1));
            assert_eq!(ui.drag_xform(0, 1, BLANK), NONTENT);
            assert_eq!(ui.drag_xform(1, 1, TENT), TENT);
            assert_eq!(ui.drag_xform(0, 2, BLANK), BLANK);
            assert_eq!(go(&start, &mut ui, 3, 2, up), Move::Make("N0,1;N3,1".into()));

            go(&start, &mut ui, 3, 3, down);
            go(&start, &mut ui, 2, 0, drag);
            assert_eq!((ui.dex, ui.dey), (3, 0));
            assert_eq!(go(&start, &mut ui, 3, 0, up), Move::Make("N3,0;N3,1;N3,2".into()));
        }
        // Over squares that are all settled it does nothing, and let go
        // off the grid it is given up.
        let full = played(&start, "N0,1;N3,1");
        go(&full, &mut ui, 0, 1, ffi::LEFT_BUTTON);
        go(&full, &mut ui, 3, 1, ffi::LEFT_DRAG);
        assert_eq!(go(&full, &mut ui, 3, 1, ffi::LEFT_RELEASE), Move::UiUpdate);
        go(&start, &mut ui, 0, 1, ffi::LEFT_BUTTON);
        go(&start, &mut ui, 3, 1, ffi::LEFT_DRAG);
        assert_eq!(go(&start, &mut ui, 5, 1, ffi::LEFT_DRAG), Move::UiUpdate);
        assert!(!ui.drag_ok);
        assert_eq!(go(&start, &mut ui, 5, 1, ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(ui.drag_button, -1);

        // A touch hides the cursor.
        ui.cdisp = true;
        go(&s, &mut ui, 1, 0, ffi::LEFT_BUTTON);
        assert!(!ui.cdisp);
    }

    #[test]
    fn the_cursor_places_and_sweeps() {
        let s = game(SMALL.0, SMALL.1);
        let mut ui = ui();
        let key = |s: &State, ui: &mut Ui, b: i32| Tents::interpret_move(s, ui, None, 0, 0, b);

        // The first key only shows it.
        assert_eq!(Tents::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"");
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cdisp);
        // It starts on a tree, where nothing can be done.
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_SELECT), Move::Unused);
        assert_eq!(key(&s, &mut ui, 'T' as i32), Move::Unused);
        assert_eq!(Tents::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"");

        assert_eq!(key(&s, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(Tents::current_key_label(&ui, &s, ffi::CURSOR_SELECT), c"Tent");
        assert_eq!(Tents::current_key_label(&ui, &s, ffi::CURSOR_SELECT2), c"Green");
        assert_eq!(Tents::current_key_label(&ui, &s, ffi::CURSOR_UP), c"");
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_SELECT), Move::Make("T1,0".into()));
        assert_eq!(key(&s, &mut ui, ffi::CURSOR_SELECT2), Move::Make("N1,0".into()));
        for c in ['T', 'N', 'B'] {
            assert_eq!(key(&s, &mut ui, c as i32), Move::Make(format!("{c}1,0")));
        }
        assert_eq!(key(&s, &mut ui, 'X' as i32), Move::Unused);
        for mv in ["T1,0", "N1,0"] {
            let set = played(&s, mv);
            assert_eq!(Tents::current_key_label(&ui, &set, ffi::CURSOR_SELECT), c"Clear");
            assert_eq!(Tents::current_key_label(&ui, &set, ffi::CURSOR_SELECT2), c"Clear");
            assert_eq!(key(&set, &mut ui, ffi::CURSOR_SELECT), Move::Make("B1,0".into()));
            assert_eq!(key(&set, &mut ui, ffi::CURSOR_SELECT2), Move::Make("B1,0".into()));
        }

        // With Shift the squares left and arrived at are made not tents
        // if blank; with Ctrl, tents are too.
        let tent = played(&s, "T2,0");
        assert_eq!(key(&tent, &mut ui, ffi::CURSOR_RIGHT | ffi::MOD_SHFT), Move::Make("N1,0".into()));
        assert_eq!((ui.cx, ui.cy), (2, 0));
        assert_eq!(key(&tent, &mut ui, ffi::CURSOR_DOWN | ffi::MOD_CTRL), Move::Make("N2,0;N2,1".into()));
        assert_eq!(key(&tent, &mut ui, ffi::CURSOR_UP | ffi::MOD_SHFT), Move::Make("N2,1".into()));
        // Against the edge there is one square, and it may be settled.
        assert_eq!(key(&tent, &mut ui, ffi::CURSOR_UP | ffi::MOD_SHFT), Move::NoEffect);
        assert_eq!(key(&tent, &mut ui, ffi::CURSOR_UP | ffi::MOD_CTRL), Move::Make("N2,0".into()));

        Tents::set_cursor_visibility(&mut ui, false);
        assert!(!ui.cdisp);
        let ds = drawstate(&s, 32);
        assert_eq!(Tents::cursor_location(&ui, &ds, &s, &params("4x4")), None);
        ui.cdisp = true;
        assert_eq!(Tents::cursor_location(&ui, &ds, &s, &params("4x4")), Some((80, 16, 32, 32)));
        assert_eq!(Tents::compute_size(&params("4x6"), 32, None), (192, 256));
    }

    #[test]
    fn finishing_flashes_unless_solved_for_you() {
        let s = game(SMALL.0, SMALL.1);
        let mut ui = ui();
        let nearly = played(&s, "T1,0");
        let done = played(&nearly, "T2,3");
        assert!(done.completed && !done.used_solve && !nearly.completed);
        assert_eq!(Tents::status(&done), 1);
        assert_eq!(Tents::flash_length(&nearly, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Tents::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert!(Tents::changed_state(&mut ui, Some(&nearly), &done));
        assert!(!Tents::changed_state(&mut ui, None, &done));
        assert!(!Tents::changed_state(&mut ui, Some(&done), &done));

        let solved = played(&s, &Tents::solve(&s, &s, None).unwrap());
        assert!(solved.completed && solved.used_solve);
        assert_eq!(
            solved.grid,
            played(&done, "N1,1")
                .grid
                .iter()
                .map(|&g| if g == BLANK { NONTENT } else { g })
                .collect::<Vec<_>>()
        );
        assert_eq!(Tents::flash_length(&s, &solved, 1, &mut ui), 0.0);
        assert!(!Tents::changed_state(&mut ui, Some(&s), &solved));

        // The right number of tents is not enough: these are in the
        // wrong columns, those touch, and the last pair share a tree.
        assert!(!played(&s, "T0,1;T3,2").completed);
        let (p, desc) = drawn(&["T...", "A...", ".AT.", "...."]);
        assert!(!played(&game(&p, &desc), "T0,1;T1,2").completed);
        let (p, desc) = drawn(&["ATA.", "....", "....", "...T"]);
        assert!(!played(&game(&p, &desc), "T0,0;T2,0").completed);
        assert_eq!(drawn(&["TA..", "....", "....", "..AT"]).1, SMALL.1);
    }

    #[test]
    fn mistakes_are_marked() {
        let (w, h) = (4, 4);
        let wh = (w * h) as usize;
        let errs = |s: &State| s.find_errors(&s.grid);
        let over = 1 << ERR_OVERCOMMITTED;

        // Nothing to begin with, nor with the solution in.
        let s = game(SMALL.0, SMALL.1);
        assert!(errs(&s).iter().all(|&e| e == 0));
        assert!(errs(&played(&s, "T1,0;T2,3")).iter().all(|&e| e == 0));

        // Too many in a column, and too few squares left in a row.
        let e = errs(&played(&s, "T1,0;T1,2"));
        assert_eq!(e[wh..], [0, 1, 0, 0, 0, 0, 1, 0]);
        let e = errs(&played(&s, "N1,0;N2,0;N3,0"));
        assert_eq!(e[wh..], [0, 0, 0, 0, 1, 0, 0, 0]);

        // Tents side by side, one above another, and corner to corner
        // both ways, are marked on the edge or corner between them.
        let e = errs(&played(&s, "T1,1;T2,1"));
        assert_eq!((e[5] & !over, e[6] & !over), (1 << ERR_ADJ_RIGHT, 1 << ERR_ADJ_LEFT));
        let e = errs(&played(&s, "T1,1;T1,2"));
        assert_eq!((e[5] & !over, e[9] & !over), (1 << ERR_ADJ_BOT, 1 << ERR_ADJ_TOP));
        for mv in ["T1,1;T2,2", "T2,1;T1,2"] {
            let e = errs(&played(&s, mv));
            assert_eq!(
                [e[5] & !over, e[6] & !over, e[9] & !over, e[10] & !over],
                [1 << ERR_ADJ_BOTRIGHT, 1 << ERR_ADJ_BOTLEFT, 1 << ERR_ADJ_TOPRIGHT, 1 << ERR_ADJ_TOPLEFT]
            );
        }

        // Two tents with one tree between them are marked, and a tent
        // with none; the tree is not, while it could still have one.
        let e = errs(&played(&s, "T1,0;T0,1"));
        assert_eq!((e[1] & over, e[4] & over, e[0] & over), (over, over, 0));
        let e = errs(&played(&s, "T2,1"));
        assert_eq!(e[6] & over, over);
        // A tree with nowhere left for a tent is.
        let e = errs(&played(&s, "N1,0;N0,1"));
        assert_eq!((e[0] & over, e[15] & over), (over, 0));
        let e = errs(&played(&s, "N1,0"));
        assert_eq!(e[0] & over, 0);
    }
}
