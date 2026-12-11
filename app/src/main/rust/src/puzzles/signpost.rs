//! Signpost: every square has an arrow, and the squares are to be linked
//! into one chain, each to a square its arrow points at, from 1 to the
//! last number. A port of `signpost.c`.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{
    move_cursor, Blitter, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc,
};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::{Cell, RefCell};
use core::f64::consts::PI;
use core::ffi::CStr;

const FLASH_SPIN: f32 = 0.7;

const NBACKGROUNDS: i32 = 16;

const COL_BACKGROUND: i32 = 0;
const COL_HIGHLIGHT: i32 = 1;
const COL_LOWLIGHT: i32 = 2;
const COL_GRID: i32 = 3;
const COL_CURSOR: i32 = 4;
const COL_ERROR: i32 = 5;
const COL_DRAG_ORIGIN: i32 = 6;
const COL_ARROW: i32 = 7;
const COL_ARROW_BG_DIM: i32 = 8;
const COL_EMPTY: i32 = 9;
const COL_NUMBER0: i32 = 10;
const COL_NUMBER: i32 = 11;
const COL_NUMBER_SET: i32 = 12;
const COL_NUMBER_SET_MID: i32 = 13;
/// Background colours.
const COL_B0: i32 = 14;
/// Mid arrow colours.
const COL_M0: i32 = COL_B0 + NBACKGROUNDS;
/// Dim arrow colours.
const COL_D0: i32 = COL_B0 + 2 * NBACKGROUNDS;
/// Dim background colours.
const COL_X0: i32 = COL_B0 + 3 * NBACKGROUNDS;
const NCOLOURS: usize = (COL_B0 + 4 * NBACKGROUNDS) as usize;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    force_corner_start: bool,
}

const DIR_MAX: usize = 8;
/// North, north-east, east and so on round.
const DIRSTRINGS: [&[u8; 2]; 8] = [b"N ", b"NE", b"E ", b"SE", b"S ", b"SW", b"W ", b"NW"];
const DXS: [i32; DIR_MAX] = [0, 1, 1, 1, 0, -1, -1, -1];
const DYS: [i32; DIR_MAX] = [-1, -1, 0, 1, 1, 1, 0, -1];

fn dir_opposite(d: i32) -> i32 {
    (d + 4) % 8
}

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    n: i32,
    completed: bool,
    used_solve: bool,
    impossible: bool,
    /// The direction of each square's arrow.
    dirs: Vec<i32>,
    /// The number in each square: 0 for none, 1 to n for a real number,
    /// and above that a place in a chain whose numbers are not known
    /// yet (the chain's colour times n + 1, plus the place).
    nums: Vec<i32>,
    flags: Vec<u32>,
    /// The square each square is linked to and from, or -1.
    next: Vec<i32>,
    prev: Vec<i32>,
    /// Which squares are in a chain together.
    dsf: RefCell<Dsf>,
    /// For each real number, the square it is in, or -1.
    numsi: Vec<i32>,
}

const FLAG_IMMUTABLE: u32 = 1;
const FLAG_ERROR: u32 = 2;

/// How long the C's way of filling the grid is kept up before the other
/// is used: this, over the square of the work in one try (the squares
/// times the longer side), is the number of tries.
const FILL_WORK: u64 = 320_000_000_000;

/// How many times over the number of squares a link of the chain is
/// changed in `fill_by_turning`.
const TURNS_PER_SQUARE: usize = 10;

/// The direction from one square to another, or -1 if they are not in
/// line.
fn whichdir(fromx: i32, fromy: i32, tox: i32, toy: i32) -> i32 {
    let mut dx = tox - fromx;
    let mut dy = toy - fromy;

    if dx != 0 && dy != 0 && dx.abs() != dy.abs() {
        return -1;
    }
    dx = dx.signum();
    dy = dy.signum();

    (0..DIR_MAX).find(|&i| dx == DXS[i] && dy == DYS[i]).map_or(-1, |i| i as i32)
}

/// Makes a puzzle: fills the grid with a chain at random, then gives
/// numbers until the solver can do it and takes back those it can do
/// without. If no set of numbers will do, it starts again with another
/// chain. After `tries` of the C's way of filling the grid, if there is
/// such a number, `fill_by_turning` is used.
fn generate(params: &Params, rs: &mut RandomState, tries: Option<u64>) -> String {
    let mut state = State::blank(params.w, params.h);
    let mut tried = 0;

    loop {
        state.blank_into();

        // Until the chain fills the grid.
        let (headi, taili) = loop {
            if tries.is_some_and(|tries| tried >= tries) {
                break state.fill_by_turning(rs, params.force_corner_start);
            }
            tried += 1;
            let (headi, taili) = if params.force_corner_start {
                (0, state.n - 1)
            } else {
                loop {
                    let headi = rs.upto(state.n as _) as i32;
                    let taili = rs.upto(state.n as _) as i32;
                    if headi != taili {
                        break (headi, taili);
                    }
                }
            };
            if state.new_game_fill(rs, headi, taili) {
                break (headi, taili);
            }
        };

        assert!(state.nums[headi as usize] <= state.n);
        assert!(state.nums[taili as usize] <= state.n);

        state.flags[headi as usize] |= FLAG_IMMUTABLE;
        state.flags[taili as usize] |= FLAG_IMMUTABLE;

        if state.new_game_strip(rs) {
            break;
        }
    }
    state.strip_nums();
    debug_assert!(state.clone().solve_state() > 0);
    state.generate_desc(false)
}

/// What stays the same about a filled grid while numbers are given and
/// taken back: which squares each arrow points at, and which point at
/// each square.
struct Lines {
    w: i32,
    n: i32,
    /// The squares each arrow points at, nearest first: those of square
    /// `i` are `out[out_at[i]..out_at[i + 1]]`. (The last square of the
    /// chain points at none.)
    out: Vec<u32>,
    out_at: Vec<u32>,
    /// The squares that point at each, likewise.
    inward: Vec<u32>,
    inward_at: Vec<u32>,
    /// Set if the solver's rules are ever found to contradict the chain
    /// the grid was filled with, which is not expected.
    broken: Cell<bool>,
}

impl Lines {
    fn new(state: &State) -> Lines {
        let (w, h) = (state.w, state.h);
        let n = state.n as usize;
        let mut out = Vec::new();
        let mut out_at = Vec::with_capacity(n + 1);
        let mut count = vec![0u32; n + 1];
        for i in 0..n {
            out_at.push(out.len() as u32);
            if state.nums[i] == state.n {
                continue;
            }
            let d = state.dirs[i] as usize;
            let (mut x, mut y) = (i as i32 % w + DXS[d], i as i32 / w + DYS[d]);
            while x >= 0 && y >= 0 && x < w && y < h {
                out.push((y * w + x) as u32);
                count[(y * w + x) as usize + 1] += 1;
                x += DXS[d];
                y += DYS[d];
            }
        }
        out_at.push(out.len() as u32);

        for j in 0..n {
            count[j + 1] += count[j];
        }
        let inward_at = count.clone();
        let mut inward = vec![0; out.len()];
        for i in 0..n {
            for &j in &out[out_at[i] as usize..out_at[i + 1] as usize] {
                inward[count[j as usize] as usize] = i as u32;
                count[j as usize] += 1;
            }
        }
        Lines { w, n: state.n, out, out_at, inward, inward_at, broken: Cell::new(false) }
    }

    fn out(&self, i: usize) -> &[u32] {
        &self.out[self.out_at[i] as usize..self.out_at[i + 1] as usize]
    }

    fn inward(&self, j: usize) -> &[u32] {
        &self.inward[self.inward_at[j] as usize..self.inward_at[j + 1] as usize]
    }

    /// How far apart two squares in line are.
    fn apart(&self, a: usize, b: usize) -> i32 {
        let (a, b) = (a as i32, b as i32);
        (a % self.w - b % self.w).abs().max((a / self.w - b / self.w).abs())
    }
}

/// The solver of `solve_state`, for a grid whose chain is known, kept up
/// as numbers are given: it makes the links `solve_state` would make from
/// the same numbers, and looks again only at squares for which something
/// has changed, where `solve_state` goes round the whole grid until a
/// round makes no link.
///
/// That they end with the same links rests on two things. Every link
/// either makes is one of the chain the grid was filled with, since each
/// rule holds of any chain that fits the numbers. And a square that a
/// rule links from some numbers and links is linked from those and more:
/// more of either only rules squares out, but for one case. (A square is
/// taken to fit a gap in the numbers of no length at all. But then the
/// number after is on the grid, in line, and the link is made to it.)
/// So neither can stop short of the other, in whatever order the squares
/// are looked at.
#[derive(Clone)]
struct Links<'a> {
    lines: &'a Lines,
    next: Vec<i32>,
    prev: Vec<i32>,
    /// The number of each square that has one, given or worked out from
    /// one given in its chain, and 0 for the rest.
    num: Vec<i32>,
    /// The square with each number, or -1.
    at: Vec<i32>,
    /// For each number on the grid, the next that is on the grid above
    /// it and below it.
    above: Vec<i32>,
    below: Vec<i32>,
    /// For the first and last square of each chain, the other, and how
    /// many squares the chain has.
    far: Vec<u32>,
    size: Vec<i32>,
    nlinks: i32,
    /// The squares to look at again, as one to link from (`2 * i`) or to
    /// (`2 * i + 1`), and whether each is on the list.
    todo: Vec<u32>,
    listed: Vec<bool>,
}

impl<'a> Links<'a> {
    /// With the first and last numbers given, and no links.
    fn new(lines: &'a Lines, state: &State) -> Links<'a> {
        let n = lines.n as usize;
        let mut links = Links {
            lines,
            next: vec![-1; n],
            prev: vec![-1; n],
            num: vec![0; n],
            at: vec![-1; n + 2],
            above: vec![0; n + 2],
            below: vec![0; n + 2],
            far: (0..n as u32).collect(),
            size: vec![1; n],
            nlinks: 0,
            todo: (0..2 * n as u32).rev().collect(),
            listed: vec![true; 2 * n],
        };
        for i in 0..n {
            if state.nums[i] == 1 || state.nums[i] == lines.n {
                links.num[i] = state.nums[i];
                links.at[state.nums[i] as usize] = i as i32;
            }
        }
        links.above[1] = lines.n;
        links.below[n] = 1;
        links
    }

    fn solved(&self) -> bool {
        self.nlinks == self.lines.n - 1
    }

    fn list(&mut self, what: u32) {
        if !self.listed[what as usize] {
            self.listed[what as usize] = true;
            self.todo.push(what);
        }
    }

    /// Something about the chain that ends or begins at `c` has changed
    /// that bears on what it can link to, or what can link to it.
    fn touch(&mut self, c: usize) {
        let lines = self.lines;
        if self.next[c] == -1 {
            self.list(2 * c as u32);
            for &j in lines.out(c) {
                self.list(2 * j + 1);
            }
        }
        if self.prev[c] == -1 {
            self.list(2 * c as u32 + 1);
            for &i in lines.inward(c) {
                self.list(2 * i);
            }
        }
    }

    /// Numbers the chain that begins at `head`, which had no numbers,
    /// from `start`.
    fn number(&mut self, head: usize, start: i32) {
        let tail = self.far[head] as usize;
        let (lo, hi) = (start, start + self.size[head] - 1);
        if lo <= 1 || hi >= self.lines.n {
            self.lines.broken.set(true);
            return;
        }
        let mut j = head as i32;
        let mut num = start;
        while j != -1 {
            self.num[j as usize] = num;
            self.at[num as usize] = j;
            self.above[num as usize] = num + 1;
            self.below[num as usize] = num - 1;
            num += 1;
            j = self.next[j as usize];
        }
        // They go between two numbers that were on the grid, and the
        // gaps beside those two are shorter now.
        let mut under = lo - 1;
        while self.at[under as usize] == -1 {
            under -= 1;
        }
        let over = self.above[under as usize];
        debug_assert!(over > hi);
        self.above[under as usize] = lo;
        self.below[lo as usize] = under;
        self.above[hi as usize] = over;
        self.below[over as usize] = hi;
        self.touch(head);
        self.touch(tail);
        self.touch(self.at[under as usize] as usize);
        self.touch(self.at[over as usize] as usize);
    }

    /// Gives the number of a square.
    fn give(&mut self, c: usize, num: i32) {
        if self.num[c] != 0 {
            debug_assert!(self.num[c] == num);
            return; // No more is known for that.
        }
        let mut head = c;
        let mut start = num;
        while self.prev[head] != -1 {
            head = self.prev[head] as usize;
            start -= 1;
        }
        self.number(head, start);
    }

    fn link(&mut self, a: usize, b: usize) {
        let lines = self.lines;
        debug_assert!(self.next[a] == -1 && self.prev[b] == -1);
        let (head, tail) = (self.far[a] as usize, self.far[b] as usize);
        let (before, after) = (self.size[a], self.size[b]);
        self.next[a] = b as i32;
        self.prev[b] = a as i32;
        self.nlinks += 1;
        // What `b` had numbers of its own to tell apart from, and what
        // `a` did.
        let (numa, numb) = (self.num[a], self.num[b]);
        if numa != 0 && numb == 0 {
            // (Numbered while it is still a chain of its own.)
            self.number(b, numa + 1);
        } else if numb != 0 && numa == 0 {
            self.next[a] = -1;
            self.number(head, numb - before);
            self.next[a] = b as i32;
        } else if numa != 0 && numa + 1 != numb {
            lines.broken.set(true);
        }
        self.far[head] = tail as u32;
        self.far[tail] = head as u32;
        self.size[head] = before + after;
        self.size[tail] = before + after;

        for &i in lines.inward(b) {
            self.list(2 * i);
        }
        for &j in lines.out(a) {
            self.list(2 * j + 1);
        }
        self.touch(head);
        self.touch(tail);
    }

    /// `isvalidmove`, for the last square of a chain and the first of
    /// one, with the arrow of the one known to point at the other.
    fn valid(&self, i: usize, j: usize) -> bool {
        let (from, to) = (self.num[i], self.num[j]);
        if to == 1 || self.far[i] as usize == j {
            return false;
        }
        if from != 0 && to != 0 {
            from + 1 == to
        } else if from != 0 {
            let gap = self.above[from as usize] - from - 1;
            gap == 0 || self.size[j] <= gap
        } else if to != 0 {
            let gap = to - self.below[to as usize] - 1;
            gap == 0 || self.size[i] <= gap
        } else {
            true
        }
    }

    /// Links square `i` to the one square it can link to, if there is
    /// only one.
    fn link_from(&mut self, i: usize) {
        let lines = self.lines;
        if self.next[i] != -1 || self.num[i] == lines.n {
            return;
        }
        let mut only = None;
        let mut several = false;
        for &j in lines.out(i) {
            let j = j as usize;
            if self.prev[j] != -1 || !self.valid(i, j) {
                continue;
            }
            if self.num[i] != 0 && self.num[j] != 0 {
                // The next number itself.
                only = Some(j);
                several = false;
                break;
            }
            several = only.is_some();
            only = Some(j);
        }
        match only {
            None => lines.broken.set(true),
            Some(j) if !several => self.link(i, j),
            Some(_) => {}
        }
    }

    /// Links to square `j` the one square that can link to it, if there
    /// is only one.
    fn link_to(&mut self, j: usize) {
        let lines = self.lines;
        if self.prev[j] != -1 || self.num[j] == 1 {
            return;
        }
        let mut only = None;
        let mut several = false;
        for &i in lines.inward(j) {
            let i = i as usize;
            if self.next[i] != -1 || self.num[i] == lines.n || !self.valid(i, j) {
                continue;
            }
            // A square that has the next number in line with it looks
            // no further than that.
            if self.num[i] != 0 {
                let next = self.at[self.num[i] as usize + 1];
                if next != -1 && next as usize != j && lines.apart(i, next as usize) < lines.apart(i, j) {
                    continue;
                }
            }
            several = only.is_some();
            only = Some(i);
            if several {
                break;
            }
        }
        match only {
            None => lines.broken.set(true),
            Some(i) if !several => self.link(i, j),
            Some(_) => {}
        }
    }

    /// Makes every link there is to make. Says whether that is all of
    /// them.
    fn run(&mut self) -> bool {
        while let Some(what) = self.todo.pop() {
            self.listed[what as usize] = false;
            if self.lines.broken.get() {
                break;
            }
            if what % 2 == 0 {
                self.link_from(what as usize / 2);
            } else {
                self.link_to(what as usize / 2);
            }
        }
        self.solved()
    }
}

/// A chain's first square, and the number it would like to start at.
struct HeadMeta {
    /// The square.
    i: i32,
    /// The length of the chain.
    sz: i32,
    /// The number to start at, if there is a preference.
    start: i32,
    /// 0 for no preference (it takes the next colour free), and -1 once
    /// it has been found to want the colour of a longer chain.
    preference: i32,
}

impl State {
    fn blank(w: i32, h: i32) -> State {
        let n = (w * h) as usize;
        State {
            w,
            h,
            n: w * h,
            completed: false,
            used_solve: false,
            impossible: false,
            dirs: vec![0; n],
            nums: vec![0; n],
            flags: vec![0; n],
            next: vec![-1; n],
            prev: vec![-1; n],
            dsf: RefCell::new(Dsf::new(n)),
            numsi: vec![-1; n + 1],
        }
    }

    /// `blank_game_into`: everything but the record of chains and the
    /// three flags.
    fn blank_into(&mut self) {
        self.dirs.fill(0);
        self.nums.fill(0);
        self.flags.fill(0);
        self.next.fill(-1);
        self.prev.fill(-1);
        self.numsi.fill(-1);
    }

    fn ingrid(&self, x: i32, y: i32) -> bool {
        x >= 0 && x < self.w && y >= 0 && y < self.h
    }

    fn is_real_num(&self, num: i32) -> bool {
        num > 0 && num <= self.n
    }

    fn whichdiri(&self, fromi: i32, toi: i32) -> i32 {
        let w = self.w;
        whichdir(fromi % w, fromi / w, toi % w, toi / w)
    }

    /// Whether the arrow in one square points at another.
    fn ispointing(&self, mut fromx: i32, mut fromy: i32, tox: i32, toy: i32) -> bool {
        let from = (fromy * self.w + fromx) as usize;
        let dir = self.dirs[from] as usize;

        // A square does not point at itself, and the last number points
        // at nothing.
        if (fromx, fromy) == (tox, toy) || self.nums[from] == self.n {
            return false;
        }

        while self.ingrid(fromx, fromy) {
            if (fromx, fromy) == (tox, toy) {
                return true;
            }
            fromx += DXS[dir];
            fromy += DYS[dir];
        }
        false
    }

    fn ispointingi(&self, fromi: i32, toi: i32) -> bool {
        let w = self.w;
        self.ispointing(fromi % w, fromi / w, toi % w, toi / w)
    }

    /// Whether the chain at (x, y) would fit in the gap between `num`
    /// and the next number present above it (`d` is 1) or below (-1).
    fn move_couldfit(&self, num: i32, d: i32, x: i32, y: i32) -> bool {
        let i = (y * self.w + x) as usize;
        assert!(d != 0);

        self.fits_gap(self.gap(num, d), num, d, i)
    }

    /// The count of numbers missing from the grid between `num` and the
    /// next there is above it or below, or the end.
    fn gap(&self, num: i32, d: i32) -> i32 {
        let mut n = num + d;
        let mut gap = 0;
        while self.is_real_num(n) && self.numsi[n as usize] == -1 {
            n += d;
            gap += 1;
        }
        gap
    }

    fn fits_gap(&self, gap: i32, num: i32, d: i32, i: usize) -> bool {
        if gap == 0 {
            // No gap: only the move that links the two numbers will do.
            return self.nums[i] != num + d;
        }
        if self.prev[i] == -1 && self.next[i] == -1 {
            return true; // A square on its own always fits.
        }

        self.dsf.borrow_mut().size(i) as i32 <= gap
    }

    fn isvalidmove(&self, clever: bool, fromx: i32, fromy: i32, tox: i32, toy: i32) -> bool {
        if !self.ingrid(fromx, fromy) || !self.ingrid(tox, toy) {
            return false;
        }
        let from = (fromy * self.w + fromx) as usize;
        let to = (toy * self.w + tox) as usize;

        // A square links only to where it points.
        if !self.ispointing(fromx, fromy, tox, toy) {
            return false;
        }

        let nfrom = self.nums[from];
        let nto = self.nums[to];

        // Not from the last number as given, nor to the 1 as given.
        if (nfrom == self.n && self.flags[from] & FLAG_IMMUTABLE != 0)
            || (nto == 1 && self.flags[to] & FLAG_IMMUTABLE != 0)
        {
            return false;
        }

        // Linking two squares of one chain would make a loop.
        if self.dsf.borrow_mut().equivalent(from, to) {
            return false;
        }

        // Two real numbers must be one apart.
        if self.is_real_num(nfrom) && self.is_real_num(nto) {
            if nfrom != nto - 1 {
                return false;
            }
        } else if clever && self.is_real_num(nfrom) {
            if !self.move_couldfit(nfrom, 1, tox, toy) {
                return false;
            }
        } else if clever && self.is_real_num(nto) && !self.move_couldfit(nto, -1, fromx, fromy) {
            return false;
        }

        true
    }

    /// Links one square to another, undoing any link either had that
    /// way.
    fn makelink(&mut self, from: i32, to: i32) {
        let (f, t) = (from as usize, to as usize);
        if self.next[f] != -1 {
            let old = self.next[f] as usize;
            self.prev[old] = -1;
        }
        self.next[f] = to;

        if self.prev[t] != -1 {
            let old = self.prev[t] as usize;
            self.next[old] = -1;
        }
        self.prev[t] = from;
    }

    /// Takes away every number not given, and every link.
    fn strip_nums(&mut self) {
        for i in 0..self.n as usize {
            if self.flags[i] & FLAG_IMMUTABLE == 0 {
                self.nums[i] = 0;
            }
        }
        self.next.fill(-1);
        self.prev.fill(-1);
        self.numsi.fill(-1);
        self.dsf.borrow_mut().reinit();
    }

    /// `dup_game_to`.
    fn copy_from(&mut self, from: &State) {
        self.completed = from.completed;
        self.used_solve = from.used_solve;
        self.impossible = from.impossible;
        self.dirs.copy_from_slice(&from.dirs);
        self.flags.copy_from_slice(&from.flags);
        self.nums.copy_from_slice(&from.nums);
        self.next.copy_from_slice(&from.next);
        self.prev.copy_from_slice(&from.prev);
        self.dsf.borrow_mut().copy_from(&from.dsf.borrow());
        self.numsi.copy_from_slice(&from.numsi);
    }

    /// A game from its description, or what is wrong with it.
    fn unpick_desc(params: &Params, desc: &[u8]) -> Result<State, &'static CStr> {
        let mut state = State::blank(params.w, params.h);
        let mut num = 0;
        let mut i = 0;

        for &c in desc {
            if i >= state.n as usize {
                return Err(c"Game description longer than expected");
            }

            if c.is_ascii_digit() {
                num = num * 10 + (c - b'0') as i32;
                if num > state.n {
                    return Err(c"Number out of range");
                }
            } else if (b'a'..b'a' + DIR_MAX as u8).contains(&c) {
                state.nums[i] = num;
                state.flags[i] = if num != 0 { FLAG_IMMUTABLE } else { 0 };
                num = 0;

                state.dirs[i] = (c - b'a') as i32;
                i += 1;
            } else {
                return Err(c"Invalid character in game description");
            }
        }
        if i < state.n as usize {
            return Err(c"Game description shorter than expected");
        }
        Ok(state)
    }

    /// The description of the board with the numbers it has now.
    fn generate_desc(&self, issolve: bool) -> String {
        let mut ret = String::new();
        if issolve {
            ret.push('S');
        }
        for i in 0..self.n as usize {
            if self.nums[i] != 0 {
                ret.push_str(&format!("{}", self.nums[i]));
            }
            ret.push((self.dirs[i] as u8 + b'a') as char);
        }
        ret
    }

    // ---- Making a game ----

    /// The squares with no number in line with square `i` in each of the
    /// eight directions, and the direction of each.
    fn cell_adj(&self, i: i32, ai: &mut Vec<i32>, ad: &mut Vec<i32>) {
        let (w, h) = (self.w, self.h);
        let (sx, sy) = (i % w, i / w);
        ai.clear();
        ad.clear();

        for a in 0..DIR_MAX {
            let (mut x, mut y) = (sx, sy);
            loop {
                x += DXS[a];
                y += DYS[a];
                if x < 0 || y < 0 || x >= w || y >= h {
                    break;
                }
                let newi = y * w + x;
                if self.nums[newi as usize] == 0 {
                    ai.push(newi);
                    ad.push(a as i32);
                }
            }
        }
    }

    /// Fills the grid with a chain from `headi` to `taili`, growing it
    /// from both ends by turns. Says whether it got all the way.
    fn new_game_fill(&mut self, rs: &mut RandomState, mut headi: i32, mut taili: i32) -> bool {
        let mut aidx = Vec::new();
        let mut adir = Vec::new();

        self.nums.fill(0);
        self.nums[headi as usize] = 1;
        self.nums[taili as usize] = self.n;

        self.dirs[taili as usize] = 0;
        let mut nfilled = 2;
        assert!(self.n > 1);

        while nfilled < self.n {
            // Grow from the head, going on while there is only one way.
            self.cell_adj(headi, &mut aidx, &mut adir);
            loop {
                if aidx.is_empty() {
                    return false;
                }
                let j = rs.upto(aidx.len() as _) as usize;
                self.dirs[headi as usize] = adir[j];
                self.nums[aidx[j] as usize] = self.nums[headi as usize] + 1;
                nfilled += 1;
                headi = aidx[j];
                self.cell_adj(headi, &mut aidx, &mut adir);
                if aidx.len() != 1 {
                    break;
                }
            }

            if nfilled == self.n {
                break;
            }

            // Grow back from the tail likewise.
            self.cell_adj(taili, &mut aidx, &mut adir);
            loop {
                if aidx.is_empty() {
                    return false;
                }
                let j = rs.upto(aidx.len() as _) as usize;
                self.dirs[aidx[j] as usize] = dir_opposite(adir[j]);
                self.nums[aidx[j] as usize] = self.nums[taili as usize] - 1;
                nfilled += 1;
                taili = aidx[j];
                self.cell_adj(taili, &mut aidx, &mut adir);
                if aidx.len() != 1 {
                    break;
                }
            }
        }
        // The two ends have met, and the head has to point at the tail.
        // If they are not in line, it has all been for nothing.
        self.dirs[headi as usize] = self.whichdiri(headi, taili);
        self.dirs[headi as usize] != -1
    }

    /// Fills the grid with a chain another way, which always works: a
    /// chain that goes along each row in turn, changed one link at a
    /// time. The end of a chain can be linked to any square in line with
    /// it, if the link that square had on that side is dropped: the
    /// part of the chain between the two is then walked the other way,
    /// and the square that lost its link is the new end. With `corners`
    /// the chain is made to go from the top left to the bottom right.
    /// Returns the first and last squares.
    fn fill_by_turning(&mut self, rs: &mut RandomState, corners: bool) -> (i32, i32) {
        let (w, h) = (self.w, self.h);
        let n = self.n as usize;
        assert!(n > 1);

        let mut path: Vec<i32> = Vec::with_capacity(n);
        for y in 0..h {
            for x in 0..w {
                path.push(y * w + if y % 2 == 0 { x } else { w - 1 - x });
            }
        }
        let mut pos = vec![0usize; n];
        for (at, &i) in path.iter().enumerate() {
            pos[i as usize] = at;
        }
        let inline = |a: i32, b: i32| whichdir(a % w, a / w, b % w, b / w) != -1;
        fn turn(path: &mut [i32], pos: &mut [usize], from: usize, to: usize) {
            path[from..=to].reverse();
            for at in from..=to {
                pos[path[at] as usize] = at;
            }
        }
        // A square in line with one end, picked at random, becomes that
        // end's neighbour in the chain.
        let mut near = Vec::new();
        let mut step = |path: &mut [i32], pos: &mut [usize], rs: &mut RandomState, head: bool| {
            let end = if head { path[0] } else { path[n - 1] };
            near.clear();
            for d in 0..DIR_MAX {
                let (mut x, mut y) = (end % w + DXS[d], end / w + DYS[d]);
                while x >= 0 && y >= 0 && x < w && y < h {
                    near.push(y * w + x);
                    x += DXS[d];
                    y += DYS[d];
                }
            }
            let at = pos[near[rs.upto(near.len() as _) as usize] as usize];
            if head {
                turn(path, pos, 0, at - 1);
            } else {
                turn(path, pos, at + 1, n - 1);
            }
        };

        for _ in 0..TURNS_PER_SQUARE * n {
            let head = rs.upto(2) == 0;
            step(&mut path, &mut pos, rs, head);
        }

        if corners {
            let last = self.n - 1;
            // The top left square can be made the first once the one
            // after it is in line with the first.
            while path[0] != 0 {
                let at = pos[0];
                if at == n - 1 {
                    step(&mut path, &mut pos, rs, false);
                } else if inline(path[0], path[at + 1]) {
                    turn(&mut path, &mut pos, 0, at);
                } else {
                    step(&mut path, &mut pos, rs, true);
                }
            }
            // And the bottom right the last, likewise, which leaves the
            // first where it is.
            while path[n - 1] != last {
                let at = pos[last as usize];
                if inline(path[at - 1], path[n - 1]) {
                    turn(&mut path, &mut pos, at, n - 1);
                } else {
                    step(&mut path, &mut pos, rs, false);
                }
            }
        }

        for at in 0..n {
            let i = path[at] as usize;
            self.nums[i] = at as i32 + 1;
            self.dirs[i] = if at + 1 < n { self.whichdiri(path[at], path[at + 1]) } else { 0 };
            debug_assert!(self.dirs[i] != -1);
        }
        (path[0], path[n - 1])
    }

    /// Given a grid with all its numbers, marks as given only as many
    /// as the solver needs. Says whether it found a set that would do.
    ///
    /// The C solves from nothing after each number it gives or takes
    /// back, which is as many times as there are squares, more or less.
    /// This comes to the same numbers with `Links`, which goes on from
    /// where it was when a number is given. Should that ever not hold,
    /// it is done the C's way.
    fn new_game_strip(&mut self, rs: &mut RandomState) -> bool {
        let before = rs.clone();
        let flags = self.flags.clone();
        match self.strip_quickly(rs) {
            Some(false) => return false,
            Some(true) => {
                let mut copy = self.clone();
                copy.strip_nums();
                if copy.solve_state() > 0 {
                    return true;
                }
            }
            None => {}
        }
        debug_assert!(false, "the two solvers disagree");
        *rs = before;
        self.flags = flags;
        self.new_game_strip_plainly(rs)
    }

    /// `new_game_strip`, or `None` if the solver came to something that
    /// is not so.
    fn strip_quickly(&mut self, rs: &mut RandomState) -> Option<bool> {
        let lines = Lines::new(self);
        let fewest = {
            let mut links = Links::new(&lines, self);
            links.run();
            links
        };
        if fewest.solved() {
            return (!lines.broken.get()).then_some(true);
        }

        let n = self.n as usize;
        let mut scratch: Vec<i32> = (0..self.n).collect();
        rs.shuffle(&mut scratch);

        // Give numbers at random, in squares the solver has not reached,
        // until it can do the whole grid.
        let mut links = fewest.clone();
        let mut solved = false;
        for &j in &scratch[..n] {
            let j = j as usize;
            if links.num[j] != 0 {
                continue; // The solver has a real number here already.
            }
            links.give(j, self.nums[j]);
            self.flags[j] |= FLAG_IMMUTABLE;
            if links.run() {
                solved = true;
                break;
            }
        }
        if !solved || lines.broken.get() {
            return (!lines.broken.get()).then_some(false);
        }

        // Those were given more or less at random, so now take away any
        // it can do without, each in its turn. Not the 1 or the last
        // number.
        let given: Vec<usize> = scratch[..n]
            .iter()
            .map(|&j| j as usize)
            .filter(|&j| self.flags[j] & FLAG_IMMUTABLE != 0 && self.nums[j] != 1 && self.nums[j] != self.n)
            .collect();
        self.take_back(&given, &fewest);
        (!lines.broken.get()).then_some(true)
    }

    /// Takes back each of the numbers at `given` that the solver can do
    /// without, in that order, as if each were tried in its turn with
    /// those before it settled and those after it still given. `without`
    /// is as far as the solver gets with none of them and all the other
    /// numbers given.
    ///
    /// If that is all the way, none of them is needed, whichever of the
    /// others are there. If not, and there is only one, it is needed.
    /// Otherwise the first half are tried with all the second half
    /// given, and then the second half with what is left of the first.
    fn take_back(&mut self, given: &[usize], without: &Links) {
        if without.solved() {
            for &j in given {
                self.flags[j] &= !FLAG_IMMUTABLE;
            }
            return;
        }
        if given.len() <= 1 {
            return;
        }

        let (first, second) = given.split_at(given.len() / 2);
        let mut links = without.clone();
        for &j in second {
            links.give(j, self.nums[j]);
        }
        links.run();
        self.take_back(first, &links);

        let mut links = without.clone();
        for &j in first {
            if self.flags[j] & FLAG_IMMUTABLE != 0 {
                links.give(j, self.nums[j]);
            }
        }
        links.run();
        self.take_back(second, &links);
    }

    /// `new_game_strip` as the C has it, solving from nothing each time.
    fn new_game_strip_plainly(&mut self, rs: &mut RandomState) -> bool {
        let mut copy = self.clone();

        copy.strip_nums();
        if copy.solve_state() > 0 {
            return true;
        }

        let n = self.n as usize;
        let mut scratch: Vec<i32> = (0..self.n).collect();
        rs.shuffle(&mut scratch);

        // Give numbers at random, in squares the solver has not reached,
        // until it can do the whole grid.
        let mut solved = false;
        for &j in &scratch[..n] {
            let j = j as usize;
            if copy.nums[j] > 0 && copy.nums[j] <= self.n {
                continue; // The solver has a real number here already.
            }
            assert!(self.nums[j] <= self.n);
            copy.nums[j] = self.nums[j];
            copy.flags[j] |= FLAG_IMMUTABLE;
            self.flags[j] |= FLAG_IMMUTABLE;
            copy.strip_nums();
            if copy.solve_state() > 0 {
                solved = true;
                break;
            }
        }
        if !solved {
            return false;
        }

        // Those were given more or less at random, so now take away any
        // it can do without. Not the 1 or the last number.
        for &j in &scratch[..n] {
            let j = j as usize;
            if self.flags[j] & FLAG_IMMUTABLE != 0 && self.nums[j] != 1 && self.nums[j] != self.n {
                self.flags[j] &= !FLAG_IMMUTABLE;
                copy.copy_from(self);
                copy.strip_nums();
                if copy.solve_state() <= 0 {
                    assert!(self.nums[j] <= self.n);
                    copy.nums[j] = self.nums[j];
                    self.flags[j] |= FLAG_IMMUTABLE;
                }
            }
        }
        true
    }

    // ---- Chains and their numbers ----

    fn colour(&self, a: i32) -> i32 {
        a / (self.n + 1)
    }

    fn start(&self, c: i32) -> i32 {
        c * (self.n + 1)
    }

    /// Works out where the chain that begins at `i` would like its
    /// numbers to start.
    ///
    /// After one move there are four things that can have happened to
    /// the chains: two of different colours were joined (and the longer
    /// one's colour is kept), a square was added to the start of a chain
    /// (the colour stays and the numbers move up one) or to its end
    /// (nothing changes), or two squares with no number were joined
    /// (and take the lowest colour free). The care here is all so that
    /// two chains do not end up one colour, as when one is split.
    fn head_number(&mut self, i: i32) -> HeadMeta {
        let iu = i as usize;
        // It must be the head of a chain.
        assert!(self.prev[iu] == -1 && self.next[iu] != -1);

        let mut head = HeadMeta { i, sz: self.dsf.borrow_mut().size(iu) as i32, start: 0, preference: 0 };

        // Numbers given anywhere in the chain say where it starts, and
        // must agree if there are several.
        let mut off = 0;
        let mut j = i;
        while j != -1 {
            if self.flags[j as usize] & FLAG_IMMUTABLE != 0 {
                let ss = self.nums[j as usize] - off;
                if head.preference == 0 {
                    head.start = ss;
                    head.preference = 1;
                } else if head.start != ss {
                    self.impossible = true;
                }
            }
            off += 1;
            j = self.next[j as usize];
            assert!(j != i, "a chain in a loop");
        }
        if head.preference != 0 {
            return head;
        }

        let next = self.next[iu] as usize;
        if self.nums[iu] == 0 && self.nums[next] > self.n {
            // (Probably) an empty square put on the head of a coloured
            // chain: keep its colour, starting from nothing.
            head.start = self.start(self.colour(self.nums[next]));
            head.preference = 1;
        } else if self.nums[iu] <= self.n {
            // Empty, or real numbers that no given number backs any
            // more: take the lowest colour free.
            head.start = 0;
            head.preference = 0;
        } else {
            let c = self.colour(self.nums[iu]);
            let mut n = 1;
            let sz = self.dsf.borrow_mut().size(iu) as i32;
            let mut j = iu;
            while self.next[j] != -1 {
                j = self.next[j] as usize;
                if self.nums[j] == 0 && self.next[j] == -1 {
                    // An empty square put on the end of a coloured chain.
                    head.start = self.start(c);
                    head.preference = 1;
                    return head;
                }
                if self.colour(self.nums[j]) == c {
                    n += 1;
                } else {
                    // Two coloured chains joined: the longer part's
                    // colour.
                    let start_alternate = self.start(self.colour(self.nums[j]));
                    head.start = if n < sz - n { start_alternate } else { self.start(c) };
                    head.preference = 1;
                    return head;
                }
            }
            // One colour to the end: a chain may have been split in two,
            // and both parts must not keep the colour.
            if c == 0 {
                head.start = 0;
                head.preference = 0;
            } else {
                head.start = self.start(c);
                head.preference = 1;
            }
        }
        head
    }

    /// Works out afresh which squares are in a chain together.
    fn connect_numbers(&mut self) {
        let mut dsf = self.dsf.borrow_mut();
        dsf.reinit();
        for i in 0..self.n as usize {
            if self.next[i] != -1 {
                let next = self.next[i] as usize;
                assert!(self.prev[next] == i as i32);
                let di = dsf.canonify(i);
                let dni = dsf.canonify(next);
                if di == dni {
                    // The chain is a loop.
                    self.impossible = true;
                }
                dsf.merge(di, dni);
            }
        }
    }

    /// The lowest colour no chain has. Colour 0 is the real numbers.
    #[cfg(test)]
    fn lowest_start(&self, heads: &[HeadMeta]) -> i32 {
        (1..self.n)
            .find(|&c| heads.iter().all(|head| self.colour(head.start) != c))
            .expect("No available colours!")
    }

    /// Numbers every chain from the links as they stand.
    fn update_numbers(&mut self) {
        // (All but the entry for the last number, which the C leaves.)
        for n in 0..self.n as usize {
            self.numsi[n] = -1;
        }

        for i in 0..self.n as usize {
            if self.flags[i] & FLAG_IMMUTABLE != 0 {
                assert!(self.nums[i] > 0);
                assert!(self.nums[i] <= self.n);
                self.numsi[self.nums[i] as usize] = i as i32;
            } else if self.prev[i] == -1 && self.next[i] == -1 {
                self.nums[i] = 0;
            }
        }
        self.connect_numbers();

        // The head of every chain, with the colour it would like.
        let mut heads = Vec::new();
        for i in 0..self.n {
            if self.prev[i as usize] != -1 || self.next[i as usize] == -1 {
                continue;
            }
            let head = self.head_number(i);
            heads.push(head);
        }

        // Those with a preference first, then by colour, then the
        // longest first, then the last on the board first.
        heads.sort_by(|a, b| {
            (b.preference != 0)
                .cmp(&(a.preference != 0))
                .then(a.start.cmp(&b.start))
                .then(b.sz.cmp(&a.sz))
                .then(b.i.cmp(&a.i))
        });

        // A chain that wants the colour of the one before it in that
        // order is not the longest of that colour, and takes another.
        // (From the end backwards: the order matters.)
        //
        // The colour each takes is the lowest that no chain has. (The C
        // looks through every chain for each colour in turn; this keeps
        // count of the chains of each colour.)
        let mut taken = vec![0u32; self.n as usize];
        for head in &heads {
            if let Some(count) = taken.get_mut(self.colour(head.start) as usize) {
                *count += 1;
            }
        }
        let mut lowest = 1;
        for n in (0..heads.len()).rev() {
            let again = n != 0 && heads[n].start == heads[n - 1].start;
            if !again && heads[n].preference != 0 {
                continue;
            }
            if again {
                heads[n].preference = -1;
            } else {
                assert!(heads[n].start == 0);
            }
            while taken.get(lowest).is_some_and(|&count| count != 0) {
                lowest += 1;
            }
            assert!(lowest < self.n as usize, "No available colours!");
            #[cfg(test)]
            assert_eq!(lowest as i32, self.lowest_start(&heads));
            let old = self.colour(heads[n].start) as usize;
            heads[n].start = self.start(lowest as i32);
            taken[lowest] += 1;
            if let Some(count) = taken.get_mut(old) {
                *count -= 1;
                if *count == 0 && old >= 1 {
                    lowest = lowest.min(old);
                }
            }
        }

        for head in &heads {
            let mut nnum = head.start;
            let mut j = head.i;
            while j != -1 {
                let ju = j as usize;
                if self.flags[ju] & FLAG_IMMUTABLE == 0 {
                    if nnum > 0 && nnum <= self.n {
                        self.numsi[nnum as usize] = j;
                    }
                    self.nums[ju] = nnum;
                }
                nnum += 1;
                j = self.next[ju];
                assert!(j != head.i, "a chain in a loop");
            }
        }
    }

    /// Whether the puzzle is solved. With `mark_errors`, marks what is
    /// wrong and links each number to the next where it points at it.
    fn check_completion(&mut self, mark_errors: bool) -> bool {
        let n = self.n as usize;
        let mut error = false;

        // Only the mistakes the moves allow are marked: loops and chains
        // whose numbers do not add up are kept out elsewhere.
        if mark_errors {
            for flags in self.flags.iter_mut() {
                *flags &= !FLAG_ERROR;
            }
        }

        // A number there twice.
        let mut first = vec![usize::MAX; n + 1];
        for j in 0..n {
            if self.nums[j] > 0 && self.nums[j] <= self.n {
                let seen = &mut first[self.nums[j] as usize];
                if *seen == usize::MAX {
                    *seen = j;
                } else {
                    if mark_errors {
                        let k = *seen;
                        self.flags[j] |= FLAG_ERROR;
                        self.flags[k] |= FLAG_ERROR;
                    }
                    error = true;
                }
            }
        }

        // A number that does not point at the next; and if any number
        // is missing, it is not finished.
        let mut complete = true;
        for num in 1..n {
            let (a, b) = (self.numsi[num], self.numsi[num + 1]);
            if a == -1 || b == -1 {
                complete = false;
            } else if !self.ispointingi(a, b) {
                if mark_errors {
                    self.flags[a as usize] |= FLAG_ERROR;
                    self.flags[b as usize] |= FLAG_ERROR;
                }
                error = true;
            } else if mark_errors {
                // Make the link, so that dragging out from 2 to make a
                // 3 beside a 4 already there joins those as well.
                self.makelink(a, b);
            }
        }

        // A number below 0, or a 0 with a link. (The C looks at every
        // square but the first.)
        for i in 1..n {
            if self.nums[i] < 0 || (self.nums[i] == 0 && (self.next[i] != -1 || self.prev[i] != -1)) {
                error = true;
                if mark_errors {
                    self.flags[i] |= FLAG_ERROR;
                }
            }
        }

        !error && complete
    }

    // ---- The solver ----

    /// Links every square that has only one square it can link to, and
    /// every square only one square can link to. The position is read
    /// from this state and the links are made in `copy`. Returns the
    /// number of links made, or -1 if some square has nowhere to go.
    fn solve_single(&self, copy: &mut State, from: &mut [i32]) -> i32 {
        let w = self.w;
        let mut nlinks = 0;

        // For each square, the one square that can link to it, -1 if
        // none has been found and -2 if more than one has.
        from.fill(-1);

        let mut gap_up = vec![-1; self.n as usize + 1];
        let mut gap_down = vec![-1; self.n as usize + 1];

        for i in 0..self.n {
            let iu = i as usize;
            if self.next[iu] != -1 {
                continue;
            }
            if self.nums[iu] == self.n {
                continue; // Nothing follows the last number.
            }

            let d = self.dirs[iu] as usize;
            // The one square this can link to, likewise.
            let mut poss = -1;
            let (sx, sy) = (i % w, i / w);
            let (mut x, mut y) = (sx, sy);
            loop {
                x += DXS[d];
                y += DYS[d];
                if !self.ingrid(x, y) {
                    break;
                }
                // Not to a square that is linked to already: the solver
                // does not break links.
                let j = y * w + x;
                let ju = j as usize;
                if self.prev[ju] != -1 {
                    continue;
                }

                // `isvalidmove`, for a square the arrow is known to
                // point at, and with each gap between numbers counted
                // once and not for every square that asks.
                let (nfrom, nto) = (self.nums[iu], self.nums[ju]);
                let ok = 'ok: {
                    if nto == 1 && self.flags[ju] & FLAG_IMMUTABLE != 0 {
                        break 'ok false;
                    }
                    if self.dsf.borrow_mut().equivalent(iu, ju) {
                        break 'ok false;
                    }
                    if self.is_real_num(nfrom) && self.is_real_num(nto) {
                        if nfrom != nto - 1 {
                            break 'ok false;
                        }
                    } else if self.is_real_num(nfrom) {
                        if gap_up[nfrom as usize] < 0 {
                            gap_up[nfrom as usize] = self.gap(nfrom, 1);
                        }
                        let gap = gap_up[nfrom as usize];
                        if !(gap != 0 && self.prev[ju] == -1 && self.next[ju] == -1
                            || if gap == 0 {
                                nto != nfrom + 1
                            } else {
                                self.dsf.borrow_mut().size(ju) as i32 <= gap
                            })
                        {
                            break 'ok false;
                        }
                    } else if self.is_real_num(nto) {
                        if gap_down[nto as usize] < 0 {
                            gap_down[nto as usize] = self.gap(nto, -1);
                        }
                        let gap = gap_down[nto as usize];
                        if !(gap != 0 && self.prev[iu] == -1 && self.next[iu] == -1
                            || if gap == 0 {
                                nfrom != nto - 1
                            } else {
                                self.dsf.borrow_mut().size(iu) as i32 <= gap
                            })
                        {
                            break 'ok false;
                        }
                    }
                    true
                };
                debug_assert_eq!(ok, self.isvalidmove(true, sx, sy, x, y));
                if !ok {
                    continue;
                }

                if self.nums[iu] > 0
                    && self.nums[ju] > 0
                    && self.nums[iu] <= self.n
                    && self.nums[ju] <= self.n
                    && self.nums[ju] == self.nums[iu] + 1
                {
                    // The next number itself: it must be this.
                    poss = j;
                    from[ju] = i;
                    break;
                }

                poss = if poss == -1 { j } else { -2 };
                from[ju] = if from[ju] == -1 { i } else { -2 };
            }
            if poss == -2 {
                // More than one way to go.
            } else if poss == -1 {
                copy.impossible = true;
                return -1;
            } else {
                copy.makelink(i, poss);
                nlinks += 1;
            }
        }

        for i in 0..self.n {
            let iu = i as usize;
            if self.prev[iu] != -1 {
                continue;
            }
            if self.nums[iu] == 1 {
                continue; // Nothing comes before 1.
            }

            if from[iu] == -1 {
                copy.impossible = true;
                return -1;
            } else if from[iu] != -2 {
                copy.makelink(from[iu], i);
                nlinks += 1;
            }
        }

        nlinks
    }

    /// Solves as far as can be: 1 if that is all the way, 0 if not, and
    /// -1 if the puzzle cannot be solved.
    fn solve_state(&mut self) -> i32 {
        let mut copy = self.clone();
        let mut scratch = vec![0; self.n as usize];

        loop {
            self.update_numbers();

            if self.solve_single(&mut copy, &mut scratch) != 0 {
                self.copy_from(&copy);
                if self.impossible {
                    break;
                }
                continue;
            }
            break;
        }

        self.update_numbers();
        if self.impossible {
            -1
        } else {
            self.check_completion(false) as i32
        }
    }

    fn unlink_cell(&mut self, si: usize) {
        if self.prev[si] != -1 {
            let p = self.prev[si] as usize;
            self.next[p] = -1;
            self.prev[si] = -1;
        }
        if self.next[si] != -1 {
            let nx = self.next[si] as usize;
            self.prev[nx] = -1;
            self.next[si] = -1;
        }
    }
}

const PRESETS: [Params; 6] = [
    Params { w: 4, h: 4, force_corner_start: true },
    Params { w: 4, h: 4, force_corner_start: false },
    Params { w: 5, h: 5, force_corner_start: true },
    Params { w: 5, h: 5, force_corner_start: false },
    Params { w: 6, h: 6, force_corner_start: true },
    Params { w: 7, h: 7, force_corner_start: true },
];

#[derive(Clone)]
pub struct Ui {
    cx: i32,
    cy: i32,
    cshow: bool,

    dragging: bool,
    /// Whether the drag is from the square it began in or to it.
    drag_is_from: bool,
    /// The square the drag began in.
    sx: i32,
    sy: i32,
    /// Where the drag has got to, in pixels.
    dx: i32,
    dy: i32,

    /// Whether the squares spin opposite ways like meshing gears when
    /// the puzzle is solved, or all the same way.
    gear_mode: bool,
}

pub struct DrawState {
    tilesize: i32,
    started: bool,
    w: i32,
    n: i32,
    nums: Vec<i32>,
    dirp: Vec<i32>,
    f: Vec<u32>,
    angle_offset: f64,

    dragging: bool,
    dx: i32,
    dy: i32,
    dragb: Option<Blitter>,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }

    fn fromcoord(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }

    fn arrow_halfsz(&self) -> i32 {
        7 * self.tilesize / 32
    }

    fn num2col(&self, num: i32) -> i32 {
        let set = num / (self.n + 1);

        if num <= 0 || set == 0 {
            COL_B0
        } else {
            COL_B0 + 1 + ((set - 1) % 15)
        }
    }
}

/// An arrow about (cx, cy) of "radius" `sz`, at angle `ang` in radians
/// clockwise from straight up.
fn draw_arrow(dr: &mut Drawing, cx: i32, cy: i32, sz: i32, ang: f64, cfill: i32, cout: i32) {
    let (s, c) = unsafe { (sys::sin(ang), sys::cos(ang)) };
    let szf = sz as f64;

    let xdx3 = (szf * (c / 3.0 + 1.0) + 0.5) as i32 - sz;
    let xdy3 = (szf * (s / 3.0 + 1.0) + 0.5) as i32 - sz;
    let xdx = (szf * (c + 1.0) + 0.5) as i32 - sz;
    let xdy = (szf * (s + 1.0) + 0.5) as i32 - sz;
    let ydx = -xdy;
    let ydy = xdx;

    let coords = [
        cx - ydx,
        cy - ydy,
        cx + xdx,
        cy + xdy,
        cx + xdx3,
        cy + xdy3,
        cx + xdx3 + ydx,
        cy + xdy3 + ydy,
        cx - xdx3 + ydx,
        cy - xdy3 + ydy,
        cx - xdx3,
        cy - xdy3,
        cx - xdx,
        cy - xdy,
    ];
    dr.polygon(&coords, cfill, cout);
}

#[allow(clippy::too_many_arguments)]
fn draw_arrow_dir(
    dr: &mut Drawing,
    cx: i32,
    cy: i32,
    sz: i32,
    dir: i32,
    cfill: i32,
    cout: i32,
    angle_offset: f64,
) {
    let ang = 2.0 * PI * dir as f64 / 8.0 + angle_offset;
    draw_arrow(dr, cx, cy, sz, ang, cfill, cout);
}

/// A star about (cx, cy).
#[allow(clippy::too_many_arguments)]
fn draw_star(
    dr: &mut Drawing,
    cx: i32,
    cy: i32,
    rad: i32,
    npoints: i32,
    cfill: i32,
    cout: i32,
    angle_offset: f64,
) {
    assert!(npoints > 0);
    let mut coords = Vec::with_capacity(npoints as usize * 4);

    for n in 0..npoints * 2 {
        let a = 2.0 * PI * (n as f64 / (npoints as f64 * 2.0)) + angle_offset;
        let r = if n % 2 != 0 { rad as f64 / 2.0 } else { rad as f64 };

        // The point at (0, -r), turned through a.
        coords.push(cx + unsafe { r * sys::sin(a) } as i32);
        coords.push(cy + unsafe { -r * sys::cos(a) } as i32);
    }
    dr.polygon(&coords, cfill, cout);
}

/// The cursor is on this tile.
const F_CUR: u32 = 0x001;
/// A drag began at this tile.
const F_DRAG_SRC: u32 = 0x002;
const F_ERROR: u32 = 0x004;
/// Its number was given.
const F_IMMUTABLE: u32 = 0x008;
/// It is linked to another tile.
const F_ARROW_POINT: u32 = 0x010;
/// Another tile is linked to it.
const F_ARROW_INPOINT: u32 = 0x020;
/// Dimmed, as a tile the drag could not go to.
const F_DIM: u32 = 0x040;

/// What a tile says: its number, or the letters of its chain and how
/// far along the chain it is.
fn tile_text(n: i32, num: i32) -> String {
    let set = if num <= 0 { 0 } else { num / (n + 1) };
    if set == 0 || num <= 0 {
        return format!("{num}");
    }
    let place = num % (n + 1);
    let mut letters = Vec::new();
    let mut set = set;
    loop {
        set -= 1;
        letters.push(b'a' + (set % 26) as u8);
        set /= 26;
        if set == 0 {
            break;
        }
    }
    letters.reverse();
    let mut text = String::from_utf8(letters).unwrap();
    if place != 0 {
        text.push_str(&format!("+{place}"));
    }
    text
}

#[allow(clippy::too_many_arguments)]
fn tile_redraw(
    dr: &mut Drawing,
    ds: &DrawState,
    tx: i32,
    ty: i32,
    dir: i32,
    num: i32,
    f: u32,
    angle_offset: f64,
    ground: Option<i32>,
) {
    let ts = ds.tilesize;
    let cb = ts / 16;

    // An empty square shows no text. But a square can come to hold the
    // number 0 by a mistake (a chain of five joined to a given 4), so a
    // 0 is shown if the square has a link in or out.
    let empty = num == 0 && f & F_ARROW_POINT == 0 && f & F_ARROW_INPOINT == 0;

    let setcol = if empty { COL_EMPTY } else { ds.num2col(num) };

    let dim = |bg: i32| if bg == COL_EMPTY { COL_ARROW_BG_DIM } else { bg + COL_D0 - COL_B0 };
    let mid = |fg: i32, bg: i32| if fg == COL_NUMBER_SET { COL_NUMBER_SET_MID } else { bg + COL_M0 - COL_B0 };
    let dimbg = |bg: i32| if bg == COL_EMPTY { COL_EMPTY } else { bg + COL_X0 - COL_B0 };

    let arrowcol = if f & F_DRAG_SRC != 0 {
        COL_DRAG_ORIGIN
    } else if f & F_DIM != 0 {
        dim(setcol)
    } else if f & F_ARROW_POINT != 0 {
        mid(COL_ARROW, setcol)
    } else {
        COL_ARROW
    };

    let textcol = if f & F_ERROR != 0 && f & F_IMMUTABLE == 0 {
        COL_ERROR
    } else {
        let mut textcol = if f & F_IMMUTABLE != 0 { COL_NUMBER_SET } else { COL_NUMBER };

        if f & F_DIM != 0 {
            textcol = dim(setcol);
        } else if (f & F_ARROW_POINT != 0 || num == ds.n) && (f & F_ARROW_INPOINT != 0 || num == 1) {
            textcol = mid(textcol, setcol);
        }
        if setcol == COL_B0 && textcol == COL_NUMBER {
            textcol = COL_NUMBER0;
        }
        textcol
    };

    let sarrowcol = if f & F_DIM != 0 { dim(setcol) } else { COL_ARROW };

    // The background.
    // (A celebration has its own colour for it.)
    dr.rect(tx, ty, ts, ts, ground.unwrap_or(if f & F_DIM != 0 { dimbg(setcol) } else { setcol }));

    // The large arrow, pointing out; or a star in the last square.
    let asz = ds.arrow_halfsz();
    let acx = tx + ts / 2 + asz;
    let acy = ty + ts / 2 + asz;

    if num == ds.n && f & F_IMMUTABLE != 0 {
        draw_star(dr, acx, acy, asz, 5, arrowcol, arrowcol, angle_offset);
    } else {
        draw_arrow_dir(dr, acx, acy, asz, dir, arrowcol, arrowcol, angle_offset);
    }
    if f & F_CUR != 0 {
        dr.rect_corners(acx, acy, asz + 1, COL_CURSOR);
    }

    // A dot if the tile wants a link to it and has none.
    let acx = tx + ts / 2 - asz;
    let acy = ty + ts / 2 + asz;
    if f & F_ARROW_INPOINT == 0 && num != 1 {
        dr.circle(acx, acy, asz / 4, sarrowcol, sarrowcol);
    }

    // The number, or the chain.
    if !empty {
        let text = tile_text(ds.n, num);
        let textsz = (2 * asz).min((ts - 2 * cb) / text.len() as i32);
        dr.text(
            tx + cb,
            ty + ts / 4,
            ffi::FONT_VARIABLE,
            textsz,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HLEFT,
            textcol,
            &text,
        );
    }

    dr.rect_outline(tx, ty, ts, ts, COL_GRID);
    dr.update(tx, ty, ts, ts);
}

/// The arrow that follows the pointer during a drag.
fn draw_drag_indicator(dr: &mut Drawing, ds: &DrawState, state: &State, ui: &Ui, validdrag: bool) {
    let w = ds.w;
    let (fx, fy) = (ds.fromcoord(ui.dx), ds.fromcoord(ui.dy));

    let ang = if validdrag && state.ingrid(fx, fy) {
        // Over a square the drag could end at, it takes the direction of
        // the arrow that would be followed.
        let dir = if ui.drag_is_from {
            state.dirs[(ui.sy * w + ui.sx) as usize]
        } else {
            state.dirs[(fy * w + fx) as usize]
        };
        (2.0 * PI * dir as f64) / 8.0
    } else {
        // Otherwise it points away from the square the drag began in, or
        // towards it.
        let ts = ds.tilesize;
        let (ox, oy) = (ds.coord(ui.sx) + ts / 2, ds.coord(ui.sy) + ts / 2);
        let xdiff = (ox - ui.dx).abs() as f64;
        let ydiff = (oy - ui.dy).abs() as f64;

        let mut ang = if xdiff == 0.0 {
            if oy > ui.dy {
                0.0
            } else {
                PI
            }
        } else if ydiff == 0.0 {
            if ox > ui.dx {
                3.0 * PI / 2.0
            } else {
                PI / 2.0
            }
        } else {
            let (tana, offset) = if ui.dx > ox && ui.dy < oy {
                (xdiff / ydiff, 0.0)
            } else if ui.dx > ox && ui.dy > oy {
                (ydiff / xdiff, PI / 2.0)
            } else if ui.dx < ox && ui.dy > oy {
                (xdiff / ydiff, PI)
            } else {
                (ydiff / xdiff, 3.0 * PI / 2.0)
            };
            offset + unsafe { sys::atan(tana) }
        };

        if !ui.drag_is_from {
            ang += PI;
        }
        ang
    };
    draw_arrow(dr, ui.dx, ui.dy, ds.arrow_halfsz(), ang, COL_ARROW, COL_ARROW);
}

fn is_cursor_select(button: i32) -> bool {
    button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2
}

pub struct Signpost;

impl Game for Signpost {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Signpost";
    const WINHELP_TOPIC: &'static CStr = c"games.signpost";
    const HTMLHELP_TOPIC: &'static CStr = c"signpost";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 48;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_PREFS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 4, h: 4, force_corner_start: true }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?.clone();
        let name = if p.force_corner_start {
            format!("{}x{}", p.w, p.h)
        } else {
            format!("{}x{}, free ends", p.w, p.h)
        };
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
        ret.force_corner_start = s.first() == Some(&b'c');
    }

    fn encode_params(params: &Params, full: bool) -> String {
        if full {
            format!("{}x{}{}", params.w, params.h, if params.force_corner_start { "c" } else { "" })
        } else {
            format!("{}x{}", params.w, params.h)
        }
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Boolean {
                name: c"Start and end in corners",
                kw: None,
                value: params.force_corner_start,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), force_corner_start: cfg.boolean(2) }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        if params.w < 1 {
            return Some(c"Width must be at least one");
        }
        if params.h < 1 {
            return Some(c"Height must be at least one");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if full && params.w == 1 && params.h == 1 {
            // There is no move to take it from unsolved to solved, so it
            // can be played but not asked for.
            return Some(c"Width and height cannot both be one");
        }
        None
    }

    /// Fills the grid with a chain at random, then gives numbers until
    /// the solver can do it and takes back those it can do without. If
    /// no set of numbers will do, it starts again with another chain.
    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        // (`validate_params` keeps this from being asked for.)
        if params.w == 1 && params.h == 1 {
            return NewDesc { desc: String::from("1a"), aux: None };
        }

        // The C fills the grid with a chain grown from both ends, a square
        // at a time picked at random, and starts again when an end has
        // nowhere to go, which is nearly always: about 15 tries in 16 at
        // 10x10, 1,600 at 20x20 and 15,000 at 25x25, ten times as many
        // for each five squares on the side. So here, unless the original
        // way is asked for, it is tried only so many times (5,000 at
        // 20x20, and fewer on larger grids, where they are wasted).
        let tries = (!original_generators()).then(|| {
            let work = (params.w * params.h) as u64 * params.w.max(params.h) as u64;
            (FILL_WORK / (work * work)).max(1)
        });
        NewDesc { desc: generate(params, rs, tries), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        State::unpick_desc(params, desc).err()
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let mut state = State::unpick_desc(params, desc).expect("new_game failed to unpick");

        state.update_numbers();
        state.check_completion(true); // For the links it makes.
        state
    }

    fn solve(orig: &State, curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let mut tosolve = curr.clone();
        if tosolve.solve_state() > 0 {
            return Ok(tosolve.generate_desc(true));
        }

        let mut tosolve = orig.clone();
        match tosolve.solve_state() {
            r if r < 0 => Err(c"Puzzle is impossible."),
            0 => Err(c"Unable to solve puzzle."),
            _ => Ok(tosolve.generate_desc(true)),
        }
    }

    fn can_format_as_text_now(params: &Params) -> bool {
        params.w * params.h < 100
    }

    /// Two lines to a row of squares: the arrows, with an `I` after one
    /// whose number was given, and the numbers.
    fn text_format(state: &State) -> String {
        let mut ret = Vec::new();

        for y in 0..state.h {
            for x in 0..state.w {
                let i = (y * state.w + x) as usize;
                ret.extend_from_slice(DIRSTRINGS[state.dirs[i] as usize]);
                ret.push(if state.flags[i] & FLAG_IMMUTABLE != 0 { b'I' } else { b' ' });
                ret.push(b' ');
            }
            ret.push(b'\n');
            for x in 0..state.w {
                let i = (y * state.w + x) as usize;
                let num = state.nums[i];
                if num == 0 {
                    ret.extend_from_slice(b"   ");
                } else {
                    let n = num % (state.n + 1);
                    let set = num / (state.n + 1);

                    assert!(n <= 99); // Two digits only.

                    if set != 0 {
                        ret.push((set + 'a' as i32 - 1) as u8);
                    }

                    ret.push(if n >= 10 { (b'0' as i32 + n / 10) as u8 } else { b' ' });
                    ret.push((b'0' as i32 + n % 10) as u8);

                    if set == 0 {
                        ret.push(b' ');
                    }
                }
                ret.push(b' ');
            }
            ret.push(b'\n');
            ret.push(b'\n');
        }
        // (A board with more than 26 chains runs past `z`.)
        ret.into_iter().map(char::from).collect()
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Choices {
            name: c"Victory rotation effect",
            kw: Some(c"flash-type"),
            names: c":Unidirectional:Meshing gears",
            kws: Some(c":unidirectional:gears"),
            selected: ui.gear_mode as i32,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.gear_mode = cfg.choice(0) != 0;
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let mut ui = Ui {
            cx: 0,
            cy: 0,
            cshow: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
            dragging: false,
            drag_is_from: false,
            sx: 0,
            sy: 0,
            dx: 0,
            dy: 0,
            gear_mode: false,
        };
        // The setting this had before there were preferences.
        let gear_mode = unsafe { ffi::getenv_bool(c"SIGNPOST_GEARS".as_ptr(), -1) };
        if gear_mode != -1 {
            ui.gear_mode = gear_mode != 0;
        }
        ui
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        (vec![KeyLabel { label: None, button: 8, needs_arrows: false }], ffi::ANDROID_ARROWS_LEFT_RIGHT)
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        // A drag begun with the keyboard ends when the cursor is hidden,
        // as it does when the mouse is pressed. (In the C as it came it
        // did not, and the next press of the mouse failed an assertion
        // that no drag is under way.)
        if ui.cshow && !visible {
            ui.dragging = false;
        }
        ui.cshow = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        let was_completed = old.is_some_and(|old| old.completed);
        if !was_completed && new.completed {
            ui.cshow = false;
            ui.dragging = false;
        }

        new.completed && !new.used_solve && old.is_some() && !was_completed
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if is_cursor_select(button) && ui.cshow {
            if ui.dragging {
                if ui.drag_is_from {
                    if state.isvalidmove(false, ui.sx, ui.sy, ui.cx, ui.cy) {
                        return c"To here";
                    }
                } else if state.isvalidmove(false, ui.cx, ui.cy, ui.sx, ui.sy) {
                    return c"From here";
                }
                return c"Cancel";
            } else if button == ffi::CURSOR_SELECT {
                return c"From here";
            } else {
                return c"To here";
            }
        }
        c""
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        mx: i32,
        my: i32,
        button: i32,
    ) -> Move {
        let ds = ds.expect("a drawstate");
        let (x, y) = (ds.fromcoord(mx), ds.fromcoord(my));
        let w = state.w;
        let ts = ds.tilesize;

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let ret =
                move_cursor(button, &mut ui.cx, &mut ui.cy, state.w, state.h, false, Some(&mut ui.cshow));
            if ui.dragging {
                ui.dx = ds.coord(ui.cx) + ts / 2;
                ui.dy = ds.coord(ui.cy) + ts / 2;
            }
            return ret;
        } else if is_cursor_select(button) {
            if !ui.cshow {
                ui.cshow = true;
            } else if ui.dragging {
                ui.dragging = false;
                if ui.sx == ui.cx && ui.sy == ui.cy {
                    return Move::UiUpdate;
                }
                return if ui.drag_is_from {
                    if !state.isvalidmove(false, ui.sx, ui.sy, ui.cx, ui.cy) {
                        return Move::UiUpdate;
                    }
                    Move::Make(format!("L{},{}-{},{}", ui.sx, ui.sy, ui.cx, ui.cy))
                } else {
                    if !state.isvalidmove(false, ui.cx, ui.cy, ui.sx, ui.sy) {
                        return Move::UiUpdate;
                    }
                    Move::Make(format!("L{},{}-{},{}", ui.cx, ui.cy, ui.sx, ui.sy))
                };
            } else {
                ui.dragging = true;
                ui.sx = ui.cx;
                ui.sy = ui.cy;
                ui.dx = ds.coord(ui.cx) + ts / 2;
                ui.dy = ds.coord(ui.cy) + ts / 2;
                ui.drag_is_from = button == ffi::CURSOR_SELECT;
            }
            return Move::UiUpdate;
        }
        if matches!(button, ffi::LEFT_BUTTON | ffi::MIDDLE_BUTTON | ffi::RIGHT_BUTTON) {
            if ui.cshow {
                ui.cshow = false;
                ui.dragging = false;
            }
            assert!(!ui.dragging);
            if !state.ingrid(x, y) {
                return Move::Unused;
            }
            let i = (y * w + x) as usize;

            if button == ffi::LEFT_BUTTON {
                // No dragging from the last number.
                if state.nums[i] == state.n && state.flags[i] & FLAG_IMMUTABLE != 0 {
                    return Move::Unused;
                }
            } else if button == ffi::RIGHT_BUTTON {
                // Nor to the first.
                if state.nums[i] == 1 && state.flags[i] & FLAG_IMMUTABLE != 0 {
                    return Move::Unused;
                }
            }

            ui.dragging = true;
            ui.drag_is_from = button == ffi::LEFT_BUTTON;
            ui.sx = x;
            ui.sy = y;
            ui.dx = mx;
            ui.dy = my;
            ui.cshow = false;
            return Move::UiUpdate;
        } else if matches!(button, ffi::LEFT_DRAG | ffi::MIDDLE_DRAG | ffi::RIGHT_DRAG) && ui.dragging {
            ui.dx = mx;
            ui.dy = my;
            return Move::UiUpdate;
        } else if matches!(button, ffi::LEFT_RELEASE | ffi::MIDDLE_RELEASE | ffi::RIGHT_RELEASE)
            && ui.dragging
        {
            ui.dragging = false;
            if ui.sx == x && ui.sy == y {
                return Move::UiUpdate; // A click with no drag.
            }

            if !state.ingrid(x, y) {
                // Dragged off the board: the square's links are cut.
                let si = (ui.sy * w + ui.sx) as usize;
                if state.prev[si] == -1 && state.next[si] == -1 {
                    return Move::UiUpdate;
                }
                return Move::Make(format!("{}{},{}", if ui.drag_is_from { 'C' } else { 'X' }, ui.sx, ui.sy));
            }

            return if ui.drag_is_from {
                if !state.isvalidmove(false, ui.sx, ui.sy, x, y) {
                    return Move::UiUpdate;
                }
                Move::Make(format!("L{},{}-{},{}", ui.sx, ui.sy, x, y))
            } else {
                if !state.isvalidmove(false, x, y, ui.sx, ui.sy) {
                    return Move::UiUpdate;
                }
                Move::Make(format!("L{},{}-{},{}", x, y, ui.sx, ui.sy))
            };
        } else if (button == 'x' as i32 || button == 'X' as i32 || button == 8) && ui.cshow {
            let si = (ui.cy * w + ui.cx) as usize;
            if state.prev[si] == -1 && state.next[si] == -1 {
                return Move::UiUpdate;
            }
            let c = if button == 'x' as i32 || button == 8 { 'C' } else { 'X' };
            return Move::Make(format!("{}{},{}", c, ui.cx, ui.cy));
        }

        Move::Unused
    }

    /// `S` and a description for the solved board; `L` and two squares
    /// to link one to the other; `C` and a square to cut its links, or
    /// `X` to cut every link of its chain; `H` to solve as far as can
    /// be.
    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let w = state.w;
        let mut ret;

        if mv.first() == Some(&b'S') {
            let p = Params { w: state.w, h: state.h, force_corner_start: false };
            Self::validate_desc(&p, &mv[1..]).is_none().then_some(())?;
            ret = state.clone();
            let tmp = Self::new_game(&p, &mv[1..]);
            ret.prev.copy_from_slice(&tmp.prev);
            ret.next.copy_from_slice(&tmp.next);
            ret.used_solve = true;
        } else if let Some((sx, sy, ex, ey)) = scan_link(mv) {
            if !state.isvalidmove(false, sx, sy, ex, ey) {
                return None;
            }

            ret = state.clone();
            ret.makelink(sy * w + sx, ey * w + ex);
        } else if let Some((c, sx, sy)) = scan_cut(mv) {
            if c != b'C' && c != b'X' {
                return None;
            }
            if !state.ingrid(sx, sy) {
                return None;
            }
            let si = (sy * w + sx) as usize;
            if state.prev[si] == -1 && state.next[si] == -1 {
                return None;
            }

            ret = state.clone();

            let sset = state.nums[si] / (state.n + 1);
            if c == b'C' || sset == 0 {
                // The one square.
                ret.unlink_cell(si);
            } else {
                // Every square of the same chain.
                for i in 0..state.n as usize {
                    if state.nums[i] == 0 {
                        continue;
                    }
                    if state.nums[i] / (state.n + 1) != sset {
                        continue;
                    }
                    ret.unlink_cell(i);
                }
            }
        } else if mv == b"H" {
            ret = state.clone();
            ret.solve_state();
        } else {
            return None;
        }

        ret.update_numbers();
        if ret.check_completion(true) {
            ret.completed = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 2;
        (tilesize * params.w + 2 * border, tilesize * params.h + 2 * border)
    }

    fn set_size(dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
        assert!(tilesize > 0);

        assert!(ds.dragb.is_none());
        ds.dragb = Some(dr.blitter_new(tilesize, tilesize));
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let at = |c: i32, i: usize| c as usize * 3 + i;

        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);
        for i in 0..3 {
            ret[at(COL_EMPTY, i)] = ret[at(COL_BACKGROUND, i)];
            ret[at(COL_NUMBER, i)] = 0.0;
            ret[at(COL_NUMBER0, i)] = 0.0;
            ret[at(COL_ARROW, i)] = 0.0;
            ret[at(COL_CURSOR, i)] = ret[at(COL_BACKGROUND, i)] / 2.0;
            ret[at(COL_GRID, i)] = ret[at(COL_BACKGROUND, i)] / 1.3;
        }
        ret[at(COL_NUMBER_SET, 0)..][..3].copy_from_slice(&[0.0, 0.0, 0.9]);
        ret[at(COL_ERROR, 0)..][..3].copy_from_slice(&[1.0, 0.0, 0.0]);
        ret[at(COL_DRAG_ORIGIN, 0)..][..3].copy_from_slice(&[0.2, 1.0, 0.2]);

        // Backgrounds for black text: white, then something like the
        // rainbow in pastel. Eight more come from each pair in turn, and
        // past sixteen the colours come round again.
        const BGCOLS: [u32; 8] = [
            0xffffff, // white
            0xffa07a, // lightsalmon
            0x98fb98, // green
            0x7fffd4, // aquamarine
            0x9370db, // medium purple
            0xffa500, // orange
            0x87cefa, // lightskyblue
            0xffff00, // yellow
        ];
        for (c, &bg) in BGCOLS.iter().enumerate() {
            let c = COL_B0 + c as i32;
            ret[at(c, 0)] = ((bg & 0xff0000) >> 16) as f32 / 256.0;
            ret[at(c, 1)] = ((bg & 0xff00) >> 8) as f32 / 256.0;
            ret[at(c, 2)] = (bg & 0xff) as f32 / 256.0;
        }
        for c in 0..8 {
            for i in 0..3 {
                ret[at(COL_B0 + 8 + c, i)] = (ret[at(COL_B0 + c, i)] + ret[at(COL_B0 + c + 1, i)]) / 2.0;
            }
        }

        let mut average = |r: i32, a: i32, b: i32, w: f32| {
            for i in 0..3 {
                ret[at(r, i)] = ret[at(a, i)] + w * (ret[at(b, i)] - ret[at(a, i)]);
            }
        };
        average(COL_ARROW_BG_DIM, COL_BACKGROUND, COL_ARROW, 0.1);
        average(COL_NUMBER_SET_MID, COL_B0, COL_NUMBER_SET, 0.3);
        for c in 0..NBACKGROUNDS {
            // (The arrows and the numbers are taken to be one colour.)
            average(COL_M0 + c, COL_B0 + c, COL_NUMBER, 0.3);
            average(COL_D0 + c, COL_B0 + c, COL_NUMBER, 0.1);
            average(COL_X0 + c, COL_BACKGROUND, COL_B0 + c, 0.5);
        }

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let n = state.n as usize;
        DrawState {
            tilesize: 0,
            started: false,
            w: state.w,
            n: state.n,
            nums: vec![0; n],
            dirp: vec![-1; n],
            f: vec![0; n],
            angle_offset: 0.0,
            dragging: false,
            dx: 0,
            dy: 0,
            dragb: None,
        }
    }

    fn free_drawstate(dr: &mut Drawing, ds: DrawState) {
        if let Some(bl) = ds.dragb {
            dr.blitter_free(bl);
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
        let w = ds.w;
        let ts = ds.tilesize;
        let mut force = false;
        let mut angle_offset = 0.0;

        if flash_time > 0.0 {
            angle_offset = 2.0 * PI * (flash_time / FLASH_SPIN) as f64;
        }
        if angle_offset != ds.angle_offset {
            ds.angle_offset = angle_offset;
            force = true;
        }

        if ds.dragging {
            let bl = ds.dragb.as_ref().expect("the drag blitter");
            dr.blitter_load(bl, ds.dx, ds.dy);
            dr.update(ds.dx, ds.dy, ts, ts);
            ds.dragging = false;
        }

        // If letting go of a drag here would make a move, the board is
        // shown as it would be after it. `interpret_move` says what the
        // move would be, from a copy of the UI so as to leave the drag
        // as it is.
        let mut postdrop = None;
        if ui.dragging {
            let mut uicopy = ui.clone();
            if let Move::Make(mv) =
                Self::interpret_move(state, &mut uicopy, Some(ds), ui.dx, ui.dy, ffi::LEFT_RELEASE)
            {
                if !mv.is_empty() {
                    postdrop = Self::execute_move(state, mv.as_bytes());
                }
            }
        }
        let validdrag = postdrop.is_some();
        let state = postdrop.as_ref().unwrap_or(state);

        if !ds.started {
            let aw = ts * state.w;
            let ah = ts * state.h;
            dr.rect_outline(ds.border() - 1, ds.border() - 1, aw + 2, ah + 2, COL_GRID);
            dr.update(0, 0, aw + 2 * ds.border(), ah + 2 * ds.border());
        }
        for x in 0..state.w {
            for y in 0..state.h {
                let i = (y * w + x) as usize;
                let mut f = 0;
                let mut dirp = -1;

                if ui.cshow && x == ui.cx && y == ui.cy {
                    f |= F_CUR;
                }

                if ui.dragging {
                    if x == ui.sx && y == ui.sy {
                        f |= F_DRAG_SRC;
                    } else if ui.drag_is_from {
                        if !state.ispointing(ui.sx, ui.sy, x, y) {
                            f |= F_DIM;
                        }
                    } else if !state.ispointing(x, y, ui.sx, ui.sy) {
                        f |= F_DIM;
                    }
                }

                if state.impossible || state.nums[i] < 0 || state.flags[i] & FLAG_ERROR != 0 {
                    f |= F_ERROR;
                }
                if state.flags[i] & FLAG_IMMUTABLE != 0 {
                    f |= F_IMMUTABLE;
                }

                if state.next[i] != -1 {
                    f |= F_ARROW_POINT;
                }

                if state.prev[i] != -1 {
                    // The direction back to the square before it.
                    f |= F_ARROW_INPOINT;
                    dirp = whichdir(x, y, state.prev[i] % w, state.prev[i] / w);
                }

                if state.nums[i] != ds.nums[i] || f != ds.f[i] || dirp != ds.dirp[i] || force || !ds.started {
                    let sign = if ui.gear_mode { 1 - 2 * ((x ^ y) & 1) } else { 1 };
                    tile_redraw(
                        dr,
                        ds,
                        ds.border() + x * ts,
                        ds.border() + y * ts,
                        state.dirs[i],
                        state.nums[i],
                        f,
                        sign as f64 * angle_offset,
                        None,
                    );
                    ds.nums[i] = state.nums[i];
                    ds.f[i] = f;
                    ds.dirp[i] = dirp;
                }
            }
        }
        if ui.dragging {
            ds.dragging = true;
            ds.dx = ui.dx - ts / 2;
            ds.dy = ui.dy - ts / 2;
            let bl = ds.dragb.as_ref().expect("the drag blitter");
            dr.blitter_save(bl, ds.dx, ds.dy);

            draw_drag_indicator(dr, ds, state, ui, validdrag);
        }
        ds.started = true;
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !new.used_solve {
            FLASH_SPIN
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
        ui.cshow.then(|| (ds.coord(ui.cx), ds.coord(ui.cy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

/// `sscanf(mv, "L%d,%d-%d,%d")`, if all four numbers are there.
fn scan_link(mv: &[u8]) -> Option<(i32, i32, i32, i32)> {
    let s = mv.strip_prefix(b"L")?;
    let (sx, s) = scan_int(s)?;
    let (sy, s) = scan_int(s.strip_prefix(b",")?)?;
    let (ex, s) = scan_int(s.strip_prefix(b"-")?)?;
    let (ey, _) = scan_int(s.strip_prefix(b",")?)?;
    Some((sx, sy, ex, ey))
}

/// `sscanf(mv, "%c%d,%d")`, if all three are there.
fn scan_cut(mv: &[u8]) -> Option<(u8, i32, i32)> {
    let (&c, s) = mv.split_first()?;
    let (sx, s) = scan_int(s)?;
    let (sy, _) = scan_int(s.strip_prefix(b",")?)?;
    Some((c, sx, sy))
}

crate::export_game!(signpost, Signpost);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): a traveller follows
// the signposts, hopping from 1 all the way to the last square, each
// square turning the victory colour as it is left, and plants a flag at
// the end.

use crate::celebrate as party;

fn scene_hops(state: &State) -> f32 {
    (1.2 + 0.24 * state.n as f32).clamp(4.0, 9.0)
}

fn scene_length(state: &State) -> f32 {
    scene_hops(state) + 0.9
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    let n = state.n;
    if ts < 6.0 || n < 2 {
        return;
    }
    // The squares in the order of their numbers.
    let mut order = vec![-1i32; n as usize];
    for (i, &num) in state.nums.iter().enumerate() {
        if num >= 1 && num <= n {
            order[num as usize - 1] = i as i32;
        }
    }
    if order.contains(&-1) {
        return;
    }
    let centre = |i: i32| (ds.coord(i % state.w) as f32 + ts / 2.0, ds.coord(i / state.w) as f32 + ts / 2.0);
    let hops = scene_hops(state);
    let done = party::phase(t, 0.0, hops) * (n - 1) as f32;
    let k = (done as i32).min(n - 2);
    let f = (done - k as f32).min(1.0);

    // The squares the traveller has been through, and the last one once
    // it is reached, drawn again on the victory colour.
    let through = if t >= hops { n } else { k + 1 };
    for &i in order.iter().take(through as usize) {
        let f = if state.flags[i as usize] & FLAG_IMMUTABLE != 0 { F_IMMUTABLE } else { 0 };
        let (x, y) = (ds.coord(i % state.w), ds.coord(i / state.w));
        tile_redraw(dr, ds, x, y, state.dirs[i as usize], state.nums[i as usize], f, 0.0, Some(party::TINT));
    }

    let (ax, ay) = centre(order[k as usize]);
    let (bx, by) = centre(order[k as usize + 1]);
    let glide = f * f * (3.0 - 2.0 * f);
    let x = ax + (bx - ax) * glide;
    let hop = ts * 0.45 * 4.0 * f * (1.0 - f);
    let y = ay + (by - ay) * glide - hop;
    let arrived = t >= hops;

    // A shadow on the ground, then the traveller: a cloak and a head.
    let shadow = (ts * 0.16 * (1.0 - 0.5 * hop / (ts * 0.45))).max(1.0);
    dr.circle(x as i32, (y + hop + ts * 0.3) as i32, shadow as i32, party::GREY, party::GREY);
    let cloak = [(-0.2, 0.3), (0.0, -0.12), (0.2, 0.3)];
    party::shape(dr, x, y, ts, 0.0, &cloak, party::BLUE, party::BLACK);
    dr.circle(x as i32, (y - ts * 0.16) as i32, (ts * 0.11).max(1.0) as i32, party::PINK, party::BLACK);

    if arrived {
        // The flag goes up beside the traveller.
        let up = party::ease_out(party::phase(t, hops, hops + 0.3));
        let (px, base) = (bx + ts * 0.28, by + ts * 0.3);
        let top = base - ts * 0.7 * up;
        dr.thick_line((ts / 16.0).max(1.0), px, base, px, top, party::BLACK);
        let wave = 0.06 * party::sin(party::TURN * t * 2.0);
        let flag = [(0.0, 0.0), (0.3, 0.08 + wave), (0.0, 0.2)];
        party::shape(dr, px, top, ts * up, 0.0, &flag, party::RED, party::RED);
        party::burst(
            dr,
            bx,
            by - ts * 0.3,
            ts * 1.5,
            party::phase(t, hops + 0.1, hops + 0.9),
            14,
            7,
            party::GOLD,
        );
    }
    dr.update(0, 0, state.w * ds.tilesize + 2 * ds.border(), state.h * ds.tilesize + 2 * ds.border());
}

pub static SCENE: party::Scene = crate::scene!(c"Signpost", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_signpost: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_signpost) }
    }

    const KEYS: &str = "xX\u{8}";

    fn params(text: &str) -> Params {
        let mut p = Signpost::default_params();
        Signpost::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Signpost::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Signpost::new_desc(&p, &mut rs, false);
        assert_eq!(Signpost::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        made.desc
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
    fn c_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<(Vec<u8>, i32)>, usize> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mut state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut out = Vec::new();
            let mut refused = None;
            let text = |state| {
                let t = g.text_format.unwrap()(state);
                let bytes = CStr::from_ptr(t).to_bytes().to_vec();
                free(t as *mut c_void);
                (bytes, g.status.unwrap()(state))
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
    fn rust_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<(Vec<u8>, i32)>, usize> {
        let mut state = game(p, desc);
        // The C's text, a byte to a character.
        let text = |state: &State| {
            (Signpost::text_format(state).chars().map(|c| c as u8).collect(), Signpost::status(state))
        };
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Signpost::execute_move(&state, mv.as_bytes()).ok_or(k)?;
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
        (make(c()), make(&signpost))
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Signpost::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Signpost::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Signpost::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    #[test]
    fn matches_c_on_presets() {
        for i in 0..PRESETS.len() {
            let p = Signpost::encode_params(&PRESETS[i], true);
            for seed in 0..3 {
                compare(c(), &signpost, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("1x2", 3),
            ("2x1c", 3),
            ("2x2", 6),
            ("2x2c", 6),
            ("1x5", 4),
            ("5x1c", 4),
            ("3x3c", 6),
            ("3x3", 6),
            ("4x4c", 6),
            ("4x4", 6),
            ("3x5", 4),
            ("5x3c", 4),
            ("6x6c", 4),
            ("7x4", 4),
            ("7x7c", 3),
            ("8x8", 2),
            ("9x9c", 2),
            ("12x12", 2),
            ("11x16c", 1),
            ("15x15c", 1),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                let made = with_original_generators(true, || rust_desc(p, &seed));
                assert_eq!(made, c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["1x2", "2x2c", "1x5c", "3x5", "5x3c", "3x3", "6x4c", "8x8c", "10x9"] {
            for seed in 0..3 {
                compare(c(), &signpost, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "4x4c",
            "4x4",
            "4",
            "4c",
            "1x1",
            "1x1c",
            "1x2",
            "2x1",
            "0x4",
            "4x0",
            "0x0",
            "-3x3",
            "3x-3",
            "x3",
            "3x",
            "7x9c",
            "5c7",
            "46341x46341",
            "46340x46341",
            "100000x100000",
            "2147483647x1",
            "1x2147483647",
            "2147483647x2",
        ] {
            for full in [false, true] {
                let ours =
                    Signpost::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        for (p, desc) in [
            ("2x2", "1ce4ag"),
            ("2x2", "1cceg4a"),
            ("2x2", "cceg"),
            ("2x2", "cce"),
            ("2x2", "ccega"),
            ("2x2", "1ce4"),
            ("2x2", "1ce4ag1"),
            ("2x2", "5cceg"),
            ("2x2", "4cceg"),
            ("2x2", "0cceg"),
            ("2x2", "00004cceg"),
            ("2x2", "1c1c1e1g"),
            ("2x2", "cci"),
            ("2x2", "ccAg"),
            ("2x2", "cc g"),
            ("2x2", "1c-2ceg"),
            ("2x2", ""),
            ("3x3", "1cdeagahc9a"),
            ("3x3", "hhhhhhhhh"),
            ("3x3", "10hhhhhhhhh"),
            ("3x3", "9h9h9h9h9h9h9h9h9h"),
        ] {
            let ours =
                Signpost::validate_desc(&params(p), desc.as_bytes()).map(|e| e.to_str().unwrap().into());
            assert_eq!(ours, c_validate_desc(p, desc.as_bytes()), "{p}:{desc}");
        }
    }

    /// Descriptions no generator would make: numbers given twice, given
    /// numbers that cannot be joined, arrows that point off the board,
    /// boards already finished.
    const HANDWRITTEN: [(&str, &str); 14] = [
        ("2x2", "1ce4ag"),
        ("2x2", "1c2e4a3g"),
        ("2x2", "cceg"),
        ("2x2", "1c1e1g1a"),
        ("2x2", "4c3e2g1a"),
        ("2x2", "aaaa"),
        ("2x2", "1a4aaa"),
        ("3x3", "1cccccccc9a"),
        ("3x3", "1c2c3e6g5g4e7c8c9a"),
        ("3x3", "1c5cececgc9a"),
        ("3x3", "1c3c2e6g5g4e7c8c9a"),
        ("3x3", "eeeeeeeee"),
        ("4x2", "1c3cccgggg"),
        ("2x1", "1c2a"),
    ];

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        for (p, desc) in HANDWRITTEN {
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

    /// Every move there is on a board, tried on the C and here, some
    /// way into a game.
    #[test]
    fn every_move_is_taken_or_refused_as_by_the_c() {
        let mut boards: Vec<(String, String)> =
            HANDWRITTEN.iter().map(|&(p, d)| (p.into(), d.into())).collect();
        boards.push(("1x1".into(), "1a".into()));
        for p in ["3x3", "4x4c", "3x5", "5x2c", "6x6"] {
            for seed in 0..2 {
                boards.push((p.into(), rust_desc(p, &format!("moves{seed}"))));
            }
        }
        for (p, desc) in &boards {
            let start = game(p, desc);
            let (w, h) = (start.w, start.h);
            let mut all: Vec<String> = vec!["H".into(), "".into(), "L".into(), "Q0,0".into(), "L0,0".into()];
            for i in 0..w * h {
                let (x, y) = (i % w, i / w);
                all.push(format!("C{x},{y}"));
                all.push(format!("X{x},{y}"));
                for j in 0..w * h {
                    all.push(format!("L{x},{y}-{},{}", j % w, j / w));
                }
            }
            all.extend(
                ["C-1,0", "X0,99", "L0,0-9,9", "L-1,0-0,0", "C 0, 0", "L 0,0-1,0", "C0,0junk", "S", "Sjunk"]
                    .map(String::from),
            );

            // A game played by taking, at each step, the first moves
            // that are accepted, from a different place in the list.
            let mut line: Vec<String> = Vec::new();
            let mut state = start.clone();
            for step in 0..12usize {
                let refs: Vec<&str> = line.iter().map(String::as_str).collect();
                for mv in &all {
                    let mut with = refs.clone();
                    with.push(mv);
                    assert_eq!(rust_play(p, desc, &with), c_play(p, desc, &with), "{p}:{desc} {with:?}");
                }
                let n = all.len();
                let Some(mv) = (0..n)
                    .map(|k| &all[(k + step * 37 + 5) % n])
                    .find(|mv| mv.as_str() != "H" && Signpost::execute_move(&state, mv.as_bytes()).is_some())
                else {
                    break;
                };
                state = played(&state, mv);
                line.push(mv.clone());
            }
        }
    }

    #[test]
    fn solving_gives_a_move_the_c_takes_too() {
        for (p, desc) in [
            ("4x4c", rust_desc("4x4c", "s0")),
            ("5x5", rust_desc("5x5", "s1")),
            ("3x6", rust_desc("3x6", "s2")),
        ] {
            let start = game(p, &desc);
            let mv = Signpost::solve(&start, &start, None).unwrap();
            let solved = played(&start, &mv);
            assert!(solved.completed && solved.used_solve);
            assert_eq!(rust_play(p, &desc, &[&mv]), c_play(p, &desc, &[&mv]));
            // Every number is there and each points at the next.
            for n in 1..solved.n {
                assert!(solved.ispointingi(solved.numsi[n as usize], solved.numsi[n as usize + 1]));
            }
        }
    }

    #[test]
    fn solve_says_what_it_cannot_do() {
        // Two given numbers that cannot be joined.
        let s = game("2x2", "1c1e1g1a");
        assert!(Signpost::solve(&s, &s, None).is_err());
        // Arrows that all point up: nowhere to go.
        let s = game("2x2", "1a4aaa");
        assert_eq!(Signpost::solve(&s, &s, None), Err(c"Puzzle is impossible."));
    }

    #[test]
    fn directions_are_the_eight_in_line() {
        assert_eq!(whichdir(2, 2, 2, 0), 0);
        assert_eq!(whichdir(2, 2, 4, 0), 1);
        assert_eq!(whichdir(2, 2, 5, 2), 2);
        assert_eq!(whichdir(2, 2, 3, 3), 3);
        assert_eq!(whichdir(2, 2, 2, 9), 4);
        assert_eq!(whichdir(2, 2, 0, 4), 5);
        assert_eq!(whichdir(2, 2, 0, 2), 6);
        assert_eq!(whichdir(2, 2, 1, 1), 7);
        assert_eq!(whichdir(2, 2, 3, 0), -1);
        assert_eq!(whichdir(2, 2, 2, 2), -1);
    }

    #[test]
    fn a_link_numbers_the_chain_it_makes() {
        // 1 at the top left pointing right, then down, then left.
        let s = game("2x2", "1ce4ag");
        assert_eq!(s.nums, [1, 0, 4, 0]);
        // Linking the 1 to the square it points at numbers that square.
        let s = played(&s, "L0,0-1,0");
        assert_eq!(s.nums, [1, 2, 4, 0]);
        assert_eq!(s.next[0], 1);
        assert_eq!(s.prev[1], 0);
        assert!(!s.completed);
        let s = played(&s, "L1,0-1,1");
        // With 3 beside the 4 it points at, the last link makes itself.
        assert_eq!(s.nums, [1, 2, 4, 3]);
        assert_eq!(s.next[3], 2);
        assert!(s.completed);
    }

    #[test]
    fn chains_without_numbers_get_letters() {
        let desc = rust_desc("5x5", "letters");
        let start = game("5x5", &desc);
        // Find two squares with no number where one points at the other.
        let n = start.n;
        let mut found = None;
        'find: for i in 0..n {
            for j in 0..n {
                if start.nums[i as usize] == 0
                    && start.nums[j as usize] == 0
                    && start.isvalidmove(false, i % 5, i / 5, j % 5, j / 5)
                {
                    found = Some((i, j));
                    break 'find;
                }
            }
        }
        let (i, j) = found.expect("two empty squares in line");
        let s = played(&start, &format!("L{},{}-{},{}", i % 5, i / 5, j % 5, j / 5));
        // The first colour free: a, and a+1.
        assert_eq!(s.nums[i as usize], n + 1);
        assert_eq!(s.nums[j as usize], n + 2);
        assert_eq!(tile_text(n, s.nums[i as usize]), "a");
        assert_eq!(tile_text(n, s.nums[j as usize]), "a+1");
        // Cutting it puts both back.
        let s = played(&s, &format!("C{},{}", i % 5, i / 5));
        assert_eq!(s.nums, start.nums);
    }

    #[test]
    fn tile_text_runs_past_z() {
        let n = 99;
        assert_eq!(tile_text(n, 7), "7");
        assert_eq!(tile_text(n, 0), "0");
        assert_eq!(tile_text(n, -3), "-3");
        assert_eq!(tile_text(n, 100), "a");
        assert_eq!(tile_text(n, 26 * 100 + 5), "z+5");
        assert_eq!(tile_text(n, 27 * 100), "aa");
        assert_eq!(tile_text(n, 28 * 100 + 12), "ab+12");
        assert_eq!(tile_text(n, 53 * 100), "ba");
    }

    #[test]
    fn text_shows_every_column_of_a_board_that_is_not_square() {
        let s = game("3x2", "1cccgg6g");
        let text = Signpost::text_format(&s);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines[0], "E I E   E   ");
        assert_eq!(lines[1], " 1          ");
        assert_eq!(lines[3], "W   W   W I ");
        assert_eq!(lines[4], "         6  ");
        assert_eq!(rust_play("3x2", "1cccgg6g", &[]), c_play("3x2", "1cccgg6g", &[]));
        assert_eq!(rust_play("2x4", "1cccgggg8g", &["H"]), c_play("2x4", "1cccgggg8g", &["H"]));
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h, corner, full) in [
            ("4x4c", 4, 4, true, "4x4c"),
            ("4x4", 4, 4, false, "4x4"),
            ("7", 7, 7, false, "7x7"),
            ("7c", 7, 7, true, "7x7c"),
            ("3x9c", 3, 9, true, "3x9c"),
        ] {
            let p = params(text);
            assert_eq!((p.w, p.h, p.force_corner_start), (w, h, corner), "{text}");
            assert_eq!(Signpost::encode_params(&p, true), full);
            assert_eq!(Signpost::encode_params(&p, false), format!("{w}x{h}"));
        }
    }

    #[test]
    fn presets_are_valid() {
        let mut names = Vec::new();
        for i in 0.. {
            let Some((name, p)) = Signpost::fetch_preset(i) else {
                break;
            };
            assert_eq!(Signpost::validate_params(&p, true), None);
            names.push(name);
        }
        assert_eq!(names, ["4x4", "4x4, free ends", "5x5", "5x5, free ends", "6x6", "7x7"]);
        assert!(Signpost::fetch_preset(-1).is_none());
    }

    #[test]
    fn generated_puzzles_start_and_end_where_asked() {
        for seed in 0..5 {
            let desc = rust_desc("5x5c", &format!("corner{seed}"));
            let s = game("5x5c", &desc);
            assert_eq!(s.nums[0], 1);
            assert_eq!(s.nums[24], 25);
            // And the solver does them.
            assert_eq!(s.clone().solve_state(), 1);
            // No number given can be done without.
            for i in 0..25 {
                if s.flags[i] & FLAG_IMMUTABLE != 0 && s.nums[i] != 1 && s.nums[i] != 25 {
                    let mut without = s.clone();
                    without.flags[i] &= !FLAG_IMMUTABLE;
                    without.strip_nums();
                    assert!(without.solve_state() <= 0, "{desc} square {i}");
                }
            }
        }
    }

    fn ui() -> Ui {
        Ui {
            cx: 0,
            cy: 0,
            cshow: false,
            dragging: false,
            drag_is_from: false,
            sx: 0,
            sy: 0,
            dx: 0,
            dy: 0,
            gear_mode: false,
        }
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        let n = state.n as usize;
        DrawState {
            tilesize,
            started: false,
            w: state.w,
            n: state.n,
            nums: vec![0; n],
            dirp: vec![-1; n],
            f: vec![0; n],
            angle_offset: 0.0,
            dragging: false,
            dx: 0,
            dy: 0,
            dragb: None,
        }
    }

    #[test]
    fn a_drag_links_from_or_to_the_square_it_began_in() {
        let s = game("2x2", "1ce4ag");
        let ds = drawstate(&s, 40);
        let at = |x: i32| 20 + x * 40 + 20;
        let mut u = ui();

        // Left: from the 1 to the square it points at.
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(0), at(0), ffi::LEFT_BUTTON),
            Move::UiUpdate
        );
        assert!(u.dragging && u.drag_is_from);
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(1), at(0), ffi::LEFT_DRAG),
            Move::UiUpdate
        );
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(1), at(0), ffi::LEFT_RELEASE),
            Move::Make("L0,0-1,0".into())
        );
        assert!(!u.dragging);

        // Right: to the square it began in.
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(1), at(0), ffi::RIGHT_BUTTON),
            Move::UiUpdate
        );
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(0), at(0), ffi::RIGHT_RELEASE),
            Move::Make("L0,0-1,0".into())
        );

        // Not to a square it does not point at.
        Signpost::interpret_move(&s, &mut u, Some(&ds), at(0), at(0), ffi::LEFT_BUTTON);
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(0), at(1), ffi::LEFT_RELEASE),
            Move::UiUpdate
        );

        // Nothing drags from the last number as given, or to the 1.
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(0), at(1), ffi::LEFT_BUTTON),
            Move::Unused
        );
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), at(0), at(0), ffi::RIGHT_BUTTON),
            Move::Unused
        );
        // Nor from outside the board.
        assert_eq!(Signpost::interpret_move(&s, &mut u, Some(&ds), 2, 2, ffi::LEFT_BUTTON), Move::Unused);

        // Dragging a linked square off the board cuts its links.
        let linked = played(&s, "L0,0-1,0");
        Signpost::interpret_move(&linked, &mut u, Some(&ds), at(1), at(0), ffi::LEFT_BUTTON);
        assert_eq!(
            Signpost::interpret_move(&linked, &mut u, Some(&ds), 2, 2, ffi::LEFT_RELEASE),
            Move::Make("C1,0".into())
        );
        Signpost::interpret_move(&linked, &mut u, Some(&ds), at(1), at(0), ffi::RIGHT_BUTTON);
        assert_eq!(
            Signpost::interpret_move(&linked, &mut u, Some(&ds), 2, 2, ffi::RIGHT_RELEASE),
            Move::Make("X1,0".into())
        );
        // An unlinked one has nothing to cut.
        Signpost::interpret_move(&s, &mut u, Some(&ds), at(1), at(0), ffi::LEFT_BUTTON);
        assert_eq!(Signpost::interpret_move(&s, &mut u, Some(&ds), 2, 2, ffi::LEFT_RELEASE), Move::UiUpdate);
    }

    #[test]
    fn the_cursor_drags_too() {
        let s = game("2x2", "1ce4ag");
        let ds = drawstate(&s, 40);
        let mut u = ui();

        // The first press only shows the cursor.
        assert_eq!(Signpost::interpret_move(&s, &mut u, Some(&ds), 0, 0, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(u.cshow && !u.dragging);
        assert_eq!(Signpost::current_key_label(&u, &s, ffi::CURSOR_SELECT), c"From here");
        assert_eq!(Signpost::current_key_label(&u, &s, ffi::CURSOR_SELECT2), c"To here");
        assert_eq!(Signpost::interpret_move(&s, &mut u, Some(&ds), 0, 0, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(u.dragging && u.drag_is_from);
        assert_eq!(Signpost::current_key_label(&u, &s, ffi::CURSOR_SELECT), c"Cancel");
        assert_eq!(Signpost::interpret_move(&s, &mut u, Some(&ds), 0, 0, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!((u.dx, u.dy), (20 + 40 + 20, 20 + 20));
        assert_eq!(Signpost::current_key_label(&u, &s, ffi::CURSOR_SELECT), c"To here");
        assert_eq!(
            Signpost::interpret_move(&s, &mut u, Some(&ds), 0, 0, ffi::CURSOR_SELECT),
            Move::Make("L0,0-1,0".into())
        );

        // Backspace and x cut the links of the square under the cursor;
        // X those of its whole chain.
        let linked = played(&s, "L0,0-1,0");
        assert_eq!(Signpost::interpret_move(&linked, &mut u, Some(&ds), 0, 0, 8), Move::Make("C1,0".into()));
        assert_eq!(
            Signpost::interpret_move(&linked, &mut u, Some(&ds), 0, 0, 'x' as i32),
            Move::Make("C1,0".into())
        );
        assert_eq!(
            Signpost::interpret_move(&linked, &mut u, Some(&ds), 0, 0, 'X' as i32),
            Move::Make("X1,0".into())
        );
        assert_eq!(Signpost::interpret_move(&s, &mut u, Some(&ds), 0, 0, 8), Move::UiUpdate);
        u.cshow = false;
        assert_eq!(Signpost::interpret_move(&linked, &mut u, Some(&ds), 0, 0, 8), Move::Unused);
        assert_eq!(Signpost::current_key_label(&u, &s, ffi::CURSOR_SELECT), c"");
    }

    #[test]
    fn finishing_stops_a_drag_and_flashes_unless_solved_for_you() {
        let s = game("2x2", "1ce4ag");
        let done = played(&played(&s, "L0,0-1,0"), "L1,0-1,1");
        let mut u = ui();
        u.cshow = true;
        u.dragging = true;
        assert!(Signpost::changed_state(&mut u, Some(&s), &done));
        assert!(!u.cshow && !u.dragging);
        assert_eq!(Signpost::flash_length(&s, &done, 1, &mut u), FLASH_SPIN);
        assert_eq!(Signpost::status(&done), 1);

        let mv = Signpost::solve(&s, &s, None).unwrap();
        let solved = played(&s, &mv);
        assert!(!Signpost::changed_state(&mut u, Some(&s), &solved));
        assert_eq!(Signpost::flash_length(&s, &solved, 1, &mut u), 0.0);
    }

    #[test]
    fn preferences_and_keys() {
        let mut u = ui();
        match &Signpost::get_prefs(&u)[0] {
            ConfigItem::Choices { selected, .. } => assert_eq!(*selected, 0),
            _ => panic!(),
        }
        u.gear_mode = true;
        match &Signpost::get_prefs(&u)[0] {
            ConfigItem::Choices { selected, .. } => assert_eq!(*selected, 1),
            _ => panic!(),
        }
        let (keys, arrows) = Signpost::request_keys(&params("4x4"));
        assert_eq!(keys.len(), 1);
        assert_eq!(keys[0].button, 8);
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT_RIGHT);
    }

    /// A chain made by `fill_by_turning` has every number once, each in
    /// a square whose arrow points at the next.
    #[test]
    fn a_chain_made_by_turning_is_a_chain() {
        for (w, h) in [(1, 2), (2, 1), (2, 2), (1, 7), (6, 1), (3, 3), (5, 4), (4, 9), (12, 12), (30, 17)] {
            for corners in [false, true] {
                for seed in 0..4 {
                    let mut rs = RandomState::new(format!("turn{w}x{h}{seed}").as_bytes());
                    let mut state = State::blank(w, h);
                    let (headi, taili) = state.fill_by_turning(&mut rs, corners);
                    let n = (w * h) as usize;
                    let mut at = vec![usize::MAX; n + 1];
                    for i in 0..n {
                        assert!((1..=n as i32).contains(&state.nums[i]));
                        assert_eq!(at[state.nums[i] as usize], usize::MAX, "{w}x{h} {seed}");
                        at[state.nums[i] as usize] = i;
                    }
                    assert_eq!((at[1], at[n]), (headi as usize, taili as usize));
                    if corners {
                        assert_eq!((headi, taili), (0, n as i32 - 1));
                    }
                    for num in 1..n {
                        let (a, b) = (at[num] as i32, at[num + 1] as i32);
                        assert_eq!(
                            state.whichdiri(a, b),
                            state.dirs[a as usize],
                            "{w}x{h} {seed} from {num}"
                        );
                    }
                }
            }
        }
    }

    /// One chain is not made every time.
    #[test]
    fn chains_made_by_turning_differ() {
        let chain = |seed: &str| {
            let mut rs = RandomState::new(seed.as_bytes());
            let mut state = State::blank(9, 9);
            state.fill_by_turning(&mut rs, true);
            state.nums
        };
        assert_ne!(chain("a"), chain("b"));
        assert_eq!(chain("a"), chain("a"));
        // And little is left of the rows it began as.
        let nums = chain("a");
        let beside = (0..81).filter(|&i| i % 9 != 8 && (nums[i] - nums[i + 1]).abs() == 1).count();
        assert!(beside < 20, "{beside}");
    }

    /// The numbers given are those the C would give, solving from
    /// nothing each time, and the random numbers are left where it
    /// would leave them.
    #[test]
    fn numbers_are_given_and_taken_back_as_by_solving_afresh() {
        let mut boards = 0;
        for (w, h, seeds) in [
            (2, 2, 4),
            (3, 3, 30),
            (4, 4, 60),
            (5, 5, 60),
            (3, 8, 30),
            (7, 7, 40),
            (9, 6, 30),
            (10, 10, 20),
            (13, 13, 8),
            (16, 16, 3),
        ] {
            for seed in 0..seeds {
                let mut rs = RandomState::new(format!("strip{w}x{h}{seed}").as_bytes());
                let mut state = State::blank(w, h);
                let corners = seed % 2 == 0;
                // Chains of both makes.
                let (headi, taili) = if seed % 4 < 2 && w * h <= 100 {
                    loop {
                        let (headi, taili) = if corners {
                            (0, w * h - 1)
                        } else {
                            (rs.upto(2) as i32, 2 + rs.upto((w * h - 2) as _) as i32)
                        };
                        if state.new_game_fill(&mut rs, headi, taili) {
                            break (headi, taili);
                        }
                    }
                } else {
                    state.fill_by_turning(&mut rs, corners)
                };
                state.flags[headi as usize] |= FLAG_IMMUTABLE;
                state.flags[taili as usize] |= FLAG_IMMUTABLE;

                let mut plain = state.clone();
                let mut plain_rs = rs.clone();
                let found = plain.new_game_strip_plainly(&mut plain_rs);
                let lines = Lines::new(&state);
                assert_eq!(state.strip_quickly(&mut rs), Some(found), "{w}x{h} {seed}");
                assert!(!lines.broken.get());
                if found {
                    assert!(state.flags == plain.flags, "{w}x{h} {seed}");
                }
                assert_eq!(rs.upto(1 << 20), plain_rs.upto(1 << 20), "{w}x{h} {seed}");
                boards += 1;
            }
        }
        assert!(boards > 250);
    }

    /// `Links` makes the links `solve_state` makes, from whatever
    /// numbers.
    #[test]
    fn links_are_those_of_the_solver() {
        for (w, h, seeds) in [(3, 3, 20), (4, 4, 40), (6, 5, 40), (8, 8, 30), (11, 11, 10)] {
            for seed in 0..seeds {
                let mut rs = RandomState::new(format!("links{w}x{h}{seed}").as_bytes());
                let mut state = State::blank(w, h);
                let (headi, taili) = state.fill_by_turning(&mut rs, seed % 2 == 0);
                state.flags[headi as usize] |= FLAG_IMMUTABLE;
                state.flags[taili as usize] |= FLAG_IMMUTABLE;
                let lines = Lines::new(&state);
                let mut links = Links::new(&lines, &state);
                let mut order: Vec<i32> = (0..w * h).collect();
                rs.shuffle(&mut order);
                // A few numbers at a time, and one at a time.
                let step = 1 + seed as usize % 3;
                for some in order.chunks(step) {
                    let solved = links.run();
                    let mut plain = state.clone();
                    plain.strip_nums();
                    assert_eq!(plain.solve_state() > 0, solved, "{w}x{h} {seed}");
                    assert_eq!(links.next, plain.next, "{w}x{h} {seed}");
                    for i in 0..(w * h) as usize {
                        let real = if plain.is_real_num(plain.nums[i]) { plain.nums[i] } else { 0 };
                        assert_eq!(links.num[i], real, "{w}x{h} {seed} square {i}");
                    }
                    for &j in some {
                        state.flags[j as usize] |= FLAG_IMMUTABLE;
                        links.give(j as usize, state.nums[j as usize]);
                    }
                }
                assert!(links.run());
                assert!(!lines.broken.get());
            }
        }
    }

    /// A puzzle whose chain was made by turning is one both solvers do,
    /// with no number that could be done without.
    #[test]
    fn puzzles_made_the_other_way_are_good() {
        for (p, seeds) in
            [("2x2", 2), ("3x3c", 4), ("1x9", 2), ("6x6", 4), ("7x5c", 4), ("12x12c", 2), ("18x18", 1)]
        {
            for seed in 0..seeds {
                let pr = params(p);
                let mut rs = RandomState::new(format!("other{seed}").as_bytes());
                let desc = generate(&pr, &mut rs, Some(0));
                assert_eq!(c_validate_desc(p, desc.as_bytes()), None, "{p} {desc}");
                let s = game(p, &desc);
                let n = s.n as usize;
                if pr.force_corner_start {
                    assert_eq!((s.nums[0], s.nums[n - 1]), (1, s.n));
                }
                assert_eq!(s.clone().solve_state(), 1, "{p} {desc}");
                for i in 0..n {
                    if s.flags[i] & FLAG_IMMUTABLE != 0 && s.nums[i] != 1 && s.nums[i] != s.n {
                        let mut without = s.clone();
                        without.flags[i] &= !FLAG_IMMUTABLE;
                        without.strip_nums();
                        assert!(without.solve_state() <= 0, "{desc} square {i}");
                    }
                }
                // And the C's own solver, by way of Solve.
                let (mut c, mut rust) = sessions_with_desc(p, &desc);
                c.solve();
                rust.solve();
                assert_same(&format!("{p} {desc}"), &c.transcript(), &rust.transcript());
                assert_eq!(c.status(), 1, "{p} {desc}");
            }
        }
    }

    #[test]
    fn large_puzzles_are_made_without_the_tries_the_c_needs() {
        let desc = with_original_generators(false, || rust_desc("32x32c", "large"));
        let s = game("32x32c", &desc);
        assert_eq!((s.nums[0], s.nums[1023]), (1, 1024));
        assert_eq!(s.clone().solve_state(), 1);
    }

    #[test]
    fn the_original_generator_can_be_asked_for() {
        // Where the C's way does not take long the puzzle is the C's
        // either way.
        for (p, seed) in [("6x6c", "a"), ("12x12", "b"), ("3x10c", "c")] {
            let original = with_original_generators(true, || rust_desc(p, seed));
            assert_eq!(original, c_desc(p, seed));
            assert_eq!(with_original_generators(false, || rust_desc(p, seed)), original);
        }
        with_original_generators(true, || compare(c(), &signpost, Some("6x6"), "original", 3, 100, ""));
        // It is no part of a game's parameters.
        assert_eq!(Signpost::configure(&params("40x40")).len(), 3);
        assert_eq!(Signpost::encode_params(&params("40x40c"), true), "40x40c");
    }
}
