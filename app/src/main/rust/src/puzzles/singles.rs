//! Singles (Hitori): black out squares until no number comes twice in a
//! row or column, with no two black squares side by side and the rest
//! all in one piece.
//!
//! Ported from `singles.c` in Simon Tatham's Portable Puzzle Collection.
//!
//! The one thing done differently is how the solver finds the squares
//! that would cut the white region in two if blackened. The C tries each
//! in turn and floods the grid; here one depth-first walk finds them all
//! (they are the cut vertices of the region), which gives the same
//! answers in the same order, and makes the generator quick on big
//! grids.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::latin::latin_generate_rect;
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const COL_BACKGROUND: i32 = 0;
const COL_UNUSED1: i32 = 1;
const COL_LOWLIGHT: i32 = 2;
const COL_BLACK: i32 = 3;
const COL_WHITE: i32 = 4;
const COL_BLACKNUM: i32 = 5;
const COL_GRID: i32 = 6;
const COL_CURSOR: i32 = 7;
const COL_ERROR: i32 = 8;
const NCOLOURS: usize = 9;

const PREF_SHOW_BLACK_NUMS: usize = 0;

const FLASH_TIME: f32 = 0.7;

const F_BLACK: u8 = 0x1;
const F_CIRCLE: u8 = 0x2;
const F_ERROR: u8 = 0x4;

const DIFF_EASY: i32 = 0;
const DIFF_TRICKY: i32 = 1;
const DIFF_MAX: i32 = 2;
const DIFF_ANY: i32 = 3;
const DIFF_NAMES: [&str; 2] = ["Easy", "Tricky"];
const DIFF_CHARS: &[u8; 2] = b"ek";

/// How many times to put new numbers under the black squares before
/// starting again with new black squares.
const MAXTRIES: i32 = 20;

/// The largest number there is a character for: numbers run from 1, so
/// the digits and the two alphabets are enough for 61. (The C allowed
/// 62, and wrote a description it then refused; that is fixed there too.)
const MAX_SIZE: i32 = 9 + 26 + 26;

const DXS: [i32; 4] = [0, 1, 0, -1];
const DYS: [i32; 4] = [-1, 0, 1, 0];

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    diff: i32,
}

const PRESETS: [Params; 10] = [
    Params { w: 5, h: 5, diff: DIFF_EASY },
    Params { w: 5, h: 5, diff: DIFF_TRICKY },
    Params { w: 6, h: 6, diff: DIFF_EASY },
    Params { w: 6, h: 6, diff: DIFF_TRICKY },
    Params { w: 8, h: 8, diff: DIFF_EASY },
    Params { w: 8, h: 8, diff: DIFF_TRICKY },
    Params { w: 10, h: 10, diff: DIFF_EASY },
    Params { w: 10, h: 10, diff: DIFF_TRICKY },
    Params { w: 12, h: 12, diff: DIFF_EASY },
    Params { w: 12, h: 12, diff: DIFF_TRICKY },
];

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    /// The number in each square, row by row. Never changes.
    nums: Rc<[u8]>,
    flags: Vec<u8>,
    completed: bool,
    used_solve: bool,
}

pub struct Ui {
    cx: i32,
    cy: i32,
    cshow: bool,
    show_black_nums: bool,
}

const DS_BLACK: u8 = 0x1;
const DS_CIRCLE: u8 = 0x2;
const DS_CURSOR: u8 = 0x4;
const DS_BLACK_NUM: u8 = 0x8;
const DS_ERROR: u8 = 0x10;
const DS_FLASH: u8 = 0x20;

pub struct DrawState {
    tilesize: i32,
    started: bool,
    flags: Vec<u8>,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }

    fn crad(&self) -> i32 {
        self.tilesize / 2 - 1
    }

    fn textsz(&self) -> i32 {
        14 * self.crad() / 10 - 1
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }

    fn square_at(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }
}

/// The character for a number: digits, then lower case, then upper.
fn n2c(num: u8) -> char {
    (match num {
        0..=9 => b'0' + num,
        10..=35 => b'a' + num - 10,
        _ => b'A' + (num - 36),
    }) as char
}

fn c2n(c: u8) -> i32 {
    match c {
        b'0'..=b'9' => (c - b'0') as i32,
        b'a'..=b'z' => (c - b'a') as i32 + 10,
        b'A'..=b'Z' => (c - b'A') as i32 + 10 + 26,
        _ => -1,
    }
}

/// The numbers of a description, or what is wrong with it.
fn unpick_desc(params: &Params, desc: &[u8]) -> Result<Vec<u8>, &'static CStr> {
    let n = (params.w * params.h) as usize;
    let o = params.w.max(params.h);

    if desc.len() != n {
        return Err(c"Game description is wrong length");
    }
    let mut nums = Vec::with_capacity(n);
    for &c in desc {
        let num = c2n(c);
        if num <= 0 || num > o {
            return Err(c"Invalid character in game description");
        }
        nums.push(num as u8);
    }
    Ok(nums)
}

/// How many pairs of white squares in one line have the same number.
/// With `mark`, flags both of a pair if both are circled.
fn check_rowcol(nums: &[u8], flags: &mut [u8], start: usize, di: usize, sz: usize, mark: bool) -> usize {
    let mut nerr = 0;
    for n in 0..sz {
        let i = start + n * di;
        if flags[i] & F_BLACK != 0 {
            continue;
        }
        for m in n + 1..sz {
            let j = start + m * di;
            if flags[j] & F_BLACK != 0 || nums[i] != nums[j] {
                continue;
            }
            nerr += 1;
            if mark && flags[i] & F_CIRCLE != 0 && flags[j] & F_CIRCLE != 0 {
                flags[i] |= F_ERROR;
                flags[j] |= F_ERROR;
            }
        }
    }
    nerr
}

/// Whether the grid is solved. With `mark`, sets the error flags afresh;
/// with `must_fill`, every white square has to be circled as well.
fn check_complete(w: usize, h: usize, nums: &[u8], flags: &mut [u8], mark: bool, must_fill: bool) -> bool {
    let n = w * h;
    let mut error = 0usize;

    if mark {
        for f in flags.iter_mut() {
            *f &= !F_ERROR;
        }
    }

    // Squares of one colour that touch, joined up.
    let mut dsf = Dsf::new(n);
    for i in 0..n {
        if i % w < w - 1 && (flags[i] ^ flags[i + 1]) & F_BLACK == 0 {
            dsf.merge(i, i + 1);
        }
        if i + w < n && (flags[i] ^ flags[i + w]) & F_BLACK == 0 {
            dsf.merge(i, i + w);
        }
    }

    if must_fill {
        error += flags.iter().filter(|&&f| f & (F_BLACK | F_CIRCLE) == 0).count();
    }

    // No two black squares next to each other.
    let mut nwhite = 0;
    for i in 0..n {
        if flags[i] & F_BLACK != 0 {
            if dsf.size(i) > 1 {
                error += 1;
                if mark {
                    flags[i] |= F_ERROR;
                }
            }
        } else {
            nwhite += 1;
        }
    }

    // No number twice in a line.
    for x in 0..w {
        error += check_rowcol(nums, flags, x, w, h, mark);
    }
    for y in 0..h {
        error += check_rowcol(nums, flags, y * w, 1, w, mark);
    }

    // The white squares all in one piece: if they are not, everything
    // outside the largest piece is wrong.
    let mut largest = 0;
    let mut canonical = usize::MAX;
    for i in 0..n {
        if flags[i] & F_BLACK == 0 {
            let size = dsf.size(i);
            if largest < size {
                largest = size;
                canonical = dsf.canonify(i);
            }
        }
    }
    if largest < nwhite {
        for i in 0..n {
            if flags[i] & F_BLACK == 0 && dsf.canonify(i) != canonical {
                error += 1;
                if mark {
                    flags[i] |= F_ERROR;
                }
            }
        }
    }

    error == 0
}

/// The move that takes one set of flags to another, square by square.
fn state_diff(w: usize, h: usize, src: &[u8], dst: &[u8], is_solve: bool) -> String {
    let mask = F_BLACK | F_CIRCLE;
    let mut ret = String::new();
    if is_solve {
        ret.push_str("S;");
    }
    for x in 0..w {
        for y in 0..h {
            let i = y * w + x;
            if (src[i] ^ dst[i]) & mask != 0 {
                let c = if dst[i] & F_BLACK != 0 {
                    'B'
                } else if dst[i] & F_CIRCLE != 0 {
                    'C'
                } else {
                    'E'
                };
                let _ = write!(ret, "{c}{x},{y};");
            }
        }
    }
    ret
}

// ---- Solver ----

/// Something the solver has decided to do to a square.
#[derive(Clone, Copy)]
struct Op {
    at: u32,
    black: bool,
}

/// A grid being solved (or, in the generator, made).
struct Solver {
    w: usize,
    h: usize,
    nums: Vec<u8>,
    flags: Vec<u8>,
    /// A deduction contradicted what was there.
    impossible: bool,
    /// Deductions waiting to be carried out, in order.
    ops: Vec<Op>,

    // For the walk over the white region.
    /// When the walk reached each square, from 1; 0 if it has not.
    disc: Vec<u32>,
    /// The earliest square reachable from each square's subtree by one
    /// step back.
    low: Vec<u32>,
    parent: Vec<u32>,
    /// Blackening this square would split the white region.
    cut: Vec<bool>,
    stack: Vec<(u32, u8)>,
}

impl Solver {
    fn new(w: usize, h: usize) -> Solver {
        let n = w * h;
        Solver {
            w,
            h,
            nums: vec![0; n],
            flags: vec![0; n],
            impossible: false,
            ops: Vec::new(),
            disc: vec![0; n],
            low: vec![0; n],
            parent: vec![0; n],
            cut: vec![false; n],
            stack: Vec::new(),
        }
    }

    fn of(w: usize, h: usize, nums: &[u8], flags: &[u8]) -> Solver {
        let mut s = Solver::new(w, h);
        s.nums.copy_from_slice(nums);
        for (to, from) in s.flags.iter_mut().zip(flags) {
            *to = from & (F_BLACK | F_CIRCLE);
        }
        s
    }

    /// The square at `(x, y)`, if that is on the grid.
    fn at(&self, x: i32, y: i32) -> Option<usize> {
        (x >= 0 && (x as usize) < self.w && y >= 0 && (y as usize) < self.h)
            .then(|| y as usize * self.w + x as usize)
    }

    fn add(&mut self, at: usize, black: bool) {
        self.ops.push(Op { at: at as u32, black });
    }

    /// A square next to a new black one has to be white.
    fn op_circle(&mut self, x: i32, y: i32) {
        let Some(i) = self.at(x, y) else { return };
        if self.flags[i] & F_BLACK != 0 {
            self.impossible = true;
            return;
        }
        if self.flags[i] & F_CIRCLE == 0 {
            self.add(i, false);
        }
    }

    /// A square in line with a new circle, with the same number, has to
    /// be black.
    fn op_blacken(&mut self, i: usize, num: u8) {
        if self.nums[i] != num {
            return;
        }
        if self.flags[i] & F_CIRCLE != 0 {
            self.impossible = true;
            return;
        }
        if self.flags[i] & F_BLACK == 0 {
            self.add(i, true);
        }
    }

    /// Carries out everything waiting, and whatever follows from it.
    /// Returns how many squares changed.
    fn ops_do(&mut self) -> usize {
        let (w, h) = (self.w, self.h);
        let mut next = 0;
        let mut done = 0;

        while next < self.ops.len() {
            let op = self.ops[next];
            next += 1;
            let i = op.at as usize;
            let (x, y) = ((i % w) as i32, (i / w) as i32);

            if op.black {
                if self.flags[i] & F_CIRCLE != 0 {
                    self.impossible = true;
                    return done;
                }
                if self.flags[i] & F_BLACK == 0 {
                    self.flags[i] |= F_BLACK;
                    done += 1;
                    self.op_circle(x - 1, y);
                    self.op_circle(x + 1, y);
                    self.op_circle(x, y - 1);
                    self.op_circle(x, y + 1);
                }
            } else {
                if self.flags[i] & F_BLACK != 0 {
                    self.impossible = true;
                    return done;
                }
                if self.flags[i] & F_CIRCLE == 0 {
                    self.flags[i] |= F_CIRCLE;
                    done += 1;
                    let num = self.nums[i];
                    let (x, y) = (x as usize, y as usize);
                    for xx in (0..w).filter(|&xx| xx != x) {
                        self.op_blacken(y * w + xx, num);
                    }
                    for yy in (0..h).filter(|&yy| yy != y) {
                        self.op_blacken(yy * w + x, num);
                    }
                }
            }
        }
        self.ops.clear();
        done
    }

    /// The square between two the same has to be white: one of the two
    /// is black.
    fn singlesep(&mut self) {
        let (w, h) = (self.w, self.h);
        for x in 0..w {
            for y in 0..h {
                let i = y * w + x;
                if x + 2 < w && self.nums[i] == self.nums[i + 2] && self.flags[i + 1] & F_CIRCLE == 0 {
                    self.add(i + 1, false);
                }
                if y + 2 < h && self.nums[i] == self.nums[i + 2 * w] && self.flags[i + w] & F_CIRCLE == 0 {
                    self.add(i + w, false);
                }
            }
        }
    }

    /// Two the same side by side: one of them stays, so any other in
    /// that line goes.
    fn doubles(&mut self) {
        let (w, h) = (self.w, self.h);
        for y in 0..h {
            for x in 0..w {
                let i = y * w + x;
                if self.flags[i] & F_BLACK != 0 {
                    continue;
                }
                let num = self.nums[i];

                if x + 1 < w && self.flags[i + 1] & F_BLACK == 0 && self.nums[i + 1] == num {
                    for xx in 0..w {
                        let j = y * w + xx;
                        if xx != x && xx != x + 1 && self.nums[j] == num && self.flags[j] & F_BLACK == 0 {
                            self.add(j, true);
                        }
                    }
                }

                if y + 1 < h && self.flags[i + w] & F_BLACK == 0 && self.nums[i + w] == num {
                    for yy in 0..h {
                        let j = yy * w + x;
                        if yy != y && yy != y + 1 && self.nums[j] == num && self.flags[j] & F_BLACK == 0 {
                            self.add(j, true);
                        }
                    }
                }
            }
        }
    }

    /// A white square with one way out has to keep it. Returns how many
    /// deductions that made.
    fn allblackbutone(&mut self) -> usize {
        let (w, h) = (self.w, self.h);
        let before = self.ops.len();

        for y in 0..h as i32 {
            'square: for x in 0..w as i32 {
                let i = y as usize * w + x as usize;
                if self.flags[i] & F_BLACK != 0 {
                    continue;
                }

                let mut free = None;
                for d in 0..4 {
                    let Some(j) = self.at(x + DXS[d], y + DYS[d]) else { continue };
                    if self.flags[j] & F_CIRCLE != 0 {
                        continue 'square;
                    }
                    if self.flags[j] & F_BLACK == 0 {
                        if free.is_some() {
                            continue 'square;
                        }
                        free = Some(j);
                    }
                }

                match free {
                    Some(j) => self.add(j, false),
                    None => {
                        // Shut in on every side.
                        self.impossible = true;
                        return 0;
                    }
                }
            }
        }
        self.ops.len() - before
    }

    /// What the four squares in a corner say, if any of them match.
    fn corner(&mut self, x: usize, y: usize, right: bool, down: bool) {
        let w = self.w;
        let step = |v: usize, forwards: bool, by: usize| if forwards { v + by } else { v - by };
        let mut is = [0usize; 4];
        let mut ns = [0u8; 4];
        for yy in 0..2 {
            for xx in 0..2 {
                is[yy * 2 + xx] = step(y, down, yy) * w + step(x, right, xx);
                ns[yy * 2 + xx] = self.nums[is[yy * 2 + xx]];
            }
        }

        if ns[0] == ns[1] && ns[0] == ns[2] && ns[0] == ns[3] {
            self.add(is[0], true);
            self.add(is[3], true);
        } else if ns[0] == ns[1] && ns[0] == ns[2] {
            self.add(is[0], true);
        } else if ns[1] == ns[2] && ns[1] == ns[3] {
            self.add(is[3], true);
        } else if ns[0] == ns[1] || ns[1] == ns[3] {
            self.add(is[2], false);
        } else if ns[0] == ns[2] || ns[2] == ns[3] {
            self.add(is[1], false);
        }
    }

    fn corners(&mut self) {
        let (w, h) = (self.w, self.h);
        self.corner(0, 0, true, true);
        self.corner(w - 1, 0, false, true);
        self.corner(w - 1, h - 1, false, false);
        self.corner(0, h - 1, true, false);
    }

    /// Given a pair the same in one line: if the square beside the first
    /// has its own twin diagonally beside the second, the two squares
    /// between the second and that twin are white.
    fn offsetpair_pair(&mut self, x1: i32, y1: i32, x2: i32, y2: i32) {
        let w = self.w;
        let (ox, oy) = if x1 == x2 { (1, 0) } else { (0, 1) };

        let (ax, ay) = (x1 + ox, y1 + oy);
        let an = self.nums[ay as usize * w + ax as usize];

        let dx = [x2 + ox + oy, x2 + ox - oy];
        let dy = [y2 + oy + ox, y2 + oy - ox];

        for d in 0..2 {
            let Some(j) = self.at(dx[d], dy[d]) else { continue };
            if (dx[d] != ax || dy[d] != ay) && self.nums[j] == an {
                self.add(y2 as usize * w + dx[d] as usize, false);
                self.add(dy[d] as usize * w + x2 as usize, false);
            }
        }
    }

    fn offsetpair(&mut self) {
        let (w, h) = (self.w as i32, self.h as i32);
        let wu = self.w;

        for x in 0..w - 1 {
            for y in 0..h {
                let n1 = self.nums[y as usize * wu + x as usize];
                for yy in y + 1..h {
                    if n1 == self.nums[yy as usize * wu + x as usize] {
                        self.offsetpair_pair(x, y, x, yy);
                        self.offsetpair_pair(x, yy, x, y);
                    }
                }
            }
        }
        for y in 0..h - 1 {
            for x in 0..w {
                let n1 = self.nums[y as usize * wu + x as usize];
                for xx in x + 1..w {
                    if n1 == self.nums[y as usize * wu + xx as usize] {
                        self.offsetpair_pair(x, y, xx, y);
                        self.offsetpair_pair(xx, y, x, y);
                    }
                }
            }
        }
    }

    /// Walks the white region from `root`, marking in `cut` each square
    /// without which the rest would not hold together. Returns how many
    /// squares the walk reached.
    fn walk(&mut self, root: usize) -> usize {
        let w = self.w;
        self.disc.fill(0);
        self.cut.fill(false);
        self.stack.clear();

        let mut time = 1u32;
        let mut root_children = 0;
        self.disc[root] = 1;
        self.low[root] = 1;
        self.stack.push((root as u32, 0));

        while let Some(top) = self.stack.last_mut() {
            let v = top.0 as usize;
            if top.1 < 4 {
                let d = top.1 as usize;
                top.1 += 1;
                let Some(u) = self.at((v % w) as i32 + DXS[d], (v / w) as i32 + DYS[d]) else { continue };
                if self.flags[u] & F_BLACK != 0 {
                    continue;
                }
                if self.disc[u] == 0 {
                    time += 1;
                    self.disc[u] = time;
                    self.low[u] = time;
                    self.parent[u] = v as u32;
                    self.stack.push((u as u32, 0));
                } else if v == root || u != self.parent[v] as usize {
                    self.low[v] = self.low[v].min(self.disc[u]);
                }
            } else {
                self.stack.pop();
                if v != root {
                    let p = self.parent[v] as usize;
                    self.low[p] = self.low[p].min(self.low[v]);
                    if p == root {
                        root_children += 1;
                    } else if self.low[v] >= self.disc[p] {
                        self.cut[p] = true;
                    }
                }
            }
        }
        self.cut[root] = root_children > 1;
        time as usize
    }

    /// Circles every undecided square diagonally next to a black one
    /// that would split the white region if it were black too. Returns
    /// how many deductions that made (the same square can be found from
    /// more than one side).
    fn removesplits(&mut self) -> usize {
        let (w, n) = (self.w, self.w * self.h);
        let before = self.ops.len();

        let nwhite = self.flags.iter().filter(|&&f| f & F_BLACK == 0).count();
        let Some(last) = self.flags.iter().rposition(|&f| f & F_BLACK == 0) else {
            self.impossible = true;
            return 0;
        };
        if self.walk(last) != nwhite {
            // In pieces already.
            self.impossible = true;
            return 0;
        }

        for i in 0..n {
            if self.flags[i] & F_BLACK == 0 {
                continue;
            }
            let (x, y) = ((i % w) as i32, (i / w) as i32);
            for (dx, dy) in [(-1, -1), (1, -1), (1, 1), (-1, 1)] {
                let Some(j) = self.at(x + dx, y + dy) else { continue };
                if self.flags[j] & (F_CIRCLE | F_BLACK) != 0 {
                    continue;
                }
                if nwhite == 1 {
                    // The last white square there is.
                    self.impossible = true;
                    self.add(j, false);
                } else if self.cut[j] {
                    self.add(j, false);
                }
            }
        }
        self.ops.len() - before
    }

    /// Circles every square whose number is the only one of its kind in
    /// both its row and its column. (That is no deduction a player could
    /// not make, but it makes a puzzle easy; the generator uses it to
    /// turn those down.)
    fn sneaky(&mut self) {
        let (w, h) = (self.w, self.h);
        let mut twin = vec![false; w * h];

        for y in 0..h {
            for x in 0..w {
                let i = y * w + x;
                for xx in x + 1..w {
                    if self.nums[i] == self.nums[y * w + xx] {
                        twin[i] = true;
                        twin[y * w + xx] = true;
                    }
                }
                for yy in y + 1..h {
                    if self.nums[i] == self.nums[yy * w + x] {
                        twin[i] = true;
                        twin[yy * w + x] = true;
                    }
                }
            }
        }
        for (i, &twin) in twin.iter().enumerate() {
            if !twin {
                self.add(i, false);
            }
        }
    }

    /// Solves as far as the difficulty allows. Returns 1 if that solved
    /// it, 0 if not, and -1 if it cannot be solved.
    fn solve_specific(&mut self, diff: i32, sneaky: bool) -> i32 {
        if sneaky {
            self.sneaky();
        }

        // What the numbers alone say.
        self.singlesep();
        self.doubles();
        self.corners();
        if diff >= DIFF_TRICKY {
            self.offsetpair();
        }

        // And what follows from the squares decided so far.
        loop {
            if !self.ops.is_empty() {
                self.ops_do();
            }
            if self.impossible {
                break;
            }

            if self.allblackbutone() > 0 {
                continue;
            }
            if self.impossible {
                break;
            }

            if diff >= DIFF_TRICKY {
                if self.removesplits() > 0 {
                    continue;
                }
                if self.impossible {
                    break;
                }
            }
            break;
        }

        if self.impossible {
            -1
        } else {
            check_complete(self.w, self.h, &self.nums, &mut self.flags, false, true) as i32
        }
    }
}

// ---- Generator ----

/// Whether the numbers in `state` make a puzzle of the right difficulty:
/// one the solver can do at that level, and not at the one below even
/// with a head start.
fn new_game_is_good(diff: i32, state: &Solver, tosolve: &mut Solver) -> bool {
    let reset = |tosolve: &mut Solver| {
        tosolve.nums.copy_from_slice(&state.nums);
        tosolve.flags.fill(0);
        tosolve.impossible = false;
        tosolve.ops.clear();
    };

    reset(tosolve);
    let sret = tosolve.solve_specific(diff, false);
    let mut sret_easy = 0;
    if diff > DIFF_EASY {
        reset(tosolve);
        sret_easy = tosolve.solve_specific(diff - 1, true);
    }

    sret > 0 && sret_easy <= 0
}

/// A number to go under the black square `i`: at random, one that is
/// already once in both its row and its column if there is one, and
/// otherwise one that is in either.
fn best_black_col(
    w: usize,
    o: usize,
    rs: &mut RandomState,
    scratch: &mut [i32],
    i: usize,
    rownums: &mut [i32],
    colnums: &mut [i32],
) -> u8 {
    let (x, y) = (i % w, i / w);

    for (j, s) in scratch[..o].iter_mut().enumerate() {
        *s = j as i32;
    }
    rs.shuffle(&mut scratch[..o]);

    let pick = scratch[..o]
        .iter()
        .map(|&j| j as usize)
        .find(|&j| rownums[y * o + j] == 1 && colnums[x * o + j] == 1)
        .or_else(|| {
            scratch[..o]
                .iter()
                .map(|&j| j as usize)
                .find(|&j| rownums[y * o + j] != 0 || colnums[x * o + j] != 0)
        });
    let j = pick.expect("unable to place number under black cell.");

    rownums[y * o + j] += 1;
    colnums[x * o + j] += 1;
    j as u8 + 1
}

pub struct Singles;

impl Game for Singles {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Singles";
    const WINHELP_TOPIC: &'static CStr = c"games.singles";
    const HTMLHELP_TOPIC: &'static CStr = c"singles";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_PREFS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[0].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{} {}", p.w, p.h, DIFF_NAMES[p.diff as usize]), p.clone()))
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

        if let Some(rest) = p.strip_prefix(b"d") {
            // A letter that is none of ours is a difficulty there is not.
            params.diff = DIFF_MAX;
            if let Some(&c) = rest.first() {
                if let Some(i) = DIFF_CHARS.iter().position(|&d| d == c) {
                    params.diff = i as i32;
                }
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut buf = format!("{}x{}", params.w, params.h);
        if full {
            buf.push('d');
            // (For a difficulty there is not, the C finds the end of its
            // string of letters, and so writes the bare `d` as well.)
            if let Some(&c) = usize::try_from(params.diff).ok().and_then(|d| DIFF_CHARS.get(d)) {
                buf.push(c as char);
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
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), diff: cfg.choice(2) }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must be at least two");
        }
        if params.w > MAX_SIZE || params.h > MAX_SIZE {
            return Some(c"Puzzle is too large");
        }
        if full && (params.diff < 0 || params.diff >= DIFF_MAX) {
            return Some(c"Unknown difficulty rating");
        }
        None
    }

    /// 1. Make a Latin rectangle, so that nothing is twice in a line.
    /// 2. Blacken squares at random, each time working out which squares
    ///    then have to stay white, until every square is one or the
    ///    other.
    /// 3. Put under each black square a number that is in its row or
    ///    column already.
    /// 4. See whether that is a puzzle of the difficulty asked for; if
    ///    not, try other numbers, and after enough of that, start again.
    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w as usize, params.h as usize);
        let (n, o) = (w * h, w.max(h));

        // There is nothing tricky to be had on so little.
        let diff = if w < 4 || h < 4 { DIFF_EASY } else { params.diff };

        let mut state = Solver::new(w, h);
        let mut tosolve = Solver::new(w, h);
        let mut scratch = vec![0i32; n];
        let mut rownums = vec![0i32; h * o];
        let mut colnums = vec![0i32; w * o];

        'generate: loop {
            state.ops.clear();
            state.impossible = false;
            state.flags.fill(0);

            state.nums = latin_generate_rect(w, h, rs);

            for (i, s) in scratch.iter_mut().enumerate() {
                *s = i as i32;
            }
            rs.shuffle(&mut scratch);

            for &i in &scratch {
                let i = i as usize;
                if state.flags[i] & (F_CIRCLE | F_BLACK) != 0 {
                    continue;
                }

                state.add(i, true);
                state.ops_do();
                state.allblackbutone();
                state.ops_do();
                state.removesplits();
                state.ops_do();
                if state.impossible {
                    continue 'generate;
                }
            }

            // How many times each number is in each row and column,
            // counting white squares only.
            rownums.fill(0);
            colnums.fill(0);
            for i in 0..n {
                if state.flags[i] & F_BLACK == 0 {
                    let j = state.nums[i] as usize - 1;
                    rownums[(i / w) * o + j] += 1;
                    colnums[(i % w) * o + j] += 1;
                }
            }

            // (The counts carry on from one try to the next, as in the C.)
            for _ in 0..=MAXTRIES {
                for i in 0..n {
                    if state.flags[i] & F_BLACK != 0 {
                        state.nums[i] = best_black_col(w, o, rs, &mut scratch, i, &mut rownums, &mut colnums);
                    }
                }
                if new_game_is_good(diff, &state, &mut tosolve) {
                    break 'generate;
                }
            }
        }

        NewDesc { desc: state.nums.iter().map(|&num| n2c(num)).collect(), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        unpick_desc(params, desc).err()
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let nums = unpick_desc(params, desc).expect("new_game failed to unpick");
        State {
            w: params.w,
            h: params.h,
            flags: vec![0; nums.len()],
            nums: nums.into(),
            completed: false,
            used_solve: false,
        }
    }

    fn solve(orig: &State, curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let (w, h) = (curr.w as usize, curr.h as usize);

        // From where the player has got to if that works, and from the
        // start if not.
        for from in [curr, orig] {
            let mut solved = Solver::of(w, h, &from.nums, &from.flags);
            if solved.solve_specific(DIFF_ANY, false) > 0 {
                return Ok(state_diff(w, h, &curr.flags, &solved.flags, true));
            }
        }
        Err(c"Unable to solve puzzle.")
    }

    fn text_format(state: &State) -> String {
        let w = state.w as usize;
        let mut ret = String::with_capacity(4 * state.nums.len());

        for (nums, flags) in state.nums.chunks(w).zip(state.flags.chunks(w)) {
            for (x, (&num, &f)) in nums.iter().zip(flags).enumerate() {
                if x > 0 {
                    ret.push(' ');
                }
                ret.push(if f & F_BLACK != 0 { '*' } else { n2c(num) });
            }
            ret.push('\n');
            for (x, &f) in flags.iter().enumerate() {
                if x > 0 {
                    ret.push(' ');
                }
                ret.push(if f & F_CIRCLE != 0 { '~' } else { ' ' });
            }
            ret.push('\n');
        }
        ret
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Boolean {
            name: c"Show numbers on black squares",
            kw: Some(c"show-black-nums"),
            value: ui.show_black_nums,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.show_black_nums = cfg.boolean(PREF_SHOW_BLACK_NUMS);
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            cx: 0,
            cy: 0,
            // SAFETY: reads an environment variable.
            cshow: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 },
            show_black_nums: false,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cshow = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        let just_completed = old.is_some_and(|old| !old.completed) && new.completed;
        if just_completed {
            ui.cshow = false;
        }
        just_completed && !new.used_solve
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) && ui.cshow {
            let f = state.flags[(ui.cy * state.w + ui.cx) as usize];
            if f & F_BLACK != 0 {
                return c"Restore";
            }
            if f & F_CIRCLE != 0 {
                return c"Remove";
            }
            return if button == ffi::CURSOR_SELECT { c"Black" } else { c"Circle" };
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
        #[derive(PartialEq)]
        enum Action {
            None,
            ToggleBlack,
            ToggleCircle,
            Ui,
        }
        let mut action = Action::None;
        let (x, y);

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            return move_cursor(button, &mut ui.cx, &mut ui.cy, state.w, state.h, true, Some(&mut ui.cshow));
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            x = ui.cx;
            y = ui.cy;
            ui.cshow = true;
            action = if button == ffi::CURSOR_SELECT { Action::ToggleBlack } else { Action::ToggleCircle };
        } else if (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&button) {
            let Some(ds) = ds.filter(|ds| ds.tilesize > 0) else {
                return Move::Unused;
            };
            x = ds.square_at(mx);
            y = ds.square_at(my);

            if ui.cshow {
                ui.cshow = false;
                action = Action::Ui;
            }
            if x < 0 || x >= state.w || y < 0 || y >= state.h {
                // A press off the grid shows or hides the numbers under
                // the black squares.
                ui.show_black_nums = !ui.show_black_nums;
                action = Action::Ui;
            } else if button == ffi::LEFT_BUTTON {
                action = Action::ToggleBlack;
            } else if button == ffi::RIGHT_BUTTON {
                action = Action::ToggleCircle;
            }
        } else {
            return Move::Unused;
        }

        match action {
            Action::Ui => Move::UiUpdate,
            Action::None => Move::Unused,
            _ => {
                let black = action == Action::ToggleBlack;
                let f = state.flags[(y * state.w + x) as usize];
                let c = if f & F_BLACK != 0 {
                    if black {
                        'C'
                    } else {
                        'E'
                    }
                } else if f & F_CIRCLE != 0 {
                    if black {
                        'E'
                    } else {
                        'B'
                    }
                } else if black {
                    'B'
                } else {
                    'C'
                };
                Move::Make(format!("{c}{x},{y}"))
            }
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let mut p = mv;

        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            match c {
                b'B' | b'C' | b'E' => {
                    let (x, rest) = scan_int(p)?;
                    let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                    if x < 0 || x >= state.w || y < 0 || y >= state.h {
                        return None;
                    }
                    let i = (y * state.w + x) as usize;
                    ret.flags[i] &= !(F_CIRCLE | F_BLACK);
                    match c {
                        b'B' => ret.flags[i] |= F_BLACK,
                        b'C' => ret.flags[i] |= F_CIRCLE,
                        _ => (),
                    }
                    p = rest;
                }
                b'S' => ret.used_solve = true,
                _ => return None,
            }

            match p.split_first() {
                Some((b';', rest)) => p = rest,
                Some(_) => return None,
                None => (),
            }
        }

        if check_complete(state.w as usize, state.h as usize, &ret.nums, &mut ret.flags, true, false) {
            ret.completed = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 2;
        (tilesize * params.w + 2 * border, tilesize * params.h + 2 * border)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];

        fe.mkhighlight_raw(&mut ret, COL_BACKGROUND, -1, COL_LOWLIGHT);

        for i in 0..3 {
            ret[COL_BLACK as usize * 3 + i] = 0.0;
            ret[COL_BLACKNUM as usize * 3 + i] = 0.4;
            ret[COL_WHITE as usize * 3 + i] = 1.0;
            ret[COL_GRID as usize * 3 + i] = ret[COL_LOWLIGHT as usize * 3 + i];
            ret[COL_UNUSED1 as usize * 3 + i] = 0.0;
        }
        ret[COL_CURSOR as usize * 3..][..3].copy_from_slice(&[0.2, 0.8, 0.0]);
        ret[COL_ERROR as usize * 3..][..3].copy_from_slice(&[1.0, 0.0, 0.0]);

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState { tilesize: 0, started: false, flags: vec![0; state.nums.len()] }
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
        let ts = ds.tilesize;
        let flash = (flash_time * 5.0 / FLASH_TIME) as i32 % 2 != 0;

        if !ds.started {
            let wsz = ts * state.w + 2 * ds.border();
            let hsz = ts * state.h + 2 * ds.border();
            dr.rect_outline(ds.coord(0) - 1, ds.coord(0) - 1, ts * state.w + 2, ts * state.h + 2, COL_GRID);
            dr.update(0, 0, wsz, hsz);
        }

        for x in 0..state.w {
            for y in 0..state.h {
                let i = (y * state.w + x) as usize;
                let sf = state.flags[i];
                let mut f = 0;

                if flash {
                    f |= DS_FLASH;
                }
                if ui.cshow && x == ui.cx && y == ui.cy {
                    f |= DS_CURSOR;
                }
                if sf & F_BLACK != 0 {
                    f |= DS_BLACK;
                    if ui.show_black_nums {
                        f |= DS_BLACK_NUM;
                    }
                }
                if sf & F_CIRCLE != 0 {
                    f |= DS_CIRCLE;
                }
                if sf & F_ERROR != 0 {
                    f |= DS_ERROR;
                }

                if !ds.started || ds.flags[i] != f {
                    tile_redraw(dr, ds, ds.coord(x), ds.coord(y), state.nums[i], f);
                    ds.flags[i] = f;
                }
            }
        }
        ds.started = true;
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !new.used_solve {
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
        ui.cshow.then(|| (ds.coord(ui.cx), ds.coord(ui.cy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

fn tile_redraw(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, num: u8, f: u8) {
    let ts = ds.tilesize;
    let (bg, tcol, dnum) = if f & DS_BLACK != 0 {
        (if f & DS_ERROR != 0 { COL_ERROR } else { COL_BLACK }, COL_BLACKNUM, f & DS_BLACK_NUM != 0)
    } else {
        (
            if f & DS_FLASH != 0 { COL_LOWLIGHT } else { COL_BACKGROUND },
            if f & DS_ERROR != 0 { COL_ERROR } else { COL_BLACK },
            true,
        )
    };

    let (cx, cy) = (x + ts / 2, y + ts / 2);

    dr.rect(x, y, ts, ts, bg);
    dr.rect_outline(x, y, ts, ts, COL_GRID);

    if f & DS_CIRCLE != 0 {
        dr.circle(cx, cy, ds.crad(), tcol, tcol);
        dr.circle(cx, cy, ds.crad() - 1, bg, tcol);
    }

    if dnum {
        let buf = format!("{num}");
        let tsz = if buf.len() == 1 { ds.textsz() } else { (ds.crad() * 2 - 1) / buf.len() as i32 };
        dr.label(cx, cy, ffi::FONT_VARIABLE, tsz, ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE, tcol, &buf);
    }

    if f & DS_CURSOR != 0 {
        dr.rect_corners(cx, cy, ds.textsz() / 2, COL_CURSOR);
    }

    dr.update(x, y, ts, ts);
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, phrase};
    let (w, h) = (state.w, state.h);
    board.grid(h, w);
    for y in 0..h {
        for x in 0..w {
            let sq = (y * w + x) as usize;
            let f = state.flags[sq];
            let (black, circle) = (f & F_BLACK != 0, f & F_CIRCLE != 0);
            let text = phrase(&[
                &format!("{}", state.nums[sq]),
                if black { "black" } else { "" },
                if circle { "circled" } else { "" },
                if f & F_ERROR != 0 { "conflict" } else { "" },
            ]);
            let item = board.square(y, x, (ds.coord(x), ds.coord(y)), ds.tilesize, text);
            // The left button goes from plain to black to circled and
            // back to plain; the right button goes the other way round.
            let left = click(item.middle(), ffi::LEFT_BUTTON).to_vec();
            let right = click(item.middle(), ffi::RIGHT_BUTTON).to_vec();
            match (black, circle) {
                (true, _) => item.action("Mark as circled", left).action("Unmark", right),
                (_, true) => item.action("Mark as black", right).action("Unmark", left),
                _ => item.action("Mark as black", left).action("Mark as circled", right),
            };
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Singles", State, DrawState, Ui, describe);

crate::export_game!(singles, Singles);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_singles: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_singles) }
    }

    fn params(text: &str) -> Params {
        let mut p = Singles::default_params();
        Singles::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Singles::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Singles::new_desc(&p, &mut rs, false);
        assert_eq!(Singles::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
        (make(c()), make(&singles))
    }

    /// A game from rows of numbers, written as a description has them.
    fn game_of(rows: &[&str]) -> State {
        let p = Params { w: rows[0].len() as i32, h: rows.len() as i32, diff: DIFF_EASY };
        let desc = rows.concat();
        assert_eq!(Singles::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Singles::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Singles::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("{mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            Move::Unused => panic!("unused"),
            Move::NoEffect => panic!("no effect"),
            Move::UiUpdate => panic!("only the display changed"),
        }
    }

    /// A solver on rows of numbers; in `marks`, `#` is black and `o` a
    /// circle.
    fn solver_of(rows: &[&str], marks: &[&str]) -> Solver {
        let (w, h) = (rows[0].len(), rows.len());
        let mut s = Solver::new(w, h);
        for (to, c) in s.nums.iter_mut().zip(rows.iter().flat_map(|r| r.bytes())) {
            *to = c2n(c) as u8;
        }
        for (to, c) in s.flags.iter_mut().zip(marks.iter().flat_map(|r| r.bytes())) {
            *to = match c {
                b'#' => F_BLACK,
                b'o' => F_CIRCLE,
                _ => 0,
            };
        }
        s
    }

    fn marks_of(w: usize, flags: &[u8]) -> Vec<String> {
        flags
            .chunks(w)
            .map(|row| {
                row.iter()
                    .map(|&f| match f & (F_BLACK | F_CIRCLE | F_ERROR) {
                        0 => '.',
                        F_BLACK => '#',
                        F_CIRCLE => 'o',
                        f if f == F_BLACK | F_ERROR => 'X',
                        f if f == F_CIRCLE | F_ERROR => '@',
                        F_ERROR => '!',
                        _ => '?',
                    })
                    .collect()
            })
            .collect()
    }

    /// The deductions waiting, as `B` or `C` and the square.
    fn waiting(s: &Solver) -> Vec<String> {
        s.ops
            .iter()
            .map(|op| {
                let at = op.at as usize;
                format!("{}{},{}", if op.black { 'B' } else { 'C' }, at % s.w, at / s.w)
            })
            .collect()
    }

    // ---- Against the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [
            None,
            Some("5x5dk"),
            Some("6x6de"),
            Some("6x6dk"),
            Some("8x8de"),
            Some("8x8dk"),
            Some("10x10de"),
            Some("10x10dk"),
            Some("12x12de"),
            Some("12x12dk"),
        ] {
            for seed in 0..4 {
                compare(c(), &singles, p, &format!("seed{seed}"), seed, 250, "");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in [
            "2x2de", "2x2dk", "3x3dk", "2x7de", "7x2dk", "3x12de", "4x9dk", "15x11dk", "14x14de", "18x18dk",
            "25x9dk", "24x24dk",
        ] {
            for seed in 0..3 {
                compare(c(), &singles, Some(p), &format!("other{seed}"), seed, 200, "");
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("2x2de", 10),
            ("3x5dk", 10),
            ("5x5de", 20),
            ("5x5dk", 20),
            ("8x8dk", 10),
            ("12x12de", 6),
            ("12x12dk", 6),
            ("9x14dk", 6),
            ("20x20dk", 4),
            ("30x30dk", 2),
            ("40x40dk", 1),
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
            "5x5de",
            "5",
            "5x7",
            "1x5",
            "5x1",
            "0x0",
            "2x2",
            "61x61",
            "62x62",
            "61x62",
            "62x61",
            "63x5",
            "5x5dx",
            "5x5d",
            "5x5dk",
            "-5x5",
            "5x-5",
            "x5",
            "1000000x1000000",
        ] {
            for full in [false, true] {
                let ours =
                    Singles::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let descs: [&[u8]; 14] = [
            b"123423413412",
            b"444444444444",
            b"12342341341",
            b"1234234134123",
            b"",
            b"123423413410",
            b"123423413415",
            b"12342341341a",
            b"12342341341A",
            b"12342341341 ",
            b"12342341341-",
            b"12342341341\xe9",
            b"1234 2341 3412",
            b"111111111111",
        ];
        for desc in descs {
            let ours = Singles::validate_desc(&params("4x3"), desc).map(|e| e.to_str().unwrap().to_string());
            assert_eq!(ours, c_validate_desc("4x3", desc), "{desc:?}");
        }
        // Letters, where the grid is big enough for them.
        for desc in [&b"aZ"[..], b"az", b"9z", b"A1", b"B1", b"[1", b"Z["] {
            let desc = [desc, &[b'1'; 36 * 2 - 2]].concat();
            let ours =
                Singles::validate_desc(&params("36x2"), &desc).map(|e| e.to_str().unwrap().to_string());
            assert_eq!(ours, c_validate_desc("36x2", &desc), "{desc:?}");
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        let cases = [
            // Nothing to do: any move finishes it.
            ("3x3", "123231312"),
            // Nothing that can be done.
            ("3x3", "111111111"),
            ("2x2", "1111"),
            ("2x2", "1212"),
            ("2x2", "1221"),
            ("2x2", "1122"),
            // One black square needed, in a corner and in the middle.
            ("3x3", "223231312"),
            ("3x3", "123221312"),
            // More than the solver's first pass can do.
            ("4x4", "1234214334124321"),
            ("5x5", "1234523451345124512351234"),
            ("5x5", "1134523351345524512351134"),
            ("4x6", "123423413412412312342341"),
            ("6x4", "123456234561345612456123"),
            ("6x4", "113456234461345612456623"),
        ];
        for (p, desc) in cases {
            for script in 0..3 {
                let (mut theirs, mut ours) = sessions_with_desc(p, desc);
                theirs.run(script, 200, "");
                ours.run(script, 200, "");
                theirs.solve();
                ours.solve();
                theirs.run(script + 10, 40, "");
                ours.run(script + 10, 40, "");
                assert_same(&format!("{p}:{desc} script {script}"), &theirs.transcript(), &ours.transcript());
                assert_eq!(theirs.status(), ours.status(), "{p}:{desc}");
            }
        }
    }

    // ---- The walk against the C's way of finding splits ----

    /// The C's `solve_hassinglewhiteregion`: whether the white squares
    /// are in one piece, or `None` if there are none.
    fn plain_single_region(w: usize, h: usize, flags: &[u8]) -> Option<bool> {
        let nwhite = flags.iter().filter(|&&f| f & F_BLACK == 0).count();
        let last = flags.iter().rposition(|&f| f & F_BLACK == 0)?;
        let mut seen = vec![false; w * h];
        let mut queue = vec![last];
        seen[last] = true;
        let mut next = 0;
        while next < queue.len() {
            let i = queue[next];
            next += 1;
            for d in 0..4 {
                let (x, y) = ((i % w) as i32 + DXS[d], (i / w) as i32 + DYS[d]);
                if x < 0 || x >= w as i32 || y < 0 || y >= h as i32 {
                    continue;
                }
                let j = y as usize * w + x as usize;
                if flags[j] & F_BLACK == 0 && !seen[j] {
                    seen[j] = true;
                    queue.push(j);
                }
            }
        }
        Some(queue.len() == nwhite)
    }

    /// The C's `solve_removesplits`: the squares it would circle, in
    /// order, and whether it found the grid impossible.
    fn plain_removesplits(w: usize, h: usize, flags: &[u8]) -> (Vec<usize>, bool) {
        let mut flags = flags.to_vec();
        let mut found = Vec::new();
        let mut impossible = false;

        if plain_single_region(w, h, &flags) != Some(true) {
            return (found, true);
        }
        for i in 0..w * h {
            if flags[i] & F_BLACK == 0 {
                continue;
            }
            let (x, y) = ((i % w) as i32, (i / w) as i32);
            for (dx, dy) in [(-1, -1), (1, -1), (1, 1), (-1, 1)] {
                let (x, y) = (x + dx, y + dy);
                if x < 0 || x >= w as i32 || y < 0 || y >= h as i32 {
                    continue;
                }
                let j = y as usize * w + x as usize;
                if flags[j] & (F_CIRCLE | F_BLACK) != 0 {
                    continue;
                }
                flags[j] |= F_BLACK;
                let single = plain_single_region(w, h, &flags);
                flags[j] &= !F_BLACK;
                if single.is_none() {
                    impossible = true;
                }
                if single != Some(true) {
                    found.push(j);
                }
            }
        }
        (found, impossible)
    }

    fn assert_splits_match(s: &mut Solver, what: &str) {
        let (found, impossible) = plain_removesplits(s.w, s.h, &s.flags);
        s.ops.clear();
        s.impossible = false;
        let count = s.removesplits();
        let ours: Vec<usize> = s.ops.iter().map(|op| op.at as usize).collect();
        let grid = marks_of(s.w, &s.flags);
        assert_eq!(ours, found, "{what} {grid:?}");
        assert_eq!(count, found.len(), "{what} {grid:?}");
        assert_eq!(s.impossible, impossible, "{what} {grid:?}");
        assert!(s.ops.iter().all(|op| !op.black));
    }

    #[test]
    fn splits_match_the_plain_method_on_random_grids() {
        let mut rs = RandomState::new(b"splits");
        for (w, h) in [(2, 2), (3, 3), (2, 6), (5, 5), (7, 4), (8, 8), (12, 9)] {
            for round in 0..150 {
                let mut s = Solver::new(w, h);
                // From nearly no black squares to mostly black.
                let density = 2 + rs.upto(9) as u32;
                for f in s.flags.iter_mut() {
                    *f = match rs.upto(density as _) {
                        0 => F_BLACK,
                        1 => F_CIRCLE,
                        _ => 0,
                    };
                }
                assert_splits_match(&mut s, &format!("{w}x{h} round {round}"));
            }
        }
    }

    #[test]
    fn splits_match_the_plain_method_as_a_grid_fills() {
        // As the generator goes: one more black square at a time, none
        // of them touching, for as long as the grid holds together.
        let mut rs = RandomState::new(b"filling");
        for (w, h) in [(6, 6), (10, 7), (15, 15)] {
            for round in 0..10 {
                let mut s = Solver::new(w, h);
                let mut order: Vec<usize> = (0..w * h).collect();
                rs.shuffle(&mut order);
                for &i in &order {
                    let (x, y) = ((i % w) as i32, (i / w) as i32);
                    let touching = (0..4)
                        .any(|d| s.at(x + DXS[d], y + DYS[d]).is_some_and(|j| s.flags[j] & F_BLACK != 0));
                    if touching {
                        continue;
                    }
                    s.flags[i] |= F_BLACK;
                    if plain_single_region(w, h, &s.flags) != Some(true) {
                        s.flags[i] &= !F_BLACK;
                        continue;
                    }
                    assert_splits_match(&mut s, &format!("{w}x{h} round {round}"));
                }
            }
        }
    }

    #[test]
    fn splits_at_the_edges_of_what_can_be() {
        // One white square: blackening it leaves nothing.
        let mut s = solver_of(&["12", "21"], &["#.", "##"]);
        assert_splits_match(&mut s, "one white");
        assert!(s.impossible);
        let mut s = solver_of(&["12", "21"], &["#.", ".#"]);
        assert_splits_match(&mut s, "two apart");
        assert!(s.impossible);
        // None at all.
        let mut s = solver_of(&["12", "21"], &["##", "##"]);
        assert_splits_match(&mut s, "no white");
        assert!(s.impossible && s.ops.is_empty());
        // No black squares: nothing to look beside.
        let mut s = solver_of(&["123", "231", "312"], &["...", "...", "..."]);
        assert_splits_match(&mut s, "all white");
        assert!(!s.impossible && s.ops.is_empty());
    }

    #[test]
    fn a_square_holding_the_region_together_is_circled() {
        // Black at the middle of the top: the squares under each corner
        // are those corners' only way out.
        let mut s = solver_of(&["123", "231", "312"], &[".#.", "...", "..."]);
        assert_eq!(s.removesplits(), 2);
        assert_eq!(waiting(&s), ["C2,1", "C0,1"]);
        // Black in the middle of a wider grid: there is a way round
        // every square beside it.
        let mut s = solver_of(&["12345", "23451", "34512"], &[".....", "..#..", "....."]);
        assert_eq!(s.removesplits(), 0);
        // Two black squares facing each other: both squares between
        // their sides hold the halves together, and each is found once
        // from either black square.
        let mut s = solver_of(&["1234", "2341", "3412"], &[".#..", "....", ".#.."]);
        s.removesplits();
        assert_eq!(waiting(&s), ["C2,1", "C0,1", "C0,1", "C2,1"]);
        assert!(!s.impossible);

        // A circled square is not looked at again.
        let mut s = solver_of(&["1234", "2341", "3412"], &[".#..", "o.o.", ".#.."]);
        assert_eq!(s.removesplits(), 0);
    }

    // ---- The solver's parts ----

    #[test]
    fn between_two_the_same_is_white() {
        let mut s = solver_of(&["121", "232", "123"], &["...", "...", "..."]);
        s.singlesep();
        // Column by column: across the top row and down the first
        // column, across the middle row, and down the middle column.
        assert_eq!(waiting(&s), ["C1,0", "C0,1", "C1,1", "C1,1"]);

        // One already circled is left alone.
        let mut s = solver_of(&["121", "232", "123"], &[".o.", "...", "..."]);
        s.singlesep();
        assert_eq!(waiting(&s), ["C0,1", "C1,1", "C1,1"]);
    }

    #[test]
    fn a_pair_blackens_the_rest_of_its_line() {
        let mut s = solver_of(&["11213", "24351", "35124"], &[".....", ".....", "....."]);
        s.doubles();
        assert_eq!(waiting(&s), ["B3,0"]);

        // Down a column, and a black one of the pair is no pair.
        let mut s = solver_of(&["12", "13", "24", "15"], &["..", "..", "..", ".."]);
        s.doubles();
        assert_eq!(waiting(&s), ["B0,3"]);
        let mut s = solver_of(&["12", "13", "24", "15"], &["#.", "..", "..", ".."]);
        s.doubles();
        assert!(s.ops.is_empty());
    }

    #[test]
    fn corners_say_what_they_can() {
        let top_left = |rows: &[&str]| {
            let mut s = solver_of(rows, &["...", "...", "..."]);
            s.corner(0, 0, true, true);
            waiting(&s)
        };
        // All four the same: the corner and the one diagonally in.
        assert_eq!(top_left(&["115", "116", "789"]), ["B0,0", "B1,1"]);
        // Three round the corner.
        assert_eq!(top_left(&["115", "126", "789"]), ["B0,0"]);
        // Three round the inside.
        assert_eq!(top_left(&["215", "116", "789"]), ["B1,1"]);
        // Two along the top, or down the far side: the one below the
        // corner is white.
        assert_eq!(top_left(&["115", "236", "789"]), ["C0,1"]);
        assert_eq!(top_left(&["215", "316", "789"]), ["C0,1"]);
        // Two down the side, or along the bottom: the one beside it.
        assert_eq!(top_left(&["125", "136", "789"]), ["C1,0"]);
        assert_eq!(top_left(&["125", "336", "789"]), ["C1,0"]);
        // Nothing the same.
        assert!(top_left(&["125", "346", "789"]).is_empty());

        // And each corner looks inwards.
        let mut s = solver_of(&["1211", "3456", "7689", "1232"], &["....", "....", "....", "...."]);
        s.corners();
        assert_eq!(waiting(&s), ["C3,1"]);
        let mut s = solver_of(&["1234", "5678", "9ab1", "33c1"], &["....", "....", "....", "...."]);
        s.corners();
        assert_eq!(waiting(&s), ["C2,3", "C0,2"]);
    }

    #[test]
    fn offset_pairs_circle_the_squares_between() {
        // 1 at (0,0) and (0,2); beside the first, 2 at (1,0), and its
        // twin diagonally from the second at (1,3)... which is the same
        // column as (1,0) offset by one from (0,2).
        let mut s = solver_of(&["12", "34", "15", "62"], &["..", "..", "..", ".."]);
        s.offsetpair();
        assert_eq!(waiting(&s), ["C1,2", "C0,3"]);

        // Nothing without the second pair.
        let mut s = solver_of(&["12", "34", "15", "67"], &["..", "..", "..", ".."]);
        s.offsetpair();
        assert!(s.ops.is_empty());
    }

    #[test]
    fn a_black_square_circles_its_neighbours() {
        let mut s = solver_of(&["123", "231", "312"], &["...", "...", "..."]);
        s.add(4, true);
        assert_eq!(s.ops_do(), 5);
        assert_eq!(marks_of(3, &s.flags), [".o.", "o#o", ".o."]);
        assert!(!s.impossible && s.ops.is_empty());
    }

    #[test]
    fn a_circle_blackens_its_number_in_line() {
        let mut s = solver_of(&["1213", "2341", "1432", "4124"], &["....", "....", "....", "...."]);
        s.add(0, false);
        // (2,0) and (0,2) go black, their neighbours are circled, and
        // so it goes on.
        s.ops_do();
        let m = marks_of(4, &s.flags);
        assert_eq!(&m[0], "oo#o");
        assert_eq!(&m[2][..1], "#");
        assert!(!s.impossible);
    }

    #[test]
    fn contradictions_are_noticed() {
        // Two the same side by side with a third between two others:
        // circling the middle blackens both ends... which is fine; but
        // circling two the same in a row is not.
        let mut s = solver_of(&["223", "231", "312"], &["o..", "...", "..."]);
        s.add(1, false);
        s.ops_do();
        assert!(s.impossible);

        // Blackening beside a black square.
        let mut s = solver_of(&["123", "231", "312"], &["#..", "...", "..."]);
        s.add(1, true);
        s.ops_do();
        assert!(s.impossible);

        // Blackening a circle, and circling a black square.
        let mut s = solver_of(&["123", "231", "312"], &["o..", "...", "..."]);
        s.add(0, true);
        assert_eq!(s.ops_do(), 0);
        assert!(s.impossible);
        let mut s = solver_of(&["123", "231", "312"], &["#..", "...", "..."]);
        s.add(0, false);
        assert_eq!(s.ops_do(), 0);
        assert!(s.impossible);
    }

    #[test]
    fn the_only_way_out_is_kept() {
        // The corner has one neighbour black: the other is its way out.
        let mut s = solver_of(&["123", "231", "312"], &[".#.", "...", "..."]);
        assert_eq!(s.allblackbutone(), 2);
        assert_eq!(waiting(&s), ["C0,1", "C2,1"]);

        // With a circled neighbour there is nothing to add.
        let mut s = solver_of(&["123", "231", "312"], &[".#.", "o.o", "..."]);
        assert_eq!(s.allblackbutone(), 0);
        assert!(!s.impossible);

        // Shut in altogether.
        let mut s = solver_of(&["123", "231", "312"], &[".#.", "#..", "..."]);
        assert_eq!(s.allblackbutone(), 0);
        assert!(s.impossible);
    }

    #[test]
    fn sneaky_circles_numbers_with_no_twin() {
        let mut s = solver_of(&["112", "231", "312"], &["...", "...", "..."]);
        s.sneaky();
        // The 1s in the top row are twins, and so are the 1s in the
        // middle column and the 2s in the last.
        assert_eq!(waiting(&s), ["C0,1", "C1,1", "C2,1", "C0,2"]);
    }

    #[test]
    fn solver_tells_solved_from_stuck_from_impossible() {
        // A Latin square needs nothing black, but only the sneaky start
        // sees that.
        let mut s = solver_of(&["123", "231", "312"], &["...", "...", "..."]);
        assert_eq!(s.solve_specific(DIFF_ANY, false), 0);
        let mut s = solver_of(&["123", "231", "312"], &["...", "...", "..."]);
        assert_eq!(s.solve_specific(DIFF_EASY, true), 1);
        assert!(s.flags.iter().all(|&f| f == F_CIRCLE));

        // One black corner.
        let mut s = solver_of(&["223", "231", "312"], &["...", "...", "..."]);
        assert_eq!(s.solve_specific(DIFF_EASY, true), 1);
        assert_eq!(marks_of(3, &s.flags), ["#oo", "ooo", "ooo"]);

        // All the same: no answer.
        let mut s = solver_of(&["111", "111", "111"], &["...", "...", "..."]);
        assert_eq!(s.solve_specific(DIFF_ANY, false), -1);
    }

    // ---- The generator ----

    #[test]
    fn generated_puzzles_have_the_asked_difficulty() {
        for (p, diff) in
            [("6x6de", DIFF_EASY), ("6x6dk", DIFF_TRICKY), ("10x8dk", DIFF_TRICKY), ("9x9de", DIFF_EASY)]
        {
            for seed in 0..8 {
                let desc = rust_desc(p, &format!("diff{seed}"));
                let pp = params(p);
                let nums = unpick_desc(&pp, desc.as_bytes()).unwrap();
                let (w, h) = (pp.w as usize, pp.h as usize);
                let blank = vec![0u8; w * h];

                let mut s = Solver::of(w, h, &nums, &blank);
                assert_eq!(s.solve_specific(diff, false), 1, "{p} {desc}");
                // The answer is one: nothing twice in a line, no black
                // squares touching, the white in one piece.
                let mut flags = s.flags.clone();
                assert!(check_complete(w, h, &nums, &mut flags, true, true));
                assert!(flags.iter().all(|&f| f & F_ERROR == 0));
                assert!(flags.contains(&F_BLACK));

                if diff > DIFF_EASY {
                    let mut s = Solver::of(w, h, &nums, &blank);
                    assert_ne!(s.solve_specific(diff - 1, true), 1, "{p} {desc} is easy");
                }
            }
        }
    }

    #[test]
    fn small_grids_are_made_easy() {
        // There is no tricky puzzle on three rows; the C asks for an
        // easy one instead, and so the two descriptions are the same.
        for seed in 0..5 {
            let seed = format!("small{seed}");
            assert_eq!(rust_desc("3x8dk", &seed), rust_desc("3x8de", &seed));
            assert_eq!(rust_desc("9x2dk", &seed), rust_desc("9x2de", &seed));
        }
    }

    #[test]
    fn the_largest_grid_is_made_and_solved() {
        let p = params("61x61dk");
        let desc = rust_desc("61x61dk", "largest");
        assert_eq!(desc.len(), 61 * 61);
        // Every number has a character, up to Z for 61.
        assert!(desc.bytes().all(|c| c.is_ascii_alphanumeric() && c != b'0'));
        assert!(desc.contains('Z'));

        let state = Singles::new_game(&p, desc.as_bytes());
        let mv = Singles::solve(&state, &state, None).unwrap();
        let done = played(&state, &mv);
        assert!(done.completed && done.used_solve);
        assert!(done.flags.iter().all(|&f| f == F_BLACK || f == F_CIRCLE));
    }

    #[test]
    fn sixty_two_is_refused() {
        // There is no character for 62 (the C used to accept the size
        // and then write `[`).
        assert_eq!(Singles::validate_params(&params("61x61"), true), None);
        assert_eq!(Singles::validate_params(&params("62x61"), true), Some(c"Puzzle is too large"));
        assert_eq!(Singles::validate_params(&params("5x62"), true), Some(c"Puzzle is too large"));
        assert_eq!(n2c(61), 'Z');
    }

    // ---- Parameters and descriptions ----

    #[test]
    fn numbers_and_characters_round_trip() {
        for num in 1..=61u8 {
            assert_eq!(c2n(n2c(num) as u8), num as i32);
        }
        assert_eq!((n2c(9), n2c(10), n2c(35), n2c(36)), ('9', 'a', 'z', 'A'));
        assert_eq!(c2n(b'['), -1);
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h, diff) in
            [("5x5de", 5, 5, DIFF_EASY), ("7x12dk", 7, 12, DIFF_TRICKY), ("61x2de", 61, 2, DIFF_EASY)]
        {
            let p = params(text);
            assert_eq!(p, Params { w, h, diff });
            assert_eq!(Singles::encode_params(&p, true), text);
            assert_eq!(Singles::encode_params(&p, false), &text[..text.len() - 2]);
        }
        // One number is both; no difficulty keeps the one there was.
        assert_eq!(params("9"), Params { w: 9, h: 9, diff: DIFF_EASY });
        let mut p = params("9dk");
        Singles::decode_params(&mut p, b"4x6");
        assert_eq!(p, Params { w: 4, h: 6, diff: DIFF_TRICKY });
        // An unknown letter is no difficulty, and is written as none.
        let p = params("5x5dq");
        assert_eq!(p.diff, DIFF_MAX);
        assert_eq!(Singles::encode_params(&p, true), "5x5d");
        assert_eq!(Singles::validate_params(&p, true), Some(c"Unknown difficulty rating"));
        assert_eq!(Singles::validate_params(&p, false), None);
    }

    #[test]
    fn presets_are_valid() {
        let mut names = Vec::new();
        for i in 0.. {
            let Some((name, p)) = Singles::fetch_preset(i) else { break };
            assert_eq!(Singles::validate_params(&p, true), None, "{name}");
            names.push(name);
        }
        assert_eq!(names.len(), 10);
        assert_eq!(names[0], "5x5 Easy");
        assert_eq!(names[9], "12x12 Tricky");
        assert!(Singles::fetch_preset(-1).is_none());
        assert_eq!(Singles::default_params(), params("5x5de"));
    }

    #[test]
    fn config_round_trips() {
        let p = params("7x12dk");
        let cfg = Singles::configure(&p);
        assert_eq!(cfg.len(), 3);
        assert!(matches!(&cfg[0], ConfigItem::String { value, .. } if value == "7"));
        assert!(matches!(&cfg[1], ConfigItem::String { value, .. } if value == "12"));
        assert!(matches!(&cfg[2], ConfigItem::Choices { selected: 1, .. }));
    }

    #[test]
    fn descriptions_are_read_as_written() {
        let p = params("36x2");
        let desc = ["19azAZ", &"1".repeat(66)].concat();
        // Z is 61, which is too many for a grid of 36.
        assert_eq!(
            Singles::validate_desc(&p, desc.as_bytes()),
            Some(c"Invalid character in game description")
        );
        let desc = desc.replace('Z', "0");
        assert_eq!(
            Singles::validate_desc(&p, desc.as_bytes()),
            Some(c"Invalid character in game description")
        );
        let desc = desc.replace('0', "2");
        let state = Singles::new_game(&p, desc.as_bytes());
        assert_eq!(state.nums[..6], [1, 9, 10, 35, 36, 2]);
        assert_eq!((state.w, state.h), (36, 2));
        assert!(state.flags.iter().all(|&f| f == 0) && !state.completed && !state.used_solve);
        assert_eq!(
            Singles::validate_desc(&p, &desc.as_bytes()[1..]),
            Some(c"Game description is wrong length")
        );
    }

    // ---- Playing ----

    #[test]
    fn moves_mark_squares_and_finish_the_game() {
        let state = game_of(&["223", "231", "312"]);
        assert!(!state.completed);

        let circled = played(&state, "C1,0");
        assert_eq!(marks_of(3, &circled.flags), [".o.", "...", "..."]);
        assert!(!circled.completed);

        // Blackening the corner is all it takes: circles are not needed.
        let done = played(&circled, "B0,0");
        assert_eq!(marks_of(3, &done.flags), ["#o.", "...", "..."]);
        assert!(done.completed && !done.used_solve);

        // Once finished always finished, as in the C.
        let undone = played(&done, "E0,0");
        assert_eq!(marks_of(3, &undone.flags), [".o.", "...", "..."]);
        assert!(undone.completed);

        // Several at once, a mark replacing the one before.
        let many = played(&state, "B0,0;C0,0;B2,2;E1,0");
        assert_eq!(marks_of(3, &many.flags), ["o..", "...", "..#"]);
        // Nothing at all is a move too.
        assert!(!played(&state, "").completed);

        // And the solver's move says so.
        let solved = played(&state, "S;B0,0;C1,0");
        assert!(solved.completed && solved.used_solve);
        assert!(played(&state, "S").used_solve);
    }

    #[test]
    fn solve_gives_the_whole_answer() {
        let p = params("5x5de");
        let desc = rust_desc("5x5de", "solve");
        let state = Singles::new_game(&p, desc.as_bytes());
        let mv = Singles::solve(&state, &state, None).unwrap();
        // Every square, column by column.
        assert!(mv.starts_with("S;"));
        let squares: Vec<&str> = mv[2..].split_terminator(';').collect();
        let expected: Vec<String> = (0..25).map(|i| format!("{},{}", i / 5, i % 5)).collect();
        assert_eq!(squares.iter().map(|s| &s[1..]).collect::<Vec<_>>(), expected);
        assert!(squares.iter().all(|s| s.starts_with('B') || s.starts_with('C')));
        let done = played(&state, &mv);
        assert!(done.completed && done.used_solve);

        // From part of the way there, only what is left.
        let part = played(&state, &squares[..9].join(";"));
        assert!(!part.used_solve);
        assert_eq!(Singles::solve(&state, &part, None).unwrap(), format!("S;{};", squares[9..].join(";")));

        // From a wrong start, the same answer, undoing what is wrong.
        let black = squares.iter().find(|s| s.starts_with('B')).unwrap();
        let wrong = played(&state, &black.replace('B', "C"));
        let fixed = Singles::solve(&state, &wrong, None).unwrap();
        assert_eq!(fixed, mv);
        assert_eq!(played(&wrong, &fixed).flags, done.flags);

        // When there is no answer.
        let state = game_of(&["111", "111", "111"]);
        assert_eq!(Singles::solve(&state, &state, None), Err(c"Unable to solve puzzle."));
        // Nor is there one the solver can find where the numbers say
        // nothing: it does not guess.
        let state = game_of(&["123", "231", "312"]);
        assert_eq!(Singles::solve(&state, &state, None), Err(c"Unable to solve puzzle."));
    }

    #[test]
    fn bad_moves_are_refused() {
        let state = game_of(&["223", "231", "312"]);
        for mv in [
            "X0,0", "B3,0", "B0,3", "B-1,0", "B0,-1", "B0", "B0,", "B,0", "B0;0", "B0,0x", "B0,0;;",
            "B0,0;X", "SB0,0", "b0,0", "B0 ,0", "S;;", " B0,0",
        ] {
            assert!(Singles::execute_move(&state, mv.as_bytes()).is_none(), "{mv}");
        }
        // What `sscanf` lets through.
        for mv in ["B 0,0", "B0, 0", "B+0,+0", "B00,000", "B0,0;", "S;", "S;B0,0"] {
            assert!(Singles::execute_move(&state, mv.as_bytes()).is_some(), "{mv}");
        }
    }

    #[test]
    fn errors_are_found_and_flagged() {
        let state = game_of(&["1134", "2341", "3412", "4123"]);

        // Black squares side by side.
        let s = played(&state, "B0,0;B1,0;B3,3");
        assert_eq!(marks_of(4, &s.flags), ["XX..", "....", "....", "...#"]);

        // The same number circled twice in a row; one circle alone is
        // nothing wrong yet.
        let s = played(&state, "C0,0");
        assert_eq!(marks_of(4, &s.flags), ["o...", "....", "....", "...."]);
        let s = played(&s, "C1,0");
        assert_eq!(marks_of(4, &s.flags), ["@@..", "....", "....", "...."]);
        // And it clears when one goes.
        let s = played(&s, "E1,0");
        assert_eq!(marks_of(4, &s.flags), ["o...", "....", "....", "...."]);

        // A corner cut off: everything outside the largest piece.
        let s = played(&state, "B1,0;B0,1");
        assert_eq!(marks_of(4, &s.flags), ["!#..", "#...", "....", "...."]);
        assert!(!s.completed);
    }

    #[test]
    fn clicks_and_keys_mark_squares() {
        let state = game_of(&["223", "231", "312"]);
        let mut ui = Singles::new_ui(Some(&state));
        ui.cshow = false;
        let ds = DrawState { tilesize: 32, started: false, flags: vec![0; 9] };
        let at = |x: i32, y: i32| (16 + 32 * x + 5, 16 + 32 * y + 20);
        let click = |state: &State, ui: &mut Ui, x: i32, y: i32, b: i32| {
            let (px, py) = at(x, y);
            Singles::interpret_move(state, ui, Some(&ds), px, py, b)
        };
        let black = played(&state, "B2,1");
        let circle = played(&state, "C2,1");

        // Left: black, then circle, then nothing.
        assert_eq!(made(click(&state, &mut ui, 2, 1, ffi::LEFT_BUTTON)), "B2,1");
        assert_eq!(made(click(&black, &mut ui, 2, 1, ffi::LEFT_BUTTON)), "C2,1");
        assert_eq!(made(click(&circle, &mut ui, 2, 1, ffi::LEFT_BUTTON)), "E2,1");
        // Right: the other way round.
        assert_eq!(made(click(&state, &mut ui, 2, 1, ffi::RIGHT_BUTTON)), "C2,1");
        assert_eq!(made(click(&circle, &mut ui, 2, 1, ffi::RIGHT_BUTTON)), "B2,1");
        assert_eq!(made(click(&black, &mut ui, 2, 1, ffi::RIGHT_BUTTON)), "E2,1");
        // The middle button is not ours, and nor is a drag or a release.
        assert!(matches!(click(&state, &mut ui, 2, 1, ffi::MIDDLE_BUTTON), Move::Unused));
        assert!(matches!(click(&state, &mut ui, 2, 1, ffi::LEFT_DRAG), Move::Unused));
        assert!(matches!(click(&state, &mut ui, 2, 1, ffi::LEFT_RELEASE), Move::Unused));

        // Off the grid, on any side: the numbers under black squares.
        assert!(!ui.show_black_nums);
        assert!(matches!(
            Singles::interpret_move(&state, &mut ui, Some(&ds), 3, 40, ffi::LEFT_BUTTON),
            Move::UiUpdate
        ));
        assert!(ui.show_black_nums);
        assert!(matches!(click(&state, &mut ui, 3, 1, ffi::RIGHT_BUTTON), Move::UiUpdate));
        assert!(!ui.show_black_nums);
        assert!(matches!(click(&state, &mut ui, 1, 3, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert!(matches!(
            Singles::interpret_move(&state, &mut ui, Some(&ds), 40, 15, ffi::LEFT_BUTTON),
            Move::UiUpdate
        ));
        assert!(!ui.show_black_nums);

        // The cursor: arrows show it and move it, round the edges.
        assert!(matches!(
            Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_RIGHT),
            Move::UiUpdate
        ));
        assert!(ui.cshow);
        assert_eq!((ui.cx, ui.cy), (1, 0));
        Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_RIGHT);
        Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_RIGHT);
        assert_eq!((ui.cx, ui.cy), (0, 0));
        Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_LEFT);
        Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_DOWN);
        assert_eq!((ui.cx, ui.cy), (2, 1));

        assert_eq!(Singles::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"Black");
        assert_eq!(Singles::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"Circle");
        assert_eq!(Singles::current_key_label(&ui, &black, ffi::CURSOR_SELECT), c"Restore");
        assert_eq!(Singles::current_key_label(&ui, &black, ffi::CURSOR_SELECT2), c"Restore");
        assert_eq!(Singles::current_key_label(&ui, &circle, ffi::CURSOR_SELECT), c"Remove");
        assert_eq!(Singles::current_key_label(&ui, &state, b'x' as i32), c"");

        assert_eq!(
            made(Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT)),
            "B2,1"
        );
        assert_eq!(
            made(Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT2)),
            "C2,1"
        );
        assert_eq!(
            made(Singles::interpret_move(&black, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT)),
            "C2,1"
        );
        assert_eq!(
            made(Singles::interpret_move(&circle, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT2)),
            "B2,1"
        );

        // A click with the cursor showing in the middle of the grid
        // makes its move all the same, and hides the cursor.
        assert_eq!(made(click(&state, &mut ui, 0, 0, ffi::LEFT_BUTTON)), "B0,0");
        assert!(!ui.cshow);
        assert_eq!(Singles::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"");
        // The middle button then has the cursor to hide, at least.
        ui.cshow = true;
        assert!(matches!(click(&state, &mut ui, 0, 0, ffi::MIDDLE_BUTTON), Move::UiUpdate));

        // Select with the cursor hidden shows it and acts where it is.
        assert_eq!(
            made(Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_SELECT)),
            "B2,1"
        );
        assert!(ui.cshow);

        // Other keys are not ours.
        assert!(matches!(
            Singles::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b'x' as i32),
            Move::Unused
        ));
        // And without a size there is nowhere to click.
        assert!(matches!(
            Singles::interpret_move(&state, &mut ui, None, 20, 20, ffi::LEFT_BUTTON),
            Move::Unused
        ));
    }

    #[test]
    fn text_format_shows_the_grid() {
        let state = played(&game_of(&["223", "231", "312"]), "B0,0;C1,0;C2,2");
        assert_eq!(Singles::text_format(&state), "* 2 3\n  ~  \n2 3 1\n     \n3 1 2\n    ~\n");
        // Letters for the numbers past nine.
        let state = game_of(&["123456789abc", "23456789abc1"]);
        assert!(Singles::text_format(&state).starts_with("1 2 3 4 5 6 7 8 9 a b c\n"));
        assert_eq!(state.nums[11], 12);
    }

    #[test]
    fn the_preference_shows_black_numbers() {
        let state = game_of(&["223", "231", "312"]);
        let mut ui = Singles::new_ui(Some(&state));
        assert!(matches!(
            &Singles::get_prefs(&ui)[PREF_SHOW_BLACK_NUMS],
            ConfigItem::Boolean { kw: Some(kw), value: false, .. } if *kw == c"show-black-nums"
        ));
        ui.show_black_nums = true;
        assert!(matches!(&Singles::get_prefs(&ui)[..], [ConfigItem::Boolean { value: true, .. }]));
    }

    #[test]
    fn only_an_honest_finish_flashes() {
        let state = game_of(&["223", "231", "312"]);
        let mut ui = Singles::new_ui(Some(&state));
        ui.cshow = true;

        let done = played(&state, "B0,0");
        assert_eq!(Singles::flash_length(&state, &done, 1, &mut ui), FLASH_TIME);
        assert!(Singles::changed_state(&mut ui, Some(&state), &done));
        // Finishing puts the cursor away.
        assert!(!ui.cshow);
        assert_eq!(Singles::status(&done), 1);
        assert_eq!(Singles::status(&state), 0);

        // Not again for a move after the end, nor on the way back.
        let after = played(&done, "C1,1");
        assert_eq!(Singles::flash_length(&done, &after, 1, &mut ui), 0.0);
        assert!(!Singles::changed_state(&mut ui, Some(&done), &after));
        assert_eq!(Singles::flash_length(&done, &state, -1, &mut ui), 0.0);

        // And not for the solver.
        let solved = played(&state, "S;B0,0");
        assert_eq!(Singles::flash_length(&state, &solved, 1, &mut ui), 0.0);
        ui.cshow = true;
        assert!(!Singles::changed_state(&mut ui, Some(&state), &solved));
        assert!(!ui.cshow);
        assert!(!Singles::changed_state(&mut ui, None, &done));
    }

    #[test]
    fn sizes_follow_the_tile() {
        assert_eq!(Singles::compute_size(&params("5x7"), 32, None), (32 * 5 + 32, 32 * 7 + 32));
        assert_eq!(Singles::compute_size(&params("5x7"), 15, None), (15 * 5 + 14, 15 * 7 + 14));
        let ds = DrawState { tilesize: 32, started: false, flags: Vec::new() };
        assert_eq!((ds.square_at(15), ds.square_at(16), ds.square_at(47), ds.square_at(48)), (-1, 0, 0, 1));
        assert_eq!(ds.square_at(0), -1);
        let ui = Ui { cx: 2, cy: 1, cshow: true, show_black_nums: false };
        let state = game_of(&["223", "231", "312"]);
        assert_eq!(Singles::cursor_location(&ui, &ds, &state, &params("3x3")), Some((80, 48, 32, 32)));
        let ui = Ui { cshow: false, ..ui };
        assert_eq!(Singles::cursor_location(&ui, &ds, &state, &params("3x3")), None);
    }
}
