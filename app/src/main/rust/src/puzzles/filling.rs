//! Filling (Fillomino): write a number in every square so that each
//! connected group of equal numbers has as many squares as the number.
//!
//! Ported from `filling.c` in Simon Tatham's Portable Puzzle Collection
//! (the puzzle is by Jonas Kölker).

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, original_generators};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::UnsafeCell;
use core::ffi::CStr;
use core::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
}

const PRESETS: [Params; 3] = [Params { w: 9, h: 7 }, Params { w: 13, h: 9 }, Params { w: 17, h: 13 }];

const EMPTY: i32 = 0;

#[derive(Clone)]
pub struct State {
    par: Params,
    board: Vec<i32>,
    /// The numbers given, which cannot be changed.
    clues: Rc<Vec<i32>>,
    completed: bool,
    cheated: bool,
}

pub struct Ui {
    /// The squares highlighted, if any are.
    sel: Option<Vec<bool>>,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    keydragging: bool,
}

pub struct DrawState {
    w: i32,
    h: i32,
    tilesize: i32,
    started: bool,
    v: Vec<i32>,
    flags: Vec<i32>,
    dsf_scratch: Dsf,
    border_scratch: Vec<u8>,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }
    fn border_width(&self) -> i32 {
        (self.tilesize / 32).max(1)
    }
}

const FLASH_TIME: f32 = 0.4;

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_HIGHLIGHT: i32 = 2;
const COL_CORRECT: i32 = 3;
const COL_ERROR: i32 = 4;
const COL_USER: i32 = 5;
const COL_CURSOR: i32 = 6;
const NCOLOURS: usize = 7;
const COL_CLUE: i32 = COL_GRID;

const BORDER_U: i32 = 0x001;
const BORDER_D: i32 = 0x002;
const BORDER_L: i32 = 0x004;
const BORDER_R: i32 = 0x008;
const BORDER_UR: i32 = 0x010;
const BORDER_DR: i32 = 0x020;
const BORDER_UL: i32 = 0x040;
const BORDER_DL: i32 = 0x080;
const HIGH_BG: i32 = 0x100;
const CORRECT_BG: i32 = 0x200;
const ERROR_BG: i32 = 0x400;
const USER_COL: i32 = 0x800;
const CURSOR_SQ: i32 = 0x1000;

/// Left, right, up, down: the order the C looks at neighbours in.
const DX: [i32; 4] = [-1, 1, 0, 0];
const DY: [i32; 4] = [0, 0, -1, 1];

/// The neighbour of square `i` in direction `j`, if it is on the grid.
#[inline]
fn neighbour(w: usize, h: usize, i: usize, j: usize) -> Option<usize> {
    let x = (i % w) as i32 + DX[j];
    let y = (i / w) as i32 + DY[j];
    (x >= 0 && (x as usize) < w && y >= 0 && (y as usize) < h).then(|| w * y as usize + x as usize)
}

/// The largest number a region may have on a grid of this size. (2x2
/// needs a number greater than its sides.)
fn maxsize(w: i32, h: i32) -> i32 {
    w.max(h).clamp(3, 9)
}

/// A number as it is written: a digit. (Only a solution edited by hand
/// can hold anything else, and that comes out as whatever character has
/// that code, as in the C.)
fn digit(n: i32) -> char {
    char::from((n + b'0' as i32) as u8)
}

// ---- Text ----

fn board_to_string(board: &[i32], w: usize, h: usize) -> String {
    let mut out = String::with_capacity((4 * w + 2) * (2 * h + 1));
    let fence = |out: &mut String| {
        for _ in 0..w {
            out.push_str("+---");
        }
        out.push_str("+\n");
    };
    fence(&mut out);
    for y in 0..h {
        for x in 0..w {
            out.push_str("| ");
            out.push(if board[y * w + x] == EMPTY { ' ' } else { digit(board[y * w + x]) });
            out.push(' ');
        }
        out.push_str("|\n");
        fence(&mut out);
    }
    out
}

// ---- Generation ----

/// The squares joined to `i` through squares holding `n` (which `i` is
/// taken to hold), and whether none of them is beside a square holding
/// `m`.
///
/// The C marks the squares in the board and has its callers go through
/// the whole board to find the marks again; here they are listed.
fn region(
    board: &[i32],
    w: usize,
    h: usize,
    i: usize,
    n: i32,
    m: i32,
    out: &mut Vec<usize>,
    seen: &mut [bool],
) -> bool {
    out.clear();
    out.push(i);
    seen[i] = true;
    let mut ok = true;
    let mut at = 0;
    while at < out.len() {
        let here = out[at];
        at += 1;
        for j in 0..4 {
            let Some(ii) = neighbour(w, h, here, j) else { continue };
            if seen[ii] {
                continue;
            }
            if board[ii] == m {
                ok = false;
            } else if board[ii] == n {
                seen[ii] = true;
                out.push(ii);
            }
        }
    }
    for &s in out.iter() {
        seen[s] = false;
    }
    ok
}

/// Joins each region of one square to a neighbouring region where that
/// can be done, since a puzzle with many 1s is a dull one.
fn merge_ones(board: &mut [i32], w: usize, h: usize) {
    let sz = w * h;
    let maxsize = maxsize(w as i32, h as i32);
    let mut list = Vec::new();
    let mut seen = vec![false; sz];
    // (No square holds this.)
    let nothing = sz as i32 + 1;

    loop {
        let mut change = false;
        for i in 0..sz {
            if board[i] != 1 {
                continue;
            }
            let mut joined = false;
            for j in 0..4 {
                let Some(ii) = neighbour(w, h, i, j) else { continue };
                if board[ii] == maxsize {
                    continue;
                }
                let oldsize = board[ii];
                board[i] = oldsize;
                region(board, w, h, i, oldsize, nothing, &mut list, &mut seen);
                let newsize = list.len() as i32;
                if newsize > maxsize {
                    board[i] = 1;
                    continue;
                }
                // The larger region must not touch another of its new
                // size.
                let ok = region(board, w, h, i, oldsize, newsize, &mut list, &mut seen);
                if ok {
                    for &k in &list {
                        board[k] = newsize;
                    }
                    joined = true;
                    break;
                }
                board[i] = 1;
            }
            if joined {
                change = true;
            }
        }
        if !change {
            break;
        }
    }
}

/// The most squares a grid may have and still be made by the C's
/// method, giving the C's puzzles. (20x20.)
const SAME_AS_C_UP_TO: usize = 400;

/// A random grid filled in validly, for grids too large for the C's
/// method (see `make_board`). It goes the same way about it, joining
/// squares into regions until no two of a size touch, but at a dead end
/// it breaks up the one region in the way and carries on where the C
/// starts the whole board again.
fn make_large_board(board: &mut [i32], w: usize, h: usize, rs: &mut RandomState) {
    let sz = w * h;
    let maxsize = maxsize(w as i32, h as i32) as usize;

    // Each square's region, named by one of its squares, and the
    // squares of each region under its name.
    let mut reg: Vec<usize> = (0..sz).collect();
    let mut members: Vec<Vec<usize>> = (0..sz).map(|i| vec![i]).collect();
    let mut order: Vec<usize> = (0..sz).collect();
    rs.shuffle(&mut order);

    loop {
        let mut change = false;
        for &at in &order {
            let square = reg[at];
            let size = members[square].len();
            let mut error = false;
            // The smallest neighbour there is room to join, and the same
            // passing over a tenth of them at random, for variety.
            let mut any: Option<usize> = None;
            let mut merge: Option<usize> = None;

            let mut directions = [0usize, 1, 2, 3];
            rs.shuffle(&mut directions);
            for &d in &directions {
                let Some(n) = neighbour(w, h, at, d) else { continue };
                let nb = reg[n];
                if nb == square {
                    continue;
                }
                let nb_size = members[nb].len();
                if nb_size == size {
                    error = true;
                }
                if size + nb_size > maxsize {
                    continue;
                }
                if any.is_none_or(|a| nb_size < members[a].len()) {
                    any = Some(nb);
                }
                if merge.is_none_or(|m| nb_size < members[m].len()) && rs.upto(10) != 0 {
                    merge = Some(nb);
                }
            }

            if !error {
                continue;
            }
            change = true;
            match merge.or(any) {
                Some(other) => {
                    // The smaller goes into the larger.
                    let (from, to) =
                        if members[other].len() > size { (square, other) } else { (other, square) };
                    let moved = core::mem::take(&mut members[from]);
                    for &m in &moved {
                        reg[m] = to;
                    }
                    members[to].extend(moved);
                }
                None => {
                    // Nothing it can join: back to single squares.
                    let freed = core::mem::take(&mut members[square]);
                    for m in freed {
                        reg[m] = m;
                        members[m] = vec![m];
                    }
                }
            }
        }
        if !change {
            break;
        }
    }

    for (i, b) in board.iter_mut().enumerate() {
        *b = members[reg[i]].len() as i32;
    }
    merge_ones(board, w, h);
}

/// A random grid filled in validly.
///
/// Squares are joined into regions at random until no two regions of
/// the same size touch. Whenever a square in the wrong has no region it
/// may join (which, with a tenth of the candidates passed over at
/// random, is not rare), everything is thrown away and begun again, so
/// the number of tries grows very fast with the size of the grid: a
/// fraction of a second at 20x20, several seconds at 25x25, minutes at
/// 30x30. The C is the same, and every try draws random numbers, so
/// there is no making the same boards any quicker than by a small
/// factor. So above `SAME_AS_C_UP_TO` squares the boards are made
/// another way, and are not the C's.
fn make_board(board: &mut [i32], w: usize, h: usize, legacy: bool, rs: &mut RandomState) {
    let sz = w * h;
    if sz > SAME_AS_C_UP_TO && !legacy {
        make_large_board(board, w, h, rs);
        return;
    }
    let maxsize = maxsize(w as i32, h as i32) as usize;

    // The board is used at first for the squares in a random order.
    for (i, b) in board.iter_mut().enumerate() {
        *b = i as i32;
    }
    let mut dsf = Dsf::new(sz);

    'retry: loop {
        dsf.reinit();
        rs.shuffle(board);

        loop {
            // As long as the board potentially has errors.
            let mut change = false;
            for i in 0..sz {
                let at = board[i] as usize;
                let square = dsf.canonify(at);
                let size = dsf.size(square);
                let mut merge = None;
                // (Wrapping, as the C's is signed and can go below 0.)
                let mut min = maxsize as i32 - size as i32 + 1;
                let mut error = false;

                let mut directions = [0usize, 1, 2, 3];
                rs.shuffle(&mut directions);

                for &d in &directions {
                    let Some(n) = neighbour(w, h, at, d) else { continue };
                    let nb = dsf.canonify(n);
                    if square == nb {
                        continue;
                    }
                    let nb_size = dsf.size(nb);
                    if size == nb_size {
                        error = true;
                    }
                    // Find the smallest neighbour to merge with, which
                    // wouldn't make the region too large.
                    if (nb_size as i32) < min && rs.upto(10) != 0 {
                        min = nb_size as i32;
                        merge = Some(nb);
                    }
                }

                // If this square is not in error, leave it be.
                if !error {
                    continue;
                }
                let Some(merge) = merge else { continue 'retry };
                dsf.merge(square, merge);
                change = true;
            }
            if !change {
                break;
            }
        }
        break;
    }

    for (i, b) in board.iter_mut().enumerate() {
        *b = dsf.size(i) as i32;
    }
    merge_ones(board, w, h);
}

// ---- Solver ----

struct Solver {
    w: usize,
    h: usize,
    board: Vec<i32>,
    /// The connected groups of equal numbers.
    dsf: Dsf,
    /// The same groups as rings: the next square of each one's group.
    connected: Vec<usize>,
    nempty: usize,
    bm: Vec<i32>,
    bmminsize: Vec<i32>,
    bmdsf: Dsf,
    /// For `has_room`: which flood last reached each square, and the
    /// squares still to go on from.
    reached: Vec<u32>,
    flood: u32,
    todo: Vec<usize>,
}

impl Solver {
    fn new(w: usize, h: usize) -> Solver {
        let sz = w * h;
        Solver {
            w,
            h,
            board: vec![EMPTY; sz],
            dsf: Dsf::new(sz),
            connected: vec![0; sz],
            nempty: 0,
            bm: vec![0; sz],
            bmminsize: vec![0; sz],
            bmdsf: Dsf::new(sz),
            reached: vec![0; sz],
            flood: 0,
            todo: Vec::new(),
        }
    }

    fn merge(&mut self, a: usize, b: usize) {
        let a = self.dsf.canonify(a);
        let b = self.dsf.canonify(b);
        if a == b {
            return;
        }
        self.dsf.merge(a, b);
        self.connected.swap(a, b);
    }

    /// Joins square `i`, just filled, to its neighbours of the same
    /// number.
    fn filled_square(&mut self, i: usize) {
        for j in 0..4 {
            if let Some(idx) = neighbour(self.w, self.h, i, j) {
                if self.board[i] == self.board[idx] {
                    self.merge(i, idx);
                }
            }
        }
    }

    /// Fills empty square `t` with the number of square `f`.
    fn expand(&mut self, t: usize, f: usize) {
        debug_assert!(self.board[t] == EMPTY && self.board[f] != EMPTY);
        self.board[t] = self.board[f];
        self.filled_square(t);
        self.nempty -= 1;
    }

    fn init(&mut self, orig: &[i32]) {
        self.board.copy_from_slice(orig);
        self.dsf.reinit();
        self.nempty = 0;
        for (i, c) in self.connected.iter_mut().enumerate() {
            *c = i;
        }
        for i in 0..self.board.len() {
            if self.board[i] == EMPTY {
                self.nempty += 1;
            } else {
                self.filled_square(i);
            }
        }
    }

    /// Whether the group of square `i` has room to grow to its full
    /// size, through empty squares and squares of its number, if square
    /// `blocked` (an empty one) is not to be had.
    ///
    /// The C marks the squares it floods in the board itself and then
    /// goes through the whole board to take the marks off.
    fn has_room(&mut self, i: usize, blocked: usize) -> bool {
        let n = self.board[i];
        let mut left = n;
        self.flood = self.flood.wrapping_add(1);
        if self.flood == 0 {
            self.reached.fill(0);
            self.flood = 1;
        }
        self.todo.clear();
        self.todo.push(i);
        self.reached[i] = self.flood;
        self.reached[blocked] = self.flood;
        while let Some(here) = self.todo.pop() {
            left -= 1;
            if left == 0 {
                return true;
            }
            for k in 0..4 {
                let Some(idx) = neighbour(self.w, self.h, here, k) else { continue };
                if self.reached[idx] != self.flood && (self.board[idx] == EMPTY || self.board[idx] == n) {
                    self.reached[idx] = self.flood;
                    self.todo.push(idx);
                }
            }
        }
        false
    }

    /// How large the group holding `n` would be that filling empty
    /// square `i` with `n` would make.
    fn expandsize(&mut self, i: usize, n: i32) -> i32 {
        let mut hits = [usize::MAX; 4];
        let mut nhits = 0;
        let mut size = 1;
        for j in 0..4 {
            let Some(idx) = neighbour(self.w, self.h, i, j) else { continue };
            if self.board[idx] != n {
                continue;
            }
            let root = self.dsf.canonify(idx);
            if hits[..nhits].contains(&root) {
                continue;
            }
            size += self.dsf.size(root) as i32;
            hits[nhits] = root;
            nhits += 1;
        }
        size
    }

    /// An empty square that some neighbouring group cannot do without
    /// is that group's; one that no neighbour could take in, with no
    /// empty square beside it, is a 1.
    fn learn_expand_or_one(&mut self) -> bool {
        let mut learn = false;

        for i in 0..self.board.len() {
            if self.board[i] != EMPTY {
                continue;
            }
            let mut one = true;
            let mut expanded = false;

            for j in 0..4 {
                let Some(idx) = neighbour(self.w, self.h, i, j) else { continue };
                if self.board[idx] == EMPTY {
                    one = false;
                    continue;
                }
                if one && (self.board[idx] == 1 || self.board[idx] >= self.expandsize(i, self.board[idx])) {
                    one = false;
                }
                if self.dsf.size(idx) as i32 == self.board[idx] {
                    continue;
                }
                if self.has_room(idx, i) {
                    continue;
                }
                self.expand(i, idx);
                learn = true;
                expanded = true;
                break;
            }

            if !expanded && one {
                self.board[i] = 1;
                self.nempty -= 1;
                learn = true;
            }
        }
        learn
    }

    /// A group short of its size with only one empty square to grow
    /// into grows into it.
    fn learn_blocked_expansion(&mut self) -> bool {
        let mut learn = false;

        // For every connected component.
        'next: for i in 0..self.board.len() {
            if self.board[i] == EMPTY {
                continue;
            }
            let mut j = self.dsf.canonify(i);
            if i != j {
                continue;
            }
            // (And not if it's already complete.)
            if self.dsf.size(j) as i32 == self.board[j] {
                continue;
            }
            let mut exp = None;

            // For each square j in the connected component.
            loop {
                for k in 0..4 {
                    let Some(idx) = neighbour(self.w, self.h, j, k) else { continue };
                    if self.board[idx] != EMPTY || exp == Some(idx) {
                        continue;
                    }
                    // Would expanding into idx make the group too big?
                    let size = self.expandsize(idx, self.board[j]);
                    if size > self.board[j] {
                        continue;
                    }
                    if exp.is_some() {
                        continue 'next;
                    }
                    exp = Some(idx);
                }
                j = self.connected[j];
                if j == i {
                    break;
                }
            }

            if let Some(exp) = exp {
                self.expand(exp, i);
                learn = true;
            }
        }
        learn
    }

    /// An empty square without which a group could not reach its size
    /// is that group's.
    ///
    /// The C tries every empty square of the board against every group
    /// that is short, leaving out those too far from it to matter. Here
    /// only the squares near enough are gone through (in the same
    /// order).
    fn learn_critical_square(&mut self) -> bool {
        let (w, h) = (self.w as i32, self.h as i32);
        let mut learn = false;

        // For each connected component.
        for i in 0..self.board.len() {
            if self.board[i] == EMPTY || i != self.dsf.canonify(i) {
                continue;
            }
            let slack = self.board[i] - self.dsf.size(i) as i32;
            if slack == 0 {
                continue;
            }

            // The box the group lies in. (Kept up as the group grows,
            // which it can while this goes on.)
            let (mut x0, mut x1, mut y0, mut y1) = (w, -1, h, -1);
            let mut k = i;
            loop {
                let (kx, ky) = ((k % self.w) as i32, (k / self.w) as i32);
                x0 = x0.min(kx);
                x1 = x1.max(kx);
                y0 = y0.min(ky);
                y1 = y1.max(ky);
                k = self.connected[k];
                if k == i {
                    break;
                }
            }

            let mut jy = (y0 - slack).max(0);
            while jy <= (y1 + slack).min(h - 1) {
                let mut jx = (x0 - slack).max(0);
                while jx <= (x1 + slack).min(w - 1) {
                    let j = (jy * w + jx) as usize;
                    jx += 1;
                    if self.board[j] != EMPTY {
                        continue;
                    }

                    // If it's too far away from the group, don't
                    // bother. (As in the C, a square within reach of
                    // square `i` itself is passed over as well: the
                    // search stops there, where it began, and so looks
                    // as if it had found nothing.)
                    let (jx, jy) = (jx - 1, jy);
                    let mut k = i;
                    loop {
                        let (kx, ky) = ((k % self.w) as i32, (k / self.w) as i32);
                        if (kx - jx).abs() + (ky - jy).abs() <= slack {
                            break;
                        }
                        k = self.connected[k];
                        if k == i {
                            break;
                        }
                    }
                    if k == i {
                        continue;
                    }

                    if self.has_room(i, j) {
                        continue;
                    }
                    // If not expanding into j means that the group
                    // can't reach its full size, it must expand there.
                    self.nempty -= 1;
                    self.board[j] = self.board[i];
                    self.filled_square(j);
                    learn = true;

                    x0 = x0.min(jx);
                    x1 = x1.max(jx);
                    y0 = y0.min(jy);
                    y1 = y1.max(jy);
                }
                jy += 1;
            }
        }
        learn
    }

    /// Works out which numbers each empty square could hold at all, and
    /// fills in the squares left with only one.
    fn learn_bitmap_deductions(&mut self) -> bool {
        let (w, h) = (self.w, self.h);
        let sz = w * h;
        let mut learn = false;

        // Bits 1 to 9 set.
        self.bm.fill((1 << 10) - (1 << 1));

        // A square beside a number cannot hold that number...
        for y in 0..h {
            for x in 0..w {
                let i = y * w + x;
                let n = self.board[i];
                if n != EMPTY {
                    self.bm[i] = 0;
                    if x > 0 {
                        self.bm[i - 1] &= !(1 << n);
                    }
                    if x + 1 < w {
                        self.bm[i + 1] &= !(1 << n);
                    }
                    if y > 0 {
                        self.bm[i - w] &= !(1 << n);
                    }
                    if y + 1 < h {
                        self.bm[i + w] &= !(1 << n);
                    }
                }
            }
        }

        // ...as a new group, which needs n squares that could hold n
        // together...
        for n in 1..=9usize {
            let bit = 1 << n;
            self.bmdsf.reinit();
            for y in 0..h {
                for x in 0..w.saturating_sub(1) {
                    if self.bm[y * w + x] & self.bm[y * w + x + 1] & bit != 0 {
                        self.bmdsf.merge(y * w + x, y * w + x + 1);
                    }
                }
            }
            for y in 0..h.saturating_sub(1) {
                for x in 0..w {
                    if self.bm[y * w + x] & self.bm[(y + 1) * w + x] & bit != 0 {
                        self.bmdsf.merge(y * w + x, (y + 1) * w + x);
                    }
                }
            }
            for i in 0..sz {
                if self.bm[i] & bit != 0 && self.bmdsf.size(i) < n {
                    self.bm[i] &= !bit;
                }
            }
        }

        // ...but it may hold it as part of a group already begun, if
        // that is near enough to reach it.
        for n in 1..=9i32 {
            for i in 0..sz {
                self.bmminsize[i] = if self.board[i] == n {
                    // Square is part of an existing group.
                    self.dsf.size(i) as i32
                } else {
                    // Otherwise the maximum score, to be reduced if a
                    // neighbouring square has a lower one.
                    n + 1
                };
            }
            for j in 1..n {
                for y in 0..h {
                    for x in 0..w {
                        let i = y * w + x;
                        if self.bmminsize[i] == j {
                            if x > 0 && self.bmminsize[i - 1] > j + 1 {
                                self.bmminsize[i - 1] = j + 1;
                            }
                            if x + 1 < w && self.bmminsize[i + 1] > j + 1 {
                                self.bmminsize[i + 1] = j + 1;
                            }
                            if y > 0 && self.bmminsize[i - w] > j + 1 {
                                self.bmminsize[i - w] = j + 1;
                            }
                            if y + 1 < h && self.bmminsize[i + w] > j + 1 {
                                self.bmminsize[i + w] = j + 1;
                            }
                        }
                    }
                }
            }
            for i in 0..sz {
                if self.bmminsize[i] <= n {
                    self.bm[i] |= 1 << n;
                }
            }
        }

        for i in 0..sz {
            let bm = self.bm[i];
            if bm != 0 && bm & (bm - 1) == 0 && self.board[i] == EMPTY {
                self.board[i] = bm.trailing_zeros() as i32;
                self.filled_square(i);
                self.nempty -= 1;
                learn = true;
            }
        }
        learn
    }

    /// Fills in what can be worked out from `orig`. Returns whether
    /// that is the whole board.
    fn solve(&mut self, orig: &[i32]) -> bool {
        self.init(orig);
        loop {
            if !(self.learn_blocked_expansion()
                || self.learn_expand_or_one()
                || self.learn_critical_square()
                || self.learn_bitmap_deductions())
            {
                break;
            }
            if self.nempty == 0 {
                break;
            }
        }
        self.nempty == 0
    }

    /// The board as a Solve move.
    fn solution(&self) -> String {
        let mut out = String::with_capacity(self.board.len() + 1);
        out.push('s');
        out.extend(self.board.iter().map(|&n| digit(n)));
        out
    }
}

/// The groups of equal numbers of a board (the empty squares among
/// them, as groups of nothing).
fn make_dsf(dsf: &mut Dsf, board: &[i32], w: usize, h: usize) {
    dsf.reinit();
    for i in 0..w * h {
        for j in 0..4 {
            if let Some(k) = neighbour(w, h, i, j) {
                if board[i] == board[k] {
                    dsf.merge(i, k);
                }
            }
        }
    }
}

/// Takes numbers off the board for as long as it can still be solved:
/// first whole regions at a time, then single squares.
fn minimize_clue_set(board: &mut [i32], w: usize, h: usize, rs: &mut RandomState) {
    let sz = w * h;
    let mut shuf: Vec<usize> = (0..sz).collect();
    rs.shuffle(&mut shuf);
    let mut solver = Solver::new(w, h);

    let mut dsf = Dsf::new_min(sz);
    make_dsf(&mut dsf, board, w, h);
    // The squares of each region, under its first one.
    let mut members: Vec<Vec<usize>> = vec![Vec::new(); sz];
    for i in 0..sz {
        let j = dsf.minimal(i);
        members[j].push(i);
    }
    let mut tried = vec![false; sz];

    for &s in &shuf {
        let j = dsf.minimal(s);
        if !tried[j] {
            let tmp = board[j];
            // Blank out the whole thing.
            for &k in &members[j] {
                board[k] = EMPTY;
            }
            if !solver.solve(board) {
                // Wasn't still solvable; reinstate it all.
                for &k in &members[j] {
                    board[k] = tmp;
                }
            }
            // Either way, don't try this region again.
            tried[j] = true;
        }
    }

    for &s in &shuf {
        let tmp = board[s];
        // (The C solves again for a square already empty, to be told
        // what it knew: that the board as it stands can be solved.)
        if tmp == EMPTY {
            continue;
        }
        board[s] = EMPTY;
        if !solver.solve(board) {
            board[s] = tmp;
        }
    }
}

/// How far round the clues being taken away `minimize_large` works the
/// board out afresh, and how many it takes away between checks of the
/// whole board.
const WINDOW_MARGIN: usize = 10;
const WINDOW_BATCH: usize = 128;

/// Takes numbers off a large board, as `minimize_clue_set` does and in
/// the same order, without solving the whole board for every one.
///
/// Taking a clue away only matters to the solver nearby. So each try
/// solves a window of the board round the clues in question, with the
/// rest taken as already worked out; and after every few dozen the
/// whole board is solved, to be sure. If that fails, those few dozen
/// are put back and tried again one at a time against the whole board.
/// The puzzle that comes out is one the solver can solve, as always.
fn minimize_large(board: &mut [i32], w: usize, h: usize, rs: &mut RandomState) {
    let sz = w * h;
    let full = board.to_vec();
    let mut shuf: Vec<usize> = (0..sz).collect();
    rs.shuffle(&mut shuf);

    let mut dsf = Dsf::new_min(sz);
    make_dsf(&mut dsf, board, w, h);
    let root: Vec<usize> = (0..sz).map(|i| dsf.minimal(i)).collect();
    let mut members: Vec<Vec<usize>> = vec![Vec::new(); sz];
    // The box each region lies in: left, right, top, bottom.
    let mut extent = vec![(usize::MAX, 0usize, usize::MAX, 0usize); sz];
    for i in 0..sz {
        members[root[i]].push(i);
        let e = &mut extent[root[i]];
        *e = (e.0.min(i % w), e.1.max(i % w), e.2.min(i / w), e.3.max(i / w));
    }

    // Whole regions first, then single squares.
    let mut tries: Vec<Vec<usize>> = Vec::with_capacity(2 * sz);
    let mut tried = vec![false; sz];
    for &s in &shuf {
        if !core::mem::replace(&mut tried[root[s]], true) {
            tries.push(members[root[s]].clone());
        }
    }
    tries.extend(shuf.iter().map(|&s| vec![s]));

    let mut solver = Solver::new(w, h);
    let mut window = Window { w, h, full: &full, root: &root, extent: &extent, sub: Vec::new() };
    let mut taken: Vec<&[usize]> = Vec::new();

    for batch in tries.chunks(WINDOW_BATCH) {
        taken.clear();
        for cells in batch {
            if cells.iter().all(|&k| board[k] == EMPTY) {
                continue;
            }
            let saved: Vec<i32> = cells.iter().map(|&k| board[k]).collect();
            for &k in cells {
                board[k] = EMPTY;
            }
            let yes = window.solvable(board, cells, WINDOW_MARGIN);
            if yes {
                taken.push(cells);
            } else {
                for (&k, &v) in cells.iter().zip(&saved) {
                    board[k] = v;
                }
            }
        }
        if taken.is_empty() {
            continue;
        }
        if solver.solve(board) {
            continue;
        }
        // Somewhere a window said yes where the whole board says no.
        // Put this batch back and find which.
        for cells in &taken {
            for &k in cells.iter() {
                board[k] = full[k];
            }
        }
        take_checked(board, &full, &taken, &mut solver, &mut window);
    }
}

/// Takes the clues of each of `sets` off the board, leaving out those
/// that may be why the whole board cannot then be solved: the ones
/// near a square the solver could not fill.
fn take_checked(
    board: &mut [i32],
    full: &[i32],
    sets: &[&[usize]],
    solver: &mut Solver,
    window: &mut Window,
) {
    let (w, h) = (solver.w, solver.h);
    let mut left: Vec<&[usize]> = sets.to_vec();
    loop {
        for cells in &left {
            for &k in cells.iter() {
                board[k] = EMPTY;
            }
        }
        if left.is_empty() || solver.solve(board) {
            break;
        }
        for cells in &left {
            for &k in cells.iter() {
                board[k] = full[k];
            }
        }
        let before = left.len();
        left.retain(|cells| {
            let (mut x0, mut x1, mut y0, mut y1) = (w, 0, h, 0);
            for &k in cells.iter() {
                x0 = x0.min(k % w);
                x1 = x1.max(k % w);
                y0 = y0.min(k / w);
                y1 = y1.max(k / w);
            }
            let (x0, y0) = (x0.saturating_sub(WINDOW_MARGIN), y0.saturating_sub(WINDOW_MARGIN));
            let (x1, y1) = ((x1 + WINDOW_MARGIN).min(w - 1), (y1 + WINDOW_MARGIN).min(h - 1));
            !(y0..=y1).any(|y| solver.board[y * w + x0..=y * w + x1].contains(&EMPTY))
        });
        if left.len() == before {
            // (It cannot be: the squares left empty include some of
            // these, or are near them. But rather than go round again.)
            left.clear();
        }
    }

    // Most of those put back were not at fault. Try them once more with
    // twice the window; if the whole board does not bear that out, they
    // stay.
    let mut again: Vec<&[usize]> = Vec::new();
    for cells in sets {
        if cells.iter().any(|&k| board[k] != EMPTY) {
            for &k in cells.iter() {
                board[k] = EMPTY;
            }
            if window.solvable(board, cells, 2 * WINDOW_MARGIN) {
                again.push(cells);
            } else {
                for &k in cells.iter() {
                    board[k] = full[k];
                }
            }
        }
    }
    if !again.is_empty() && !solver.solve(board) {
        for cells in &again {
            for &k in cells.iter() {
                board[k] = full[k];
            }
        }
    }
}

/// A piece of a large board cut out to be solved by itself.
struct Window<'a> {
    w: usize,
    h: usize,
    /// The board filled in, its regions, and the box each lies in.
    full: &'a [i32],
    root: &'a [usize],
    extent: &'a [(usize, usize, usize, usize)],
    sub: Vec<i32>,
}

impl Window<'_> {
    /// Whether the board can still be solved round `cells`, which have
    /// just been emptied, taking the squares further off as known.
    fn solvable(&mut self, board: &[i32], cells: &[usize], margin: usize) -> bool {
        let (w, h) = (self.w, self.h);

        // The window: the box of the cells and a margin, where the
        // board is taken as it stands.
        let (mut x0, mut x1, mut y0, mut y1) = (w, 0, h, 0);
        for &k in cells {
            x0 = x0.min(k % w);
            x1 = x1.max(k % w);
            y0 = y0.min(k / w);
            y1 = y1.max(k / w);
        }
        let (x0, y0) = (x0.saturating_sub(margin), y0.saturating_sub(margin));
        let (x1, y1) = ((x1 + margin).min(w - 1), (y1 + margin).min(h - 1));

        // What is cut out: the window, a ring of one square round it,
        // and the whole of every region that reaches into either, so
        // that the numbers next to the window mean what they say.
        let (rx0, ry0) = (x0.saturating_sub(1), y0.saturating_sub(1));
        let (rx1, ry1) = ((x1 + 1).min(w - 1), (y1 + 1).min(h - 1));
        let (mut sx0, mut sx1, mut sy0, mut sy1) = (rx0, rx1, ry0, ry1);
        for y in ry0..=ry1 {
            for x in rx0..=rx1 {
                let e = self.extent[self.root[y * w + x]];
                sx0 = sx0.min(e.0);
                sx1 = sx1.max(e.1);
                sy0 = sy0.min(e.2);
                sy1 = sy1.max(e.3);
            }
        }
        let (sw, sh) = (sx1 - sx0 + 1, sy1 - sy0 + 1);
        if sw == w && sh == h {
            // (As well solve the whole board.)
            return Solver::new(w, h).solve(board);
        }

        self.sub.clear();
        self.sub.resize(sw * sh, EMPTY);
        let inside = |e: (usize, usize, usize, usize)| e.0 >= sx0 && e.1 <= sx1 && e.2 >= sy0 && e.3 <= sy1;
        // What is left of a region cut by the edge would look like a
        // region still to be finished, and the solver would try to
        // finish it. Its squares are made 1s instead: a group of 1s too
        // many, or a single one, which the solver leaves alone, as it
        // does whatever such a group runs into. (None of them is next
        // to the window, nor to any square next to it.)
        for y in sy0..=sy1 {
            for x in sx0..=sx1 {
                let i = y * w + x;
                self.sub[(y - sy0) * sw + (x - sx0)] = if (x0..=x1).contains(&x) && (y0..=y1).contains(&y) {
                    board[i]
                } else if inside(self.extent[self.root[i]]) {
                    self.full[i]
                } else {
                    1
                };
            }
        }

        Solver::new(sw, sh).solve(&self.sub)
    }
}

fn encode_run(out: &mut String, mut run: usize) {
    while run > 26 {
        out.push('z');
        run -= 26;
    }
    if run != 0 {
        out.push((b'a' - 1 + run as u8) as char);
    }
}

/// The message for a character that does not belong in a description.
/// Like the C's, it is written into one fixed place, and holds good
/// until the next one.
fn invalid_character(c: u8) -> &'static CStr {
    struct Message(UnsafeCell<[u8; 44]>);
    // SAFETY: the puzzle code is only ever used from one thread at a
    // time, as the C it replaces was.
    unsafe impl Sync for Message {}
    static MESSAGE: Message = Message(UnsafeCell::new(*b"Invalid character '?' in game description\0\0\0"));

    // SAFETY: as above; and the byte written is not NUL, so the string
    // still ends where it did.
    unsafe {
        let text = &mut *MESSAGE.0.get();
        text[19] = c;
        CStr::from_bytes_until_nul(text).unwrap()
    }
}

/// A whole number as the C's `strtol` reads one with base 0: blanks, a
/// sign, then decimal, octal after `0` or hexadecimal after `0x`.
/// Returns the number and what follows it, or `None` if there is no
/// number to read.
fn strtol(s: &[u8]) -> Option<(i64, &[u8])> {
    let mut p = s;
    while let Some(&c) = p.first() {
        if c == b' ' || (9..=13).contains(&c) {
            p = &p[1..];
        } else {
            break;
        }
    }
    let negative = match p.first() {
        Some(b'-') => {
            p = &p[1..];
            true
        }
        Some(b'+') => {
            p = &p[1..];
            false
        }
        _ => false,
    };
    let hex_digit = |c: u8| (c as char).to_digit(16);
    let base = if p.len() >= 3 && p[0] == b'0' && (p[1] | 0x20) == b'x' && hex_digit(p[2]).is_some() {
        p = &p[2..];
        16
    } else if p.first() == Some(&b'0') {
        8
    } else {
        10
    };
    let mut n: i64 = 0;
    let mut any = false;
    while let Some(d) = p.first().and_then(|&c| (c as char).to_digit(base)) {
        n = n.saturating_mul(base as i64).saturating_add(d as i64);
        any = true;
        p = &p[1..];
    }
    any.then_some((if negative { -n } else { n }, p))
}

pub struct Filling;

impl Game for Filling {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Filling";
    const WINHELP_TOPIC: &'static CStr = c"games.filling";
    const HTMLHELP_TOPIC: &'static CStr = c"filling";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_NUMPAD;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[1].clone()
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
        if params.w < 1 {
            return Some(c"Width must be at least one");
        }
        if params.h < 1 {
            return Some(c"Height must be at least one");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w as usize, params.h as usize);
        let mut board = vec![0i32; w * h];

        // Above a certain size the C's way of making a board takes too
        // long, and another is used unless the original is asked for.
        let legacy = original_generators();
        make_board(&mut board, w, h, legacy, rs);
        if w * h > SAME_AS_C_UP_TO && !legacy {
            minimize_large(&mut board, w, h, rs);
        } else {
            minimize_clue_set(&mut board, w, h, rs);
        }

        let mut desc = String::new();
        let mut run = 0;
        for &n in &board {
            if n == EMPTY {
                run += 1;
            } else {
                encode_run(&mut desc, run);
                run = 0;
                desc.push(digit(n));
            }
        }
        encode_run(&mut desc, run);

        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let sz = params.w as i64 * params.h as i64;
        // (The C let the greatest digit go on rising with the size of
        // the grid, past 9 into whatever characters come next.)
        let m = b'0' + maxsize(params.w, params.h) as u8;
        let mut area = 0i64;
        for &c in desc {
            if c.is_ascii_lowercase() {
                area += (c - b'a') as i64 + 1;
            } else if (b'0'..=m).contains(&c) {
                area += 1;
            } else {
                return Some(invalid_character(c));
            }
            if area > sz {
                return Some(c"Too much data to fit in grid");
            }
        }
        (area < sz).then_some(c"Not enough data to fill grid")
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        let keys = (b'1'..=b'9')
            .chain([b'0', 8])
            .map(|c| KeyLabel { label: None, button: c as i32, needs_arrows: false })
            .collect();
        (keys, ffi::ANDROID_ARROWS_LEFT_RIGHT)
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let sz = (params.w * params.h) as usize;
        let mut clues = Vec::with_capacity(sz);
        for &c in desc {
            if c.is_ascii_lowercase() {
                clues.resize(clues.len() + (c - b'a') as usize + 1, 0);
            } else {
                clues.push(c as i32 - b'0' as i32);
            }
        }
        assert!(clues.len() == sz);
        State {
            par: params.clone(),
            board: clues.clone(),
            clues: Rc::new(clues),
            completed: false,
            cheated: false,
        }
    }

    fn solve(orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }
        // The C sets an error ("Sorry, I couldn't find a solution") when
        // the solver cannot finish, but hands back the move as well, and
        // the midend looks at the error only when there is no move. So
        // what could be worked out is filled in, and nothing is said.
        let mut solver = Solver::new(orig.par.w as usize, orig.par.h as usize);
        solver.solve(&orig.board);
        Ok(solver.solution())
    }

    fn text_format(state: &State) -> String {
        board_to_string(&state.board, state.par.w as usize, state.par.h as usize)
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: reads an environment variable.
        let cursor = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 };
        Ui { sel: None, cur_x: 0, cur_y: 0, cur_visible: cursor, keydragging: false }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // Clear any selection.
        ui.sel = None;
        ui.keydragging = false;
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        let at = (state.par.w * ui.cur_y + ui.cur_x) as usize;
        if ui.cur_visible {
            if button == ffi::CURSOR_SELECT {
                return if ui.keydragging { c"Stop" } else { c"Multiselect" };
            }
            if button == ffi::CURSOR_SELECT2 && state.clues[at] == 0 {
                // (With nothing selected the C looked in a selection
                // that was not there.)
                return if ui.sel.as_ref().is_some_and(|sel| sel[at]) { c"Deselect" } else { c"Select" };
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
        let (w, h) = (state.par.w, state.par.h);
        let sz = (w * h) as usize;
        let ts = ds.map_or(Self::PREFERRED_TILESIZE, |ds| ds.tilesize);
        let border = ts / 2;
        let tx = (x + ts - border) / ts - 1;
        let ty = (y + ts - border) / ts - 1;
        let on_grid = tx >= 0 && tx < w && ty >= 0 && ty < h;
        let cursor = |ui: &Ui| (w * ui.cur_y + ui.cur_x) as usize;

        let mut button = button & !ffi::MOD_MASK;

        let down = (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&button);
        let drag = (ffi::LEFT_DRAG..=ffi::RIGHT_DRAG).contains(&button);
        if down || drag {
            // A click anywhere will clear the current selection.
            if down {
                ui.sel = None;
            }
            if on_grid {
                let at = (w * ty + tx) as usize;
                let sel = ui.sel.get_or_insert_with(|| vec![false; sz]);
                if state.clues[at] == 0 {
                    sel[at] = true;
                }
                // The cursor follows the touch, while it is on the grid.
                ui.cur_x = tx;
                ui.cur_y = ty;
            }
            return Move::UiUpdate;
        }

        let mut select_square = false;

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            ui.cur_visible = true;
            move_cursor(button, &mut ui.cur_x, &mut ui.cur_y, w, h, false, None);
            if !ui.keydragging {
                return Move::UiUpdate;
            }
            select_square = true;
        }

        if button == ffi::CURSOR_SELECT && !select_square {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            ui.keydragging = !ui.keydragging;
            if !ui.keydragging {
                return Move::UiUpdate;
            }
            select_square = true;
        }

        if select_square {
            let at = cursor(ui);
            let sel = ui.sel.get_or_insert_with(|| vec![false; sz]);
            if state.clues[at] == 0 {
                sel[at] = true;
            }
            return Move::UiUpdate;
        }

        if button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            let at = cursor(ui);
            let sel = ui.sel.get_or_insert_with(|| vec![false; sz]);
            ui.keydragging = false;
            if state.clues[at] == 0 {
                sel[at] ^= true;
            }
            if !sel.contains(&true) {
                ui.sel = None;
            }
            return Move::UiUpdate;
        }

        if button == 27 {
            // Esc just cancels the current selection.
            ui.sel = None;
            ui.keydragging = false;
            return Move::UiUpdate;
        }

        if button == 8 {
            // Backspace clears the current selection, like '0'.
            button = b'0' as i32;
        }
        if button < b'0' as i32 || button > b'9' as i32 {
            return Move::Unused;
        }
        let button = button - b'0' as i32;
        if button > (if w == 2 && h == 2 { 3 } else { w.max(h) }) {
            return Move::Unused;
        }
        ui.keydragging = false;

        let mut mv = String::new();
        for i in 0..sz {
            let chosen = match &ui.sel {
                Some(sel) => sel[i],
                None => ui.cur_visible && cursor(ui) == i,
            };
            // (The cursor may be on a clue.)
            if chosen && state.clues[i] == 0 && state.board[i] != button {
                if !mv.is_empty() {
                    mv.push(',');
                }
                let _ = write!(mv, "{i}");
            }
        }
        if !mv.is_empty() {
            let _ = write!(mv, "_{button}");
        }

        let had_selection = ui.sel.take().is_some();
        if !mv.is_empty() {
            Move::Make(mv)
        } else if had_selection {
            // The selection has gone, at least.
            Move::UiUpdate
        } else {
            Move::NoEffect
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let sz = state.board.len();
        let mut new = state.clone();

        if mv.first() == Some(&b's') {
            if mv.len() != sz + 1 {
                return None;
            }
            for (b, &c) in new.board.iter_mut().zip(&mv[1..]) {
                *b = c as i32 - b'0' as i32;
            }
            new.cheated = true;
        } else {
            let delim = mv.iter().position(|&c| c == b'_')?;
            let (value, rest) = strtol(&mv[delim + 1..])?;
            if !rest.is_empty() || !(0..=9).contains(&value) {
                return None;
            }
            let mut p = mv;
            while !p.is_empty() {
                let (i, rest) = strtol(p)?;
                if i < 0 || i >= sz as i64 {
                    return None;
                }
                new.board[i as usize] = value as i32;
                match rest.first() {
                    Some(b'_') => break,
                    Some(b',') => p = &rest[1..],
                    _ => return None,
                }
            }
        }

        // Check for completion.
        if !new.completed {
            let (w, h) = (new.par.w as usize, new.par.h as usize);
            let mut dsf = Dsf::new_min(sz);
            make_dsf(&mut dsf, &new.board, w, h);
            if (0..sz).all(|i| new.board[i] == dsf.size(i) as i32) {
                new.completed = true;
            }
        }
        Some(new)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        ((params.w + 1) * tilesize, (params.h + 1) * tilesize)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let bg = fe.default_colour();
        let mut set = |c: i32, rgb: [f32; 3]| ret[c as usize * 3..][..3].copy_from_slice(&rgb);

        set(COL_BACKGROUND, bg);
        set(COL_GRID, [0.0, 0.0, 0.0]);
        set(COL_HIGHLIGHT, [0.7 * bg[0], 0.7 * bg[1], 0.7 * bg[2]]);
        set(COL_CORRECT, [0.9 * bg[0], 0.9 * bg[1], 0.9 * bg[2]]);
        set(COL_CURSOR, [0.5 * bg[0], 0.5 * bg[1], 0.5 * bg[2]]);
        set(COL_ERROR, [1.0, 0.85 * bg[1], 0.85 * bg[2]]);
        set(COL_USER, [0.0, 0.6 * bg[1], 0.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let sz = state.board.len();
        DrawState {
            w: state.par.w,
            h: state.par.h,
            tilesize: Self::PREFERRED_TILESIZE,
            started: false,
            v: vec![-1; sz],
            flags: vec![-1; sz],
            dsf_scratch: Dsf::new_min(sz),
            border_scratch: vec![0; sz],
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
        let (w, h) = (ds.w, ds.h);
        let ts = ds.tilesize;
        let flashy =
            flash_time > 0.0 && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0);

        if !ds.started {
            // The black rectangle which is the main grid.
            dr.rect(
                ds.border() - ds.border_width(),
                ds.border() - ds.border_width(),
                w * ts + 2 * ds.border_width() + 1,
                h * ts + 2 * ds.border_width() + 1,
                COL_GRID,
            );
            dr.update(0, 0, w * ts + 2 * ds.border(), h * ts + 2 * ds.border());
            ds.started = true;
        }

        draw_grid(dr, ds, state, ui, flashy);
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
        ui.cur_visible.then(|| (ds.border() + ui.cur_x * ts, ds.border() + ui.cur_y * ts, ts, ts))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

fn draw_square(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, n: i32, flags: i32) {
    let ts = ds.tilesize;
    let (b, bw) = (ds.border(), ds.border_width());
    let (ox, oy) = (b + x * ts, b + y * ts);

    // Clip to the grid square, and clear it.
    dr.clip(ox, oy, ts, ts);
    dr.rect(
        ox,
        oy,
        ts,
        ts,
        if flags & HIGH_BG != 0 {
            COL_HIGHLIGHT
        } else if flags & ERROR_BG != 0 {
            COL_ERROR
        } else if flags & CORRECT_BG != 0 {
            COL_CORRECT
        } else {
            COL_BACKGROUND
        },
    );

    // The grid lines.
    dr.line(ox, oy, ox + ts, oy, COL_GRID);
    dr.line(ox, oy, ox, oy + ts, COL_GRID);

    // The number.
    if n != 0 {
        let mut text = String::new();
        text.push(digit(n));
        dr.text(
            (x + 1) * ts,
            (y + 1) * ts,
            ffi::FONT_VARIABLE,
            ts / 2,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            if flags & USER_COL != 0 { COL_USER } else { COL_CLUE },
            &text,
        );
        dr.held((x + 1) * ts, (y + 1) * ts, ts * 3 / 10, COL_USER, &text);
    }

    // Bold lines around the borders.
    if flags & BORDER_L != 0 {
        dr.rect(ox + 1, oy + 1, bw, ts - 1, COL_GRID);
    }
    if flags & BORDER_U != 0 {
        dr.rect(ox + 1, oy + 1, ts - 1, bw, COL_GRID);
    }
    if flags & BORDER_R != 0 {
        dr.rect(ox + ts - bw, oy + 1, bw, ts - 1, COL_GRID);
    }
    if flags & BORDER_D != 0 {
        dr.rect(ox + 1, oy + ts - bw, ts - 1, bw, COL_GRID);
    }
    if flags & BORDER_UL != 0 {
        dr.rect(ox + 1, oy + 1, bw, bw, COL_GRID);
    }
    if flags & BORDER_UR != 0 {
        dr.rect(ox + ts - bw, oy + 1, bw, bw, COL_GRID);
    }
    if flags & BORDER_DL != 0 {
        dr.rect(ox + 1, oy + ts - bw, bw, bw, COL_GRID);
    }
    if flags & BORDER_DR != 0 {
        dr.rect(ox + ts - bw, oy + ts - bw, bw, bw, COL_GRID);
    }

    if flags & CURSOR_SQ != 0 {
        let coff = ts / 8;
        dr.rect_outline(ox + coff, oy + coff, ts - coff * 2, ts - coff * 2, COL_CURSOR);
    }

    dr.unclip();
    dr.update(ox, oy, ts, ts);
}

/// What to draw in each square: its background, which says whether its
/// group is the right size, too large, or shut in too small; the cursor;
/// and the bold lines between groups that cannot be the same one.
fn square_flags(ds: &mut DrawState, state: &State, ui: &Ui, flashy: bool) -> Vec<i32> {
    let (w, h) = (ds.w as usize, ds.h as usize);
    let sz = w * h;
    let board = &state.board;

    make_dsf(&mut ds.dsf_scratch, board, w, h);

    // Work out where we're putting borders between the cells.
    ds.border_scratch.fill(0);
    for y in 0..h {
        for x in 0..w {
            for dx in 0..=1usize {
                let dy = 1 - dx;
                if x + dx >= w || y + dy >= h {
                    continue;
                }
                let (a, b) = (y * w + x, (y + dy) * w + x + dx);
                let (v1, v2) = (board[a], board[b]);
                let s1 = ds.dsf_scratch.size(a) as i32;
                let s2 = ds.dsf_scratch.size(b) as i32;
                if v1 != v2 && ((v1 != 0 && v2 != 0) || (v1 != 0 && s1 >= v1) || (v2 != 0 && s2 >= v2)) {
                    ds.border_scratch[a] |= if dx != 0 { 1 } else { 2 };
                }
            }
        }
    }

    // Which groups still have an empty square beside them. (The C goes
    // through the whole board to find this out for each square of a
    // group that is too small.)
    let mut open = vec![false; sz];
    for i in 0..sz {
        if board[i] == EMPTY {
            for k in 0..4 {
                if let Some(j) = neighbour(w, h, i, k) {
                    let root = ds.dsf_scratch.canonify(j);
                    open[root] = true;
                }
            }
        }
    }

    let bs = &ds.border_scratch;
    let mut out = vec![0; sz];
    for y in 0..h {
        for x in 0..w {
            let i = y * w + x;
            let v = board[i];
            let mut flags = 0;

            if flashy {
                // Clear all background flags.
            } else if ui.sel.as_ref().is_some_and(|sel| sel[i]) {
                flags |= HIGH_BG;
            } else if v != 0 {
                let size = ds.dsf_scratch.size(i) as i32;
                if size == v {
                    flags |= CORRECT_BG;
                } else if size > v || !open[ds.dsf_scratch.canonify(i)] {
                    flags |= ERROR_BG;
                }
            }
            if ui.cur_visible && x as i32 == ui.cur_x && y as i32 == ui.cur_y {
                flags |= CURSOR_SQ;
            }

            if x == 0 || bs[i - 1] & 1 != 0 {
                flags |= BORDER_L;
            }
            if y == 0 || bs[i - w] & 2 != 0 {
                flags |= BORDER_U;
            }
            if x == w - 1 || bs[i] & 1 != 0 {
                flags |= BORDER_R;
            }
            if y == h - 1 || bs[i] & 2 != 0 {
                flags |= BORDER_D;
            }
            if y > 0 && x > 0 && bs[i - w - 1] != 0 {
                flags |= BORDER_UL;
            }
            if y > 0 && x < w - 1 && (bs[i - w] & 1 != 0 || bs[i - w + 1] & 2 != 0) {
                flags |= BORDER_UR;
            }
            if y < h - 1 && x > 0 && (bs[i - 1] & 2 != 0 || bs[i + w - 1] & 1 != 0) {
                flags |= BORDER_DL;
            }
            if y < h - 1 && x < w - 1 && (bs[i + 1] & 2 != 0 || bs[i + w] & 1 != 0) {
                flags |= BORDER_DR;
            }

            if state.clues[i] == 0 {
                flags |= USER_COL;
            }
            out[i] = flags;
        }
    }
    out
}

fn draw_grid(dr: &mut Drawing, ds: &mut DrawState, state: &State, ui: &Ui, flashy: bool) {
    let flags = square_flags(ds, state, ui, flashy);
    for y in 0..ds.h {
        for x in 0..ds.w {
            let i = (y * ds.w + x) as usize;
            let v = state.board[i];
            if ds.v[i] != v || ds.flags[i] != flags[i] {
                draw_square(dr, ds, x, y, v, flags[i]);
                ds.v[i] = v;
                ds.flags[i] = flags[i];
            }
        }
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, phrase};
    let (w, h) = (state.par.w, state.par.h);
    let ts = ds.tilesize;
    let most = if w == 2 && h == 2 { 3 } else { w.max(h).min(9) };
    board.grid(h, w);
    for i in 0..(w * h) as usize {
        let (x, y) = (i as i32 % w, i as i32 / w);
        let n = state.board[i];
        let given = state.clues[i] != 0;
        let contents = match (n, given) {
            (0, _) => String::from("empty"),
            (_, true) => format!("given {n}"),
            (_, false) => format!("{n}"),
        };
        let selected = ui.sel.as_ref().is_some_and(|sel| sel[i]);
        // How its region stands is what was last drawn.
        let drawn = ds.flags.get(i).copied().unwrap_or(0);
        let text = phrase(&[
            &contents,
            if selected { "selected" } else { "" },
            if drawn & CORRECT_BG != 0 { "region complete" } else { "" },
            if drawn & ERROR_BG != 0 { "region too large" } else { "" },
        ]);
        let item = board.square(y, x, (ds.border() + x * ts, ds.border() + y * ts), ts, text);
        if given {
            continue;
        }
        // A click selects the square alone, and the key fills it.
        let middle = item.middle();
        let typed = |key: i32| [click(middle, ffi::LEFT_BUTTON).as_slice(), &[(-1, -1, key)]].concat();
        for k in 1..=most {
            item.action(format!("Enter {k}"), typed(b'0' as i32 + k));
        }
        if n != 0 {
            item.action("Clear", typed(8));
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Filling", State, DrawState, Ui, describe);

crate::export_game!(filling, Filling);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_filling: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_filling) }
    }

    const KEYS: &str = "0123456789\u{8}\u{1b}";

    fn params(text: &str) -> Params {
        let mut p = Filling::default_params();
        Filling::decode_params(&mut p, text.as_bytes());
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
            assert!(aux.is_null());
            let out = CStr::from_ptr(desc).to_str().unwrap().into();
            free(desc as *mut c_void);
            cref_random_free(rs);
            out
        })
    }

    /// The same from the Rust.
    fn rust_desc(text: &str, seed: &str) -> String {
        let p = params(text);
        assert_eq!(Filling::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Filling::new_desc(&p, &mut rs, false);
        assert_eq!(Filling::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        assert!(made.aux.is_none());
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

    fn rust_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        Filling::validate_desc(&params(text), desc).map(|e| e.to_str().unwrap().into())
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
        (make(c()), make(&filling))
    }

    fn game_of(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Filling::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Filling::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Filling::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("{mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            Move::Unused => panic!("unused"),
            Move::NoEffect => panic!("no effect"),
            Move::UiUpdate => panic!("only the display changed"),
        }
    }

    fn ui() -> Ui {
        Ui { sel: None, cur_x: 0, cur_y: 0, cur_visible: false, keydragging: false }
    }

    fn drawstate(state: &State) -> DrawState {
        let sz = state.board.len();
        DrawState {
            w: state.par.w,
            h: state.par.h,
            tilesize: 32,
            started: false,
            v: vec![-1; sz],
            flags: vec![-1; sz],
            dsf_scratch: Dsf::new_min(sz),
            border_scratch: vec![0; sz],
        }
    }

    /// A board from rows of digits, `.` for an empty square.
    fn board(rows: &[&str]) -> Vec<i32> {
        rows.iter().flat_map(|r| r.bytes().map(|c| if c == b'.' { 0 } else { (c - b'0') as i32 })).collect()
    }

    /// Whether every group of a full board has the size of its number.
    fn valid(board: &[i32], w: usize, h: usize) -> bool {
        let mut dsf = Dsf::new_min(w * h);
        make_dsf(&mut dsf, board, w, h);
        (0..w * h).all(|i| board[i] != 0 && board[i] == dsf.size(i) as i32)
    }

    fn solved(p: &str, desc: &str) -> Option<Vec<i32>> {
        let state = game_of(p, desc);
        let mut solver = Solver::new(state.par.w as usize, state.par.h as usize);
        solver.solve(&state.board).then(|| solver.board.clone())
    }

    // ---- Against the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [None, Some("9x7"), Some("13x9"), Some("17x13")] {
            for seed in 0..3 {
                compare(c(), &filling, p, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in [
            "1x1", "1x2", "2x1", "1x3", "1x9", "12x1", "2x2", "2x3", "3x2", "3x3", "4x4", "5x5", "4x9",
            "10x3", "6x6", "8x8", "7x12", "15x15", "20x12", "2x30", "28x1",
        ] {
            for seed in 0..2 {
                compare(c(), &filling, Some(p), &format!("other{seed}"), seed, 200, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("1x1", 2),
            ("1x2", 4),
            ("1x5", 10),
            ("9x1", 10),
            ("2x2", 20),
            ("2x3", 20),
            ("3x3", 30),
            ("4x4", 30),
            ("5x4", 30),
            ("6x6", 20),
            ("9x7", 12),
            ("8x10", 10),
            ("13x9", 8),
            ("17x13", 4),
            ("20x20", 1),
            ("3x40", 3),
            ("30x4", 3),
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
            "9x7",
            "5",
            "1",
            "1x1",
            "0",
            "0x5",
            "5x0",
            "-1x4",
            "4x-1",
            "x",
            "x5",
            "46341x46341",
            "5x5l",
            "30x30l",
            "7l",
            "0l",
            "65536x65536",
            "2147483647x1",
            "2147483647x2",
            "3x3x3",
            "7xx",
        ] {
            for full in [false, true] {
                let ours =
                    Filling::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
        assert_eq!(params("7"), Params { w: 7, h: 7 });
        assert_eq!(params("7x"), Params { w: 7, h: 0 });
        assert_eq!(Filling::encode_params(&params("12x5"), true), "12x5");
        assert_eq!(Filling::encode_params(&params("12x5"), false), "12x5");
    }

    #[test]
    fn validate_desc_matches_c() {
        for (p, desc) in [
            ("3x3", "i"),
            ("3x3", "h"),
            ("3x3", "j"),
            ("3x3", "333122122"),
            ("3x3", "3331221223"),
            ("3x3", "33312212"),
            ("3x3", "3a3b2c"),
            ("3x3", "0a0b0c"),
            ("3x3", "000000000"),
            ("3x3", "4h"),
            ("3x3", "h4"),
            ("3x3", "A"),
            ("3x3", "3 3"),
            ("3x3", "3-3"),
            ("3x3", ""),
            ("3x3", "z"),
            ("2x2", "3331"),
            ("2x2", "4c"),
            ("2x2", "d"),
            ("1x1", "1"),
            ("1x1", "3"),
            ("1x1", "4"),
            ("1x1", "a"),
            ("5x5", "y"),
            ("5x5", "5x"),
            ("5x5", "6x"),
            ("6x5", "zd"),
            ("6x5", "z6c"),
            ("6x5", "z7c"),
            ("9x9", "9zzzb"),
            ("9x9", "zzzc"),
            ("9x9", "zzzd"),
            ("12x9", "9zzzzc"),
        ] {
            assert_eq!(
                rust_validate_desc(p, desc.as_bytes()),
                c_validate_desc(p, desc.as_bytes()),
                "{p} {desc}"
            );
        }
    }

    #[test]
    fn no_number_above_nine_whatever_the_size() {
        // (This is where the C was put right: it took `:` for 10 on a
        // grid that large, and so on up.)
        for p in ["12x9", "40x3", "100x100"] {
            let mut desc = vec![b'9'];
            desc.extend(core::iter::repeat_n(b'z', 400));
            let sz = params(p).w * params(p).h;
            desc.truncate(1 + (sz as usize - 1) / 26);
            let rest = (sz as usize - 1) % 26;
            if rest != 0 {
                desc.push(b'a' - 1 + rest as u8);
            }
            assert_eq!(rust_validate_desc(p, &desc), None, "{p}");
            assert_eq!(c_validate_desc(p, &desc), None, "{p}");
            for bad in [b':', b';', b'=', b'{', 0x80, 0xff] {
                desc[0] = bad;
                let ours = Filling::validate_desc(&params(p), &desc).unwrap().to_bytes().to_vec();
                let mut want = b"Invalid character '".to_vec();
                want.push(bad);
                want.extend(b"' in game description");
                assert_eq!(ours, want, "{p}");
                if bad < 0x80 {
                    assert_eq!(c_validate_desc(p, &desc), Some(String::from_utf8(want).unwrap()));
                }
            }
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        for (p, desc) in [
            // Nothing given: nothing can be worked out.
            ("3x3", "i"),
            ("1x3", "c"),
            ("2x2", "d"),
            // Everything given.
            ("3x3", "333122122"),
            ("2x2", "3331"),
            ("1x1", "1"),
            // Given wrongly: too many 2s together, a 1 beside a 1.
            ("3x3", "222222222"),
            ("3x3", "11g"),
            // A number the grid has no room for.
            ("1x1", "3"),
            ("2x2", "3c"),
            ("1x4", "4c"),
            ("1x4", "3c"),
            ("1x4", "a3b"),
            ("3x3", "3c3d"),
            ("9x2", "9q"),
            ("3x3", "d1d"),
            ("4x4", "4o"),
            ("4x4", "2c3c2g"),
            ("5x5", "5d4e3e2d1b"),
            ("5x5", "1a1a1j1a1a1e"),
            // Zeros are empty squares too.
            ("3x3", "303000000"),
            ("6x5", "zd"),
            ("6x5", "z6c"),
        ] {
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None, "{p} {desc}");
            for script in 0..4 {
                let (mut a, mut b) = sessions_with_desc(p, desc);
                let what = format!("{p}:{desc} script {script}");
                assert_same(&what, &a.transcript(), &b.transcript());
                a.run(script, 120, KEYS);
                b.run(script, 120, KEYS);
                assert_same(&what, &a.transcript(), &b.transcript());
                a.solve();
                b.solve();
                assert_same(&what, &a.transcript(), &b.transcript());
                a.run(script + 10, 60, KEYS);
                b.run(script + 10, 60, KEYS);
                assert_same(&what, &a.transcript(), &b.transcript());
                assert_eq!(a.status(), b.status(), "{what}");
            }
        }
    }

    #[test]
    fn solving_matches_c_straight_away_and_after_play() {
        for (p, seed) in [("3x3", "a"), ("5x5", "b"), ("9x7", "c"), ("13x9", "d"), ("1x9", "e"), ("2x2", "f")]
        {
            for script in 0..3 {
                let mut a = Session::new(c(), Some(p), seed);
                let mut b = Session::new(&filling, Some(p), seed);
                a.run(script, script as i32 * 40, KEYS);
                b.run(script, script as i32 * 40, KEYS);
                a.solve();
                b.solve();
                assert_same(&format!("{p} {seed} {script}"), &a.transcript(), &b.transcript());
                assert_eq!(a.status(), b.status());
                a.run(script + 5, 40, KEYS);
                b.run(script + 5, 40, KEYS);
                assert_same(&format!("{p} {seed} {script} after"), &a.transcript(), &b.transcript());
            }
        }
    }

    // ---- Parameters and keys ----

    #[test]
    fn presets_and_configuration() {
        assert_eq!(Filling::default_params(), Params { w: 13, h: 9 });
        let names: Vec<String> = (0..).map_while(Filling::fetch_preset).map(|(n, _)| n).collect();
        assert_eq!(names, ["9x7", "13x9", "17x13"]);
        assert!(Filling::fetch_preset(-1).is_none());
        let cfg = Filling::configure(&params("12x5"));
        assert!(
            matches!(&cfg[0], ConfigItem::String { name, value, .. } if *name == c"Width" && value == "12")
        );
        assert!(
            matches!(&cfg[1], ConfigItem::String { name, value, .. } if *name == c"Height" && value == "5")
        );
    }

    #[test]
    fn keys_are_all_the_digits_and_backspace() {
        for p in ["2x2", "9x7", "30x30"] {
            let (keys, arrows) = Filling::request_keys(&params(p));
            assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT_RIGHT);
            let buttons: String = keys.iter().map(|k| char::from_u32(k.button as u32).unwrap()).collect();
            assert_eq!(buttons, "1234567890\u{8}");
            assert!(keys.iter().all(|k| k.label.is_none() && !k.needs_arrows));
        }
    }

    // ---- Descriptions ----

    #[test]
    fn runs_of_empty_squares_are_letters() {
        let run = |n: usize| {
            let mut s = String::new();
            encode_run(&mut s, n);
            s
        };
        assert_eq!(run(0), "");
        assert_eq!(run(1), "a");
        assert_eq!(run(26), "z");
        assert_eq!(run(27), "za");
        assert_eq!(run(52), "zz");
        assert_eq!(run(53), "zza");

        let state = game_of("6x5", "z6c");
        assert_eq!(state.board.iter().position(|&n| n != 0), Some(26));
        assert_eq!(state.board[26], 6);
        assert_eq!(*state.clues, state.board);
        assert!(!state.completed && !state.cheated);
    }

    #[test]
    fn every_kind_of_description_error_is_reported() {
        let err = |p: &str, d: &str| rust_validate_desc(p, d.as_bytes());
        assert_eq!(err("3x3", "i"), None);
        assert_eq!(err("3x3", "h").unwrap(), "Not enough data to fill grid");
        assert_eq!(err("3x3", "j").unwrap(), "Too much data to fit in grid");
        assert_eq!(err("3x3", "4h").unwrap(), "Invalid character '4' in game description");
        assert_eq!(err("3x3", "h!").unwrap(), "Invalid character '!' in game description");
        // The message is for the latest one.
        assert_eq!(err("3x3", "hQ").unwrap(), "Invalid character 'Q' in game description");
        // 2x2 may have a 3, and a grid of any size.
        assert_eq!(err("2x2", "3c"), None);
        assert_eq!(err("1x1", "3"), None);
        assert_eq!(err("4x1", "4c"), None);
        assert_eq!(err("4x1", "5c").unwrap(), "Invalid character '5' in game description");
        assert_eq!(err("9x1", "9h"), None);
    }

    // ---- Generation ----

    #[test]
    fn made_boards_are_valid_with_no_number_too_great() {
        let mut rs = RandomState::new(b"boards");
        for (w, h) in
            [(1, 1), (1, 2), (2, 1), (1, 7), (2, 2), (3, 3), (5, 4), (9, 7), (13, 9), (20, 15), (2, 40)]
        {
            for _ in 0..8 {
                let mut board = vec![0; w * h];
                make_board(&mut board, w, h, false, &mut rs);
                assert!(valid(&board, w, h), "{w}x{h} {board:?}");
                assert!(board.iter().all(|&n| n <= maxsize(w as i32, h as i32)));
            }
        }
        assert_eq!(maxsize(1, 1), 3);
        assert_eq!(maxsize(2, 2), 3);
        assert_eq!(maxsize(5, 4), 5);
        assert_eq!(maxsize(4, 9), 9);
        assert_eq!(maxsize(40, 2), 9);
    }

    #[test]
    fn single_squares_are_joined_on_where_they_can_be() {
        // The 1 can join the 2s (making three 3s), there being no other
        // 3 beside them.
        let mut b = board(&["122", "444", "4.."]);
        b[7] = 5;
        b[8] = 5;
        merge_ones(&mut b[..6], 3, 2);
        assert_eq!(b[..6], board(&["333", "444"])[..]);

        // Here it joins the 4s below, the first way open to it.
        let mut b = board(&["12233", "44443"]);
        merge_ones(&mut b, 5, 2);
        assert_eq!(b, board(&["52233", "55553"]));

        // Here it cannot join anything: with the 2s it would make a
        // group of 3 beside the 3s, and the 3s are as large as a group
        // gets on this grid.
        let mut b = board(&["122", "333"]);
        merge_ones(&mut b, 3, 2);
        assert_eq!(b, board(&["122", "333"]));

        // A 1 with nowhere to go at all.
        let mut b = board(&["1"]);
        merge_ones(&mut b, 1, 1);
        assert_eq!(b, [1]);

        // No group grows past the limit for the grid (3 here).
        let mut b = board(&["1333"]);
        merge_ones(&mut b[..3], 3, 1);
        assert_eq!(b, board(&["1333"]));
    }

    #[test]
    fn regions_are_listed_whole() {
        let b = board(&["2233", "2123", "2222"]);
        let mut list = Vec::new();
        let mut seen = vec![false; 12];
        // The 2s, from any of them; none is beside a 9.
        assert!(region(&b, 4, 3, 0, 2, 9, &mut list, &mut seen));
        list.sort();
        assert_eq!(list, [0, 1, 4, 6, 8, 9, 10, 11]);
        // They are beside a 1 and a 3.
        assert!(!region(&b, 4, 3, 8, 2, 1, &mut list, &mut seen));
        assert!(!region(&b, 4, 3, 8, 2, 3, &mut list, &mut seen));
        // The square asked about counts as holding the number, whatever
        // it holds.
        assert!(region(&b, 4, 3, 5, 3, 9, &mut list, &mut seen));
        assert_eq!(list, [5]);
        assert!(seen.iter().all(|&s| !s));
    }

    #[test]
    fn generated_puzzles_can_be_solved() {
        for (p, seeds) in
            [("3x3", 10), ("4x4", 10), ("5x5", 8), ("7x6", 5), ("9x7", 4), ("13x9", 2), ("1x8", 5)]
        {
            let par = params(p);
            let (w, h) = (par.w as usize, par.h as usize);
            for seed in 0..seeds {
                let desc = rust_desc(p, &format!("gen{seed}"));
                let state = game_of(p, &desc);
                let answer = solved(p, &desc).unwrap_or_else(|| panic!("{p} {desc} not solved"));
                assert!(valid(&answer, w, h), "{p} {desc}");
                // (Not every clue is needed, as it happens: one that
                // could not be spared when it was tried may be spare
                // once others have gone. Nor does the C do better.)
                for i in 0..w * h {
                    assert!(state.board[i] == 0 || answer[i] == state.board[i]);
                }
                // Solve gives that answer.
                let mv = Filling::solve(&state, &state, None).unwrap();
                let done = played(&state, &mv);
                assert_eq!(done.board, answer);
                assert!(done.completed && done.cheated);
            }
        }
    }

    #[test]
    fn large_grids_are_made_and_solved() {
        for p in ["20x20", "24x16", "26x20"] {
            let desc = rust_desc(p, "large");
            let par = params(p);
            let answer = solved(p, &desc).unwrap();
            assert!(valid(&answer, par.w as usize, par.h as usize));
        }
    }

    // ---- Solver ----

    /// `has_room` as the C has it: flood, counting down.
    fn plain_has_room(board: &[i32], w: usize, h: usize, i: usize, blocked: usize) -> bool {
        fn flood(board: &mut [i32], w: usize, h: usize, i: usize, n: i32, c: &mut i32) {
            if board[i] == EMPTY {
                board[i] = -1000;
            } else if board[i] == n {
                board[i] = -n;
            } else {
                return;
            }
            *c -= 1;
            if *c == 0 {
                return;
            }
            for k in 0..4 {
                if let Some(idx) = neighbour(w, h, i, k) {
                    flood(board, w, h, idx, n, c);
                    if *c == 0 {
                        return;
                    }
                }
            }
        }
        let mut copy = board.to_vec();
        copy[blocked] = -2000;
        let mut n = board[i];
        flood(&mut copy, w, h, i, board[i], &mut n);
        n == 0
    }

    /// `learn_critical_square` as the C has it: every empty square of
    /// the board tried against every group.
    fn plain_critical_square(s: &mut Solver) -> bool {
        let (w, h) = (s.w, s.h);
        let mut learn = false;
        for i in 0..w * h {
            if s.board[i] == EMPTY || i != s.dsf.canonify(i) {
                continue;
            }
            let slack = s.board[i] - s.dsf.size(i) as i32;
            if slack == 0 {
                continue;
            }
            for j in 0..w * h {
                if s.board[j] != EMPTY {
                    continue;
                }
                let (jx, jy) = ((j % w) as i32, (j / w) as i32);
                let mut k = i;
                loop {
                    let (kx, ky) = ((k % w) as i32, (k / w) as i32);
                    if (kx - jx).abs() + (ky - jy).abs() <= slack {
                        break;
                    }
                    k = s.connected[k];
                    if i == k {
                        break;
                    }
                }
                if i == k {
                    continue;
                }
                if plain_has_room(&s.board, w, h, i, j) {
                    continue;
                }
                s.nempty -= 1;
                s.board[j] = s.board[i];
                s.filled_square(j);
                learn = true;
            }
        }
        learn
    }

    /// A valid board with some of its squares emptied.
    fn holed(w: usize, h: usize, rs: &mut RandomState, keep_in: u32) -> Vec<i32> {
        let mut b = vec![0; w * h];
        make_board(&mut b, w, h, false, rs);
        for n in b.iter_mut() {
            if rs.upto(keep_in as _) != 0 {
                *n = 0;
            }
        }
        b
    }

    #[test]
    fn room_to_grow_is_judged_as_the_c_judges_it() {
        let mut rs = RandomState::new(b"room");
        let mut yes = 0;
        let mut no = 0;
        for (w, h) in [(1, 6), (3, 3), (5, 4), (8, 8), (12, 7)] {
            for round in 0..30 {
                let b = holed(w, h, &mut rs, 2 + round % 3);
                let mut s = Solver::new(w, h);
                s.init(&b);
                for i in 0..w * h {
                    if b[i] == EMPTY {
                        continue;
                    }
                    for blocked in 0..w * h {
                        if b[blocked] != EMPTY {
                            continue;
                        }
                        let ours = s.has_room(i, blocked);
                        assert_eq!(ours, plain_has_room(&b, w, h, i, blocked), "{w}x{h} {b:?} {i} {blocked}");
                        if ours {
                            yes += 1;
                        } else {
                            no += 1;
                        }
                    }
                }
                assert_eq!(s.board, b);
            }
        }
        assert!(yes > 1000 && no > 100, "{yes} {no}");
    }

    #[test]
    fn critical_squares_are_found_as_the_c_finds_them() {
        let mut rs = RandomState::new(b"critical");
        let mut learnt = 0;
        for (w, h) in [(1, 7), (4, 4), (6, 5), (9, 9), (14, 8), (3, 20)] {
            for round in 0..60 {
                let b = holed(w, h, &mut rs, 2 + round % 4);
                let mut ours = Solver::new(w, h);
                ours.init(&b);
                let mut plain = Solver::new(w, h);
                plain.init(&b);
                // (Again and again, as the groups grow.)
                loop {
                    let a = ours.learn_critical_square();
                    let p = plain_critical_square(&mut plain);
                    assert_eq!(ours.board, plain.board, "{w}x{h} {b:?}");
                    assert_eq!(ours.nempty, plain.nempty);
                    assert_eq!(a, p);
                    if !a {
                        break;
                    }
                    learnt += 1;
                }
            }
        }
        assert!(learnt > 5, "{learnt}");
    }

    #[test]
    fn a_group_with_one_way_to_grow_grows_that_way() {
        // The 3 can only go right; and then right again.
        let b = board(&["3..", "1.."]);
        let mut s = Solver::new(3, 2);
        s.init(&b);
        assert!(s.learn_blocked_expansion());
        assert_eq!(s.board[..3], [3, 3, 0]);
        // Now it could go right or down.
        assert!(!s.learn_blocked_expansion());
        assert_eq!(s.nempty, 3);
        // Two squares of a group count as one group afterwards.
        assert_eq!(s.dsf.size(0), 2);
        assert_eq!(s.connected[s.connected[0]], 0);
    }

    #[test]
    fn a_square_nothing_can_reach_is_a_one() {
        // The end square is shut in by a complete group: a 1.
        let b = board(&[".22"]);
        let mut s = Solver::new(3, 1);
        s.init(&b);
        assert!(s.learn_expand_or_one());
        assert_eq!(s.board, [1, 2, 2]);
        assert!(!s.learn_expand_or_one());

        // An empty square that a group cannot do without is that
        // group's.
        let b = board(&["2.1"]);
        let mut s = Solver::new(3, 1);
        s.init(&b);
        assert!(s.learn_expand_or_one());
        assert_eq!(s.board, [2, 2, 1]);
        assert_eq!(s.nempty, 0);
    }

    #[test]
    fn a_square_only_one_number_fits_is_filled() {
        // An empty square beside a 1 and beside complete 2s can be
        // neither, and nothing larger has room: nothing is left for it,
        // and nothing is learnt.
        let b = board(&["22", ".1"]);
        let mut s = Solver::new(2, 2);
        s.init(&b);
        assert!(!s.learn_bitmap_deductions());
        assert_eq!(s.bm[2], 0);

        // Two empty squares shut in by complete 3s, one of them beside
        // a 1: that one can only be a 2 (there is no room for more, and
        // it cannot be 1). The other could still be a 1 as far as this
        // goes; the 2 having only one way to grow settles it.
        let b = board(&["333", "1..", "333"]);
        let mut s = Solver::new(3, 3);
        s.init(&b);
        assert!(s.learn_bitmap_deductions());
        assert_eq!(s.board, board(&["333", "12.", "333"]));
        assert_eq!(s.bm[5], 1 << 1 | 1 << 2);
        assert!(s.learn_blocked_expansion());
        assert_eq!(s.board, board(&["333", "122", "333"]));
        assert_eq!(s.nempty, 0);
    }

    #[test]
    fn solver_says_when_it_cannot_finish() {
        assert_eq!(solved("2x2", "3331"), Some(vec![3, 3, 3, 1]));
        assert_eq!(solved("2x2", "3b1"), Some(vec![3, 3, 3, 1]));
        assert_eq!(solved("1x1", "a"), Some(vec![1]));
        assert_eq!(solved("3x3", "i"), None);
        assert_eq!(solved("1x3", "c"), None);

        // Solve fills in what could be worked out, even if that is
        // nothing, and the board counts as solved for the player.
        let stuck = game_of("3x3", "i");
        assert_eq!(Filling::solve(&stuck, &stuck, None).unwrap(), "s000000000");
        let partly = game_of("4x1", "3b1");
        assert_eq!(solved("4x1", "3b1"), Some(vec![3, 3, 3, 1]));
        let partly_mv = Filling::solve(&partly, &partly, None).unwrap();
        assert_eq!(partly_mv, "s3331");
        let after = played(&stuck, "s000000000");
        assert!(after.cheated && !after.completed);
        // An answer handed over is used as it is.
        assert_eq!(Filling::solve(&stuck, &stuck, Some(b"s333122122")).unwrap(), "s333122122");
        // It is the puzzle as set that is solved, not the board as
        // played.
        let state = game_of("2x2", "3b1");
        let wrong = played(&state, "1_2");
        assert_eq!(Filling::solve(&state, &wrong, None).unwrap(), "s3331");
    }

    // ---- Moves ----

    #[test]
    fn numbers_go_in_and_finish_the_puzzle() {
        let state = game_of("1x3", "c");
        let one = played(&state, "0,2_3");
        assert_eq!(one.board, [3, 0, 3]);
        assert!(!one.completed);
        let two = played(&one, "1_3");
        assert!(two.completed && !two.cheated);
        assert_eq!(Filling::status(&two), 1);
        assert_eq!(Filling::status(&one), 0);
        // Once complete, always complete.
        let undone = played(&two, "1_0");
        assert_eq!(undone.board, [3, 0, 3]);
        assert!(undone.completed);

        // Other ways of filling the same grid.
        assert!(played(&state, "0_1").board == [1, 0, 0]);
        assert!(played(&played(&state, "0,1_2"), "2_1").completed);
        assert!(!played(&played(&state, "0,1_2"), "2_2").completed);
        assert!(!played(&state, "0,1,2_1").completed);

        let mut ui = ui();
        assert_eq!(Filling::flash_length(&one, &two, 1, &mut ui), FLASH_TIME);
        assert_eq!(Filling::flash_length(&two, &undone, 1, &mut ui), 0.0);
        assert!(Filling::changed_state(&mut ui, Some(&one), &two));
        assert!(!Filling::changed_state(&mut ui, Some(&two), &undone));
        assert!(!Filling::changed_state(&mut ui, None, &two));
    }

    #[test]
    fn solving_does_not_flash() {
        let state = game_of("2x2", "3b1");
        let done = played(&state, "s3331");
        assert!(done.completed && done.cheated);
        let mut ui = ui();
        assert_eq!(Filling::flash_length(&state, &done, 1, &mut ui), 0.0);
        assert!(!Filling::changed_state(&mut ui, Some(&state), &done));
        // A wrong answer is taken as given.
        let wrong = played(&state, "s3311");
        assert!(wrong.cheated && !wrong.completed);
    }

    #[test]
    fn moves_that_make_no_sense_are_refused() {
        let state = game_of("1x3", "c");
        for mv in [
            "", "s", "s33", "s3333", "0", "0_", "_3", "0_10", "0_-1", "3_1", "-1_1", "0,_1", "0;1_1", "0_1x",
            "x_1", "0,3_1", "0 1_1",
        ] {
            assert!(Filling::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // Numbers are read as the C's strtol reads them.
        assert_eq!(played(&state, " 1_ 2").board, [0, 2, 0]);
        assert_eq!(played(&state, "+1_+2").board, [0, 2, 0]);
        assert_eq!(played(&state, "0x2_0x3").board, [0, 0, 3]);
        assert_eq!(played(&state, "02_07").board, [0, 0, 7]);
        assert_eq!(played(&state, "0_9").board, [9, 0, 0]);
        // Whatever follows the number put in is not looked at... it is.
        assert!(Filling::execute_move(&state, b"0_1_2").is_none());

        assert_eq!(strtol(b"12,3"), Some((12, &b",3"[..])));
        assert_eq!(strtol(b"-7_"), Some((-7, &b"_"[..])));
        assert_eq!(strtol(b"0x"), Some((0, &b"x"[..])));
        assert_eq!(strtol(b"0X1f!"), Some((31, &b"!"[..])));
        assert_eq!(strtol(b"010"), Some((8, &b""[..])));
        assert_eq!(strtol(b"08"), Some((0, &b"8"[..])));
        assert_eq!(strtol(b""), None);
        assert_eq!(strtol(b"-"), None);
        assert_eq!(strtol(b"99999999999999999999999").unwrap().0, i64::MAX);
    }

    // ---- Mouse and keys ----

    /// A tap in the middle of square (x, y) at tile size 32.
    fn at(x: i32, y: i32) -> (i32, i32) {
        (16 + x * 32 + 16, 16 + y * 32 + 16)
    }

    #[test]
    fn a_tap_selects_and_a_drag_selects_more() {
        let state = game_of("3x2", "3e");
        let ds = drawstate(&state);
        let mut ui = ui();
        let press = |ui: &mut Ui, x: i32, y: i32, button: i32| {
            let (px, py) = at(x, y);
            Filling::interpret_move(&state, ui, Some(&ds), px, py, button)
        };

        assert!(matches!(press(&mut ui, 1, 0, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!(ui.sel.as_deref(), Some(&[false, true, false, false, false, false][..]));
        assert_eq!((ui.cur_x, ui.cur_y), (1, 0));
        press(&mut ui, 2, 0, ffi::LEFT_DRAG);
        press(&mut ui, 2, 1, ffi::LEFT_DRAG);
        assert_eq!(ui.sel.as_deref(), Some(&[false, true, true, false, false, true][..]));
        // Off the grid: nothing more, and the cursor stays.
        press(&mut ui, 3, 1, ffi::LEFT_DRAG);
        press(&mut ui, -1, -1, ffi::LEFT_DRAG);
        assert_eq!((ui.cur_x, ui.cur_y), (2, 1));
        assert_eq!(ui.sel.as_ref().unwrap().iter().filter(|&&s| s).count(), 3);

        // A number goes into all of them, and the selection goes.
        let mv = made(Filling::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b'3' as i32));
        assert_eq!(mv, "1,2,5_3");
        assert!(ui.sel.is_none());

        // A clue cannot be selected, but the tap still starts afresh.
        press(&mut ui, 1, 1, ffi::LEFT_BUTTON);
        press(&mut ui, 0, 0, ffi::LEFT_BUTTON);
        assert_eq!(ui.sel.as_deref(), Some(&[false; 6][..]));
        // A number then changes nothing but the selection.
        assert!(matches!(
            Filling::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b'2' as i32),
            Move::UiUpdate
        ));
        assert!(ui.sel.is_none());
        // With nothing selected and no cursor, nothing at all.
        assert!(matches!(
            Filling::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b'2' as i32),
            Move::NoEffect
        ));

        // A tap off the grid clears the selection.
        press(&mut ui, 1, 1, ffi::LEFT_BUTTON);
        press(&mut ui, 5, 5, ffi::LEFT_BUTTON);
        assert!(ui.sel.is_none());
        // The right button does the same as the left.
        press(&mut ui, 1, 1, ffi::RIGHT_BUTTON);
        assert!(ui.sel.as_ref().unwrap()[4]);
    }

    #[test]
    fn only_squares_that_would_change_are_in_the_move() {
        let state = played(&game_of("3x2", "3e"), "1,2_2");
        let ds = drawstate(&state);
        let mut ui = ui();
        ui.sel = Some(vec![true; 6]);
        // Not the clue, not the two that are 2 already.
        assert_eq!(made(Filling::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b'2' as i32)), "3,4,5_2");
        ui.sel = Some(vec![true; 6]);
        // 0 and Backspace empty them.
        assert_eq!(made(Filling::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b'0' as i32)), "1,2_0");
        ui.sel = Some(vec![true; 6]);
        assert_eq!(made(Filling::interpret_move(&state, &mut ui, Some(&ds), 0, 0, 8)), "1,2_0");
    }

    #[test]
    fn numbers_too_great_for_the_grid_are_not_keys() {
        let key = |p: &str, desc: &str, k: u8| {
            let state = game_of(p, desc);
            let mut ui = ui();
            ui.sel = Some(vec![true; state.board.len()]);
            Filling::interpret_move(&state, &mut ui, None, 0, 0, k as i32)
        };
        assert!(matches!(key("3x2", "f", b'3'), Move::Make(_)));
        assert!(matches!(key("3x2", "f", b'4'), Move::Unused));
        // 2x2 has 3.
        assert!(matches!(key("2x2", "d", b'3'), Move::Make(_)));
        assert!(matches!(key("2x2", "d", b'4'), Move::Unused));
        assert!(matches!(key("1x1", "a", b'1'), Move::Make(_)));
        assert!(matches!(key("1x1", "a", b'2'), Move::Unused));
        assert!(matches!(key("12x1", "l", b'9'), Move::Make(_)));
        assert!(matches!(key("3x2", "f", b'a'), Move::Unused));
        assert!(matches!(key("3x2", "f", b' '), Move::Unused));
        // The selection is still there after a key that is not one.
        let state = game_of("3x2", "f");
        let mut ui = ui();
        ui.sel = Some(vec![true; 6]);
        Filling::interpret_move(&state, &mut ui, None, 0, 0, b'7' as i32);
        assert!(ui.sel.is_some());
    }

    #[test]
    fn the_cursor_moves_selects_and_drags() {
        let state = game_of("3x2", "3e");
        let mut ui = ui();
        let key = |ui: &mut Ui, button: i32| Filling::interpret_move(&state, ui, None, 0, 0, button);

        // The first press of select only shows the cursor.
        assert!(matches!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert!(ui.cur_visible && !ui.keydragging && ui.sel.is_none());
        assert_eq!(
            Filling::cursor_location(&ui, &drawstate(&state), &state, &state.par),
            Some((16, 16, 32, 32))
        );

        // An arrow moves it (even when it was hidden).
        key(&mut ui, ffi::CURSOR_RIGHT);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 0));
        // It stops at the edges.
        key(&mut ui, ffi::CURSOR_UP);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 0));

        // A number goes in under the cursor.
        assert_eq!(made(key(&mut ui, b'2' as i32)), "1_2");
        // On a clue it does nothing.
        key(&mut ui, ffi::CURSOR_LEFT);
        assert!(matches!(key(&mut ui, b'2' as i32), Move::NoEffect));

        // Select starts a drag: squares passed over are selected (but
        // not clues).
        key(&mut ui, ffi::CURSOR_SELECT);
        assert!(ui.keydragging);
        assert_eq!(ui.sel.as_deref(), Some(&[false; 6][..]));
        assert_eq!(Filling::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"Stop");
        key(&mut ui, ffi::CURSOR_DOWN);
        key(&mut ui, ffi::CURSOR_RIGHT);
        assert_eq!(ui.sel.as_deref(), Some(&[false, false, false, true, true, false][..]));
        // Select again stops it, keeping the selection.
        key(&mut ui, ffi::CURSOR_SELECT);
        assert!(!ui.keydragging);
        assert_eq!(Filling::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"Multiselect");
        key(&mut ui, ffi::CURSOR_RIGHT);
        assert_eq!(ui.sel.as_ref().unwrap().iter().filter(|&&s| s).count(), 2);

        // The other select key turns one square on or off.
        assert_eq!(Filling::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"Select");
        key(&mut ui, ffi::CURSOR_SELECT2);
        assert!(ui.sel.as_ref().unwrap()[5]);
        assert_eq!(Filling::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"Deselect");
        key(&mut ui, ffi::CURSOR_SELECT2);
        assert!(!ui.sel.as_ref().unwrap()[5]);

        // Escape drops the selection.
        assert!(matches!(key(&mut ui, 27), Move::UiUpdate));
        assert!(ui.sel.is_none());
        // With none, the label is still to be had (the C looked in a
        // selection that was not there).
        assert_eq!(Filling::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"Select");
        // Turning the only selected square off leaves no selection.
        key(&mut ui, ffi::CURSOR_SELECT2);
        assert!(ui.sel.is_some());
        key(&mut ui, ffi::CURSOR_SELECT2);
        assert!(ui.sel.is_none());

        // No label on a clue, nor for other keys, nor without a cursor.
        ui.cur_x = 0;
        ui.cur_y = 0;
        assert_eq!(Filling::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"");
        assert_eq!(Filling::current_key_label(&ui, &state, b'1' as i32), c"");
        ui.cur_visible = false;
        assert_eq!(Filling::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"");
        assert_eq!(Filling::cursor_location(&ui, &drawstate(&state), &state, &state.par), None);

        // A drag in progress ends when a number goes in or the state
        // changes.
        ui.cur_visible = true;
        ui.cur_x = 1;
        key(&mut ui, ffi::CURSOR_SELECT);
        assert!(ui.keydragging);
        key(&mut ui, b'1' as i32);
        assert!(!ui.keydragging);
        key(&mut ui, ffi::CURSOR_SELECT);
        Filling::changed_state(&mut ui, Some(&state), &state);
        assert!(!ui.keydragging && ui.sel.is_none());

        Filling::set_cursor_visibility(&mut ui, false);
        assert!(!ui.cur_visible);
    }

    // ---- Text and drawing ----

    #[test]
    fn text_shows_the_numbers_in_a_fence() {
        let state = played(&game_of("3x2", "3e"), "4_2");
        assert_eq!(
            Filling::text_format(&state),
            "+---+---+---+\n\
             | 3 |   |   |\n\
             +---+---+---+\n\
             |   | 2 |   |\n\
             +---+---+---+\n"
        );
        assert_eq!(Filling::text_format(&game_of("1x1", "a")), "+---+\n|   |\n+---+\n");
    }

    #[test]
    fn the_board_is_squares_with_half_a_square_round_it() {
        assert_eq!(Filling::compute_size(&params("9x7"), 32, None), (320, 256));
        assert_eq!(Filling::compute_size(&params("1x1"), 10, None), (20, 20));
        let state = game_of("3x2", "f");
        let ds = drawstate(&state);
        assert_eq!((ds.border(), ds.border_width()), (16, 1));
        let mut big = drawstate(&state);
        big.tilesize = 100;
        assert_eq!((big.border(), big.border_width()), (50, 3));
    }

    #[test]
    fn groups_are_shaded_by_whether_they_are_the_right_size() {
        // 3 3 . / 2 2 2: the 3s are short with room to grow, the 2s
        // are too many.
        let state = played(&played(&game_of("3x2", "3e"), "1_3"), "3,4,5_2");
        let mut ds = drawstate(&state);
        let mut ui = ui();
        let f = square_flags(&mut ds, &state, &ui, false);
        assert_eq!(f[0] & (CORRECT_BG | ERROR_BG), 0);
        assert_eq!(f[1] & (CORRECT_BG | ERROR_BG), 0);
        assert_eq!(f[2] & (CORRECT_BG | ERROR_BG | HIGH_BG), 0);
        for i in 3..6 {
            assert_eq!(f[i] & (CORRECT_BG | ERROR_BG), ERROR_BG);
        }
        // Clues are in one colour and the player's numbers in another.
        assert_eq!(f[0] & USER_COL, 0);
        assert!((1..6).all(|i| f[i] & USER_COL != 0));

        // With the last square a 1, the 3s are shut in too small.
        let shut = played(&state, "2_1");
        let f = square_flags(&mut ds, &shut, &ui, false);
        assert_eq!(f[0] & (CORRECT_BG | ERROR_BG), ERROR_BG);
        assert_eq!(f[1] & (CORRECT_BG | ERROR_BG), ERROR_BG);
        assert_eq!(f[2] & (CORRECT_BG | ERROR_BG), CORRECT_BG);

        // A selected square is highlighted in place of all that, and
        // the flash clears every background.
        ui.sel = Some(vec![false, true, false, false, false, false]);
        let f = square_flags(&mut ds, &shut, &ui, false);
        assert_eq!(f[1] & (CORRECT_BG | ERROR_BG | HIGH_BG), HIGH_BG);
        let f = square_flags(&mut ds, &shut, &ui, true);
        assert!(f.iter().all(|&f| f & (CORRECT_BG | ERROR_BG | HIGH_BG) == 0));

        // The cursor.
        ui.cur_visible = true;
        ui.cur_x = 2;
        ui.cur_y = 1;
        let f = square_flags(&mut ds, &shut, &ui, false);
        assert_eq!(f.iter().position(|&f| f & CURSOR_SQ != 0), Some(5));
    }

    #[test]
    fn bold_lines_part_groups_that_cannot_be_one() {
        // 3 . . / 2 2 .
        let state = played(&game_of("3x2", "3e"), "3,4_2");
        let mut ds = drawstate(&state);
        let f = square_flags(&mut ds, &state, &ui(), false);
        // The outside of the grid is always bold.
        assert_eq!(f[0] & (BORDER_L | BORDER_U), BORDER_L | BORDER_U);
        assert_eq!(f[5] & (BORDER_R | BORDER_D), BORDER_R | BORDER_D);
        // Between the 3 and the 2 below it: different numbers.
        assert!(f[0] & BORDER_D != 0 && f[3] & BORDER_U != 0);
        // Between the 3 and the empty square beside it: nothing yet.
        assert!(f[0] & BORDER_R == 0 && f[1] & BORDER_L == 0);
        // Between the complete 2s and the empty squares round them.
        assert!(f[4] & BORDER_R != 0 && f[5] & BORDER_L != 0);
        assert!(f[4] & BORDER_U != 0 && f[1] & BORDER_D != 0);
        // Not between the two 2s.
        assert!(f[3] & BORDER_R == 0 && f[4] & BORDER_L == 0);
        // Corners where a line ends at a square it does not run along.
        assert!(f[2] & BORDER_DL != 0);
        assert!(f[5] & BORDER_UL != 0);
    }

    // ---- Large grids ----

    #[test]
    fn the_original_generator_makes_the_c_puzzle_on_a_large_grid() {
        use crate::util::with_original_generators;
        // 420 squares: past where the new way takes over.
        let original = with_original_generators(true, || rust_desc("21x20", "large"));
        assert_eq!(original, c_desc("21x20", "large"));
        // Left to itself, another puzzle.
        let new = with_original_generators(false, || rust_desc("21x20", "large"));
        assert_ne!(new, original);
        assert_eq!(rust_desc("21x20", "large"), new);
        // At sizes the C's way is kept for, the setting changes nothing.
        for p in ["20x20", "9x7"] {
            let original = with_original_generators(true, || rust_desc(p, "x"));
            assert_eq!(original, with_original_generators(false, || rust_desc(p, "x")));
        }
        // It is no part of a game's parameters.
        assert_eq!(Filling::configure(&params("30x25")).len(), 2);
        assert_eq!(Filling::encode_params(&params("30x25"), true), "30x25");
    }

    #[test]
    fn large_boards_are_valid_and_much_like_small_ones() {
        let mut rs = RandomState::new(b"large boards");
        for (w, h) in [(21, 20), (30, 30), (50, 40), (3, 200), (100, 100)] {
            let mut board = vec![0; w * h];
            make_board(&mut board, w, h, false, &mut rs);
            assert!(valid(&board, w, h), "{w}x{h}");
            assert!(board.iter().all(|&n| (1..=9).contains(&n)));
            // Every size of region turns up, and single squares are few.
            for n in 1..=9 {
                assert!(board.contains(&n), "{w}x{h}: no {n}");
            }
            let ones = board.iter().filter(|&&n| n == 1).count();
            assert!(ones * 20 < w * h, "{w}x{h}: {ones} ones");
        }
        // The same seed gives the same board.
        let make = || {
            let mut rs = RandomState::new(b"again");
            let mut board = vec![0; 900];
            make_board(&mut board, 30, 30, false, &mut rs);
            board
        };
        assert_eq!(make(), make());
    }

    #[test]
    fn clues_come_off_a_large_board_as_well_by_windows_as_the_long_way() {
        for (w, h, seed) in [(24, 20, "a"), (30, 30, "b"), (9, 60, "c")] {
            let mut rs = RandomState::new(seed.as_bytes());
            let mut board = vec![0; w * h];
            make_board(&mut board, w, h, false, &mut rs);
            let full = board.clone();
            let mut long_way = board.clone();
            let mut rs2 = rs.clone();
            minimize_large(&mut board, w, h, &mut rs);
            minimize_clue_set(&mut long_way, w, h, &mut rs2);

            // What is left is part of the board, and enough to solve it.
            assert!((0..w * h).all(|i| board[i] == 0 || board[i] == full[i]));
            let mut solver = Solver::new(w, h);
            assert!(solver.solve(&board), "{w}x{h}");
            assert_eq!(solver.board, full);

            // And about as little as the long way leaves.
            let count = |b: &[i32]| b.iter().filter(|&&n| n != 0).count();
            let (ours, theirs) = (count(&board), count(&long_way));
            assert!(ours * 100 <= theirs * 105, "{w}x{h}: {ours} against {theirs}");
            assert!(ours * 2 < w * h, "{w}x{h}: {ours}");
        }
    }

    #[test]
    fn a_window_is_the_board_round_the_clues_with_the_rest_filled_in() {
        let (w, h) = (40, 30);
        let mut rs = RandomState::new(b"window");
        let mut full = vec![0; w * h];
        make_board(&mut full, w, h, false, &mut rs);
        let mut dsf = Dsf::new_min(w * h);
        make_dsf(&mut dsf, &full, w, h);
        let root: Vec<usize> = (0..w * h).map(|i| dsf.minimal(i)).collect();
        let mut extent = vec![(usize::MAX, 0usize, usize::MAX, 0usize); w * h];
        for i in 0..w * h {
            let e = &mut extent[root[i]];
            *e = (e.0.min(i % w), e.1.max(i % w), e.2.min(i / w), e.3.max(i / w));
        }
        let mut window = Window { w, h, full: &full, root: &root, extent: &extent, sub: Vec::new() };

        // With the whole board given, taking any one square away can be
        // made good (its neighbours of the same region say what it is,
        // or it is a 1 shut in).
        let mut board = full.clone();
        for at in [0, 17, w * h / 2 + 3, w * h - 1, 5 * w + 39] {
            board[at] = EMPTY;
            assert!(window.solvable(&board, &[at], 3), "{at}");
            // The piece cut out is smaller than the board, holds the
            // square, and the one empty square in it is that one.
            assert!(window.sub.len() < w * h);
            assert_eq!(window.sub.iter().filter(|&&n| n == EMPTY).count(), 1);
            board[at] = full[at];
        }

        // With nothing given inside the window, it cannot be solved,
        // however much is known outside.
        let mut board = full.clone();
        let cells: Vec<usize> = (10..20).flat_map(|y| (10..20).map(move |x| y * w + x)).collect();
        for &k in &cells {
            board[k] = EMPTY;
        }
        assert!(!window.solvable(&board, &cells, 4));
        // A window as large as the board is the board.
        let mut board = full.clone();
        board[w + 1] = EMPTY;
        assert!(window.solvable(&board, &[w + 1], 100));
    }

    #[test]
    fn large_puzzles_are_made_whole_and_can_be_solved() {
        for p in ["30x25", "21x20", "2x250"] {
            let par = params(p);
            let (w, h) = (par.w as usize, par.h as usize);
            let desc = rust_desc(p, "large puzzle");
            let state = game_of(p, &desc);
            let mut solver = Solver::new(w, h);
            assert!(solver.solve(&state.board), "{p}");
            assert!(valid(&solver.board, w, h));
            // Solve finishes it.
            let done = played(&state, &Filling::solve(&state, &state, None).unwrap());
            assert!(done.completed);
        }
    }
}
