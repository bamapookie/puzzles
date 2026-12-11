//! Mines: find all the mines in a grid without treading on any, from
//! the counts of neighbouring mines shown in the squares opened so far.
//! The layout is made only once the first square has been opened, so
//! that it can be one that never needs a guess from there.
//!
//! Ported from `mines.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::RefCell;
use core::ffi::{c_char, CStr};
use core::fmt::Write;

const COL_BACKGROUND: i32 = 0;
const COL_BACKGROUND2: i32 = 1;
const COL_1: i32 = 2;
const COL_2: i32 = 3;
const COL_3: i32 = 4;
const COL_4: i32 = 5;
const COL_5: i32 = 6;
const COL_6: i32 = 7;
const COL_7: i32 = 8;
const COL_8: i32 = 9;
const COL_MINE: i32 = 10;
const COL_BANG: i32 = 11;
const COL_CROSS: i32 = 12;
const COL_FLAG: i32 = 13;
const COL_FLAGBASE: i32 = 14;
const COL_QUERY: i32 = 15;
const COL_HIGHLIGHT: i32 = 16;
const COL_LOWLIGHT: i32 = 17;
const COL_WRONGNUMBER: i32 = 18;
const COL_CURSOR: i32 = 19;
const NCOLOURS: usize = 20;

const PREFERRED_TILE_SIZE: i32 = 20;
/// The build is for small screens, where the border is fixed.
const BORDER: i32 = 8;
const OUTER_HIGHLIGHT_WIDTH: i32 = if BORDER / 10 != 0 { BORDER / 10 } else { 1 };
const FLASH_FRAME: f32 = 0.13;

// What the player knows of a square: a count of neighbouring mines from
// 0 to 8, or one of these.
/// Marked as a mine.
const FLAGGED: i8 = -1;
/// Not yet opened.
const COVERED: i8 = -2;
/// Marked with a question mark (never made by this version, but
/// understood wherever the C understands it).
const QUERIED: i8 = -3;
/// A mine shown after the game is lost.
const MINE_SHOWN: i8 = 64;
/// The mine that was trodden on.
const MINE_HIT: i8 = 65;
/// A flag that was not on a mine, shown after the game is lost.
const MINE_WRONG: i8 = 66;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
    /// The number of mines.
    pub n: i32,
    /// Whether the layout must be soluble without guessing.
    pub unique: bool,
    /// For generation away from the screen, these override the random
    /// place of the first click (when not negative).
    pub first_click_x: i32,
    pub first_click_y: i32,
}

/// Where the mines are, shared by every state of one game: it is filled
/// in when the first square is opened.
struct Layout {
    mines: Option<Vec<bool>>,
    n: i32,
    unique: bool,
    rs: Option<RandomState>,
    /// The midend to give the new game description back to.
    me: *mut ffi::midend,
    startx: i32,
    starty: i32,
}

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    dead: bool,
    won: bool,
    used_solve: bool,
    layout: Rc<RefCell<Layout>>,
    /// What the player knows.
    grid: Vec<i8>,
}

pub struct Ui {
    /// Squares shown pressed while the mouse button is down.
    hx: i32,
    hy: i32,
    hradius: i32,
    validradius: i32,
    flash_is_death: bool,
    deaths: i32,
    completed: bool,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
}

pub struct DrawState {
    w: i32,
    h: i32,
    tilesize: i32,
    bg: i32,
    started: bool,
    grid: Vec<i8>,
    /// -1, -1 for no cursor displayed.
    cur_x: i32,
    cur_y: i32,
}

// ----------------------------------------------------------------------
// Minesweeper solver, used to ensure the generated grids are solvable
// without having to take risks.
//
// The solver works with sets of squares: each is a group of unknown
// squares within some 3x3 area, known to contain a given number of
// mines. A set is described by the top left corner of the 3x3 area and
// a nine-bit mask of the squares within it (bit 0 the top left, bit 1
// the next along, bit 3 the start of the second row).

fn bitcount16(word: i32) -> i32 {
    (word as u32 & 0xffff).count_ones() as i32
}

/// Takes two sets and returns either their intersection or, with
/// `diff`, the part of the first not in the second, as a mask relative
/// to the first.
fn setmunge(x1: i32, y1: i32, mask1: i32, mut x2: i32, mut y2: i32, mut mask2: i32, diff: bool) -> i32 {
    // Adjust the second set so that it has the same x,y coordinates as
    // the first.
    if (x2 - x1).abs() >= 3 || (y2 - y1).abs() >= 3 {
        mask2 = 0;
    } else {
        while x2 > x1 {
            mask2 &= !(4 | 32 | 256);
            mask2 <<= 1;
            x2 -= 1;
        }
        while x2 < x1 {
            mask2 &= !(1 | 8 | 64);
            mask2 >>= 1;
            x2 += 1;
        }
        while y2 > y1 {
            mask2 &= !(64 | 128 | 256);
            mask2 <<= 3;
            y2 -= 1;
        }
        while y2 < y1 {
            mask2 &= !(1 | 2 | 4);
            mask2 >>= 3;
            y2 += 1;
        }
    }

    // Invert the second set if `diff` is set (we're after A &~ B rather
    // than A & B).
    if diff {
        mask2 ^= 511;
    }

    // Now all that's left is a logical AND.
    mask1 & mask2
}

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Set {
    x: i32,
    y: i32,
    mask: i32,
    mines: i32,
    todo: bool,
    prev: u32,
    next: u32,
    /// The next set with the same corner, in order of mask.
    same_corner: u32,
}

/// The sets found so far, in order of (y, x, mask), with a queue of
/// those still to be looked at.
///
/// The C keeps the sets in a 2-3-4 tree of pointers. Here they sit in a
/// table (so that a set keeps its place while others come and go), and
/// each square of the grid heads a chain of the sets with their corner
/// there, since nearly every question asked is about the sets near some
/// square. The order is then that of the squares, and of the chains.
struct SetStore {
    w: i32,
    h: i32,
    /// For each square, the first set with its corner there.
    corner: Vec<u32>,
    /// How many sets have their corner in each row.
    in_row: Vec<u32>,
    nsets: usize,
    table: Vec<Set>,
    free: Vec<u32>,
    todo_head: u32,
    todo_tail: u32,
}

impl SetStore {
    fn new(w: i32, h: i32) -> SetStore {
        SetStore {
            w,
            h,
            corner: vec![NONE; (w * h) as usize],
            in_row: vec![0; h as usize],
            nsets: 0,
            table: Vec::new(),
            free: Vec::new(),
            todo_head: NONE,
            todo_tail: NONE,
        }
    }

    fn count(&self) -> usize {
        self.nsets
    }

    fn get(&self, id: u32) -> Set {
        self.table[id as usize]
    }

    /// The first `out.len()` sets in order, or all of them if fewer.
    fn first_sets(&self, out: &mut [Set]) {
        let mut found = 0;
        for y in 0..self.h {
            if self.in_row[y as usize] == 0 {
                continue;
            }
            for x in 0..self.w {
                let mut id = self.corner[(y * self.w + x) as usize];
                while id != NONE {
                    if found == out.len() {
                        return;
                    }
                    out[found] = self.table[id as usize];
                    found += 1;
                    id = self.table[id as usize].same_corner;
                }
            }
        }
    }

    /// The set at a position in the order (`index234`).
    fn index(&self, pos: usize) -> u32 {
        let mut pos = pos as u32;
        for y in 0..self.h {
            let here = self.in_row[y as usize];
            if pos >= here {
                pos -= here;
                continue;
            }
            for x in 0..self.w {
                let mut id = self.corner[(y * self.w + x) as usize];
                while id != NONE {
                    if pos == 0 {
                        return id;
                    }
                    pos -= 1;
                    id = self.table[id as usize].same_corner;
                }
            }
        }
        panic!("position within the sets");
    }

    /// The set with a given corner and mask, if there is one.
    #[cfg(test)]
    fn find(&self, x: i32, y: i32, mask: i32) -> Option<u32> {
        let mut id = self.corner[(y * self.w + x) as usize];
        while id != NONE {
            if self.table[id as usize].mask == mask {
                return Some(id);
            }
            id = self.table[id as usize].same_corner;
        }
        None
    }

    /// Puts a set on the to-do list, if it is not already there.
    fn add_todo(&mut self, id: u32) {
        if self.table[id as usize].todo {
            return; // already on it
        }
        let tail = self.todo_tail;
        self.table[id as usize].prev = tail;
        if tail != NONE {
            self.table[tail as usize].next = id;
        } else {
            self.todo_head = id;
        }
        self.todo_tail = id;
        self.table[id as usize].next = NONE;
        self.table[id as usize].todo = true;
    }

    fn add(&mut self, mut x: i32, mut y: i32, mut mask: i32, nmines: i32) {
        assert!(mask != 0);

        // Normalise so that x and y are genuinely the bounding
        // rectangle.
        while mask & (1 | 8 | 64) == 0 {
            mask >>= 1;
            x += 1;
        }
        while mask & (1 | 2 | 4) == 0 {
            mask >>= 3;
            y += 1;
        }

        // Create a set structure and add it to the tree.
        assert!((i16::MIN as i32..=i16::MAX as i32).contains(&x));
        assert!((i16::MIN as i32..=i16::MAX as i32).contains(&y));
        assert!(x >= 0 && x < self.w && y >= 0 && y < self.h);

        // Find its place among the sets with the same corner.
        let cell = (y * self.w + x) as usize;
        let mut before = NONE;
        let mut after = self.corner[cell];
        while after != NONE && self.table[after as usize].mask < mask {
            before = after;
            after = self.table[after as usize].same_corner;
        }
        if after != NONE && self.table[after as usize].mask == mask {
            // This set already existed!
            return;
        }
        let set = Set { x, y, mask, mines: nmines, todo: false, prev: NONE, next: NONE, same_corner: after };
        let id = match self.free.pop() {
            Some(id) => {
                self.table[id as usize] = set;
                id
            }
            None => {
                self.table.push(set);
                (self.table.len() - 1) as u32
            }
        };
        if before != NONE {
            self.table[before as usize].same_corner = id;
        } else {
            self.corner[cell] = id;
        }
        self.in_row[y as usize] += 1;
        self.nsets += 1;

        // We've added a new set to the tree, so put it on the todo
        // list.
        self.add_todo(id);
    }

    fn remove(&mut self, id: u32) {
        let s = self.table[id as usize];

        // Remove s from the todo list.
        if s.prev != NONE {
            self.table[s.prev as usize].next = s.next;
        } else if id == self.todo_head {
            self.todo_head = s.next;
        }
        if s.next != NONE {
            self.table[s.next as usize].prev = s.prev;
        } else if id == self.todo_tail {
            self.todo_tail = s.prev;
        }

        // Remove s from the tree.
        let cell = (s.y * self.w + s.x) as usize;
        if self.corner[cell] == id {
            self.corner[cell] = s.same_corner;
        } else {
            let mut before = self.corner[cell];
            while self.table[before as usize].same_corner != id {
                before = self.table[before as usize].same_corner;
            }
            self.table[before as usize].same_corner = s.same_corner;
        }
        self.in_row[s.y as usize] -= 1;
        self.nsets -= 1;
        self.free.push(id);
    }

    /// The sets that overlap a given one, in the C's order: by the x
    /// and then the y of their corners, then by mask.
    fn overlap(&self, x: i32, y: i32, mask: i32, ret: &mut Vec<u32>) {
        ret.clear();
        for xx in (x - 3).max(0)..(x + 3).min(self.w) {
            for yy in (y - 3).max(0)..(y + 3).min(self.h) {
                // Find the sets with these top left coordinates.
                let mut id = self.corner[(yy * self.w + xx) as usize];
                while id != NONE {
                    let s = &self.table[id as usize];
                    if setmunge(x, y, mask, xx, yy, s.mask, false) != 0 {
                        // There's an overlap.
                        ret.push(id);
                    }
                    id = s.same_corner;
                }
            }
        }
    }

    /// Takes a set from the head of the to-do list.
    fn todo(&mut self) -> Option<u32> {
        if self.todo_head == NONE {
            return None;
        }
        let id = self.todo_head;
        let next = self.table[id as usize].next;
        self.todo_head = next;
        if next != NONE {
            self.table[next as usize].prev = NONE;
        } else {
            self.todo_tail = NONE;
        }
        let s = &mut self.table[id as usize];
        s.next = NONE;
        s.prev = NONE;
        s.todo = false;
        Some(id)
    }
}

/// A queue of squares whose contents have just become known.
struct SquareTodo {
    next: Vec<i32>,
    head: i32,
    tail: i32,
}

impl SquareTodo {
    fn add(&mut self, i: i32) {
        if self.tail >= 0 {
            self.next[self.tail as usize] = i;
        } else {
            self.head = i;
        }
        self.tail = i;
        self.next[i as usize] = -1;
    }
}

/// A change to the mine layout made by the generator to get the solver
/// moving again.
#[derive(Clone, Copy)]
struct Perturbation {
    x: i32,
    y: i32,
    /// +1 == become a mine; -1 == cleared
    delta: i32,
}

/// Marks the unknown squares of a set as all mines or all clear, opening
/// them in the latter case.
#[allow(clippy::too_many_arguments)]
fn known_squares(
    w: i32,
    std: &mut SquareTodo,
    grid: &mut [i8],
    ctx: &mut MineCtx,
    x: i32,
    y: i32,
    mask: i32,
    mine: bool,
) {
    let mut bit = 1;
    for yy in 0..3 {
        for xx in 0..3 {
            if mask & bit != 0 {
                let i = ((y + yy) * w + (x + xx)) as usize;

                // It's possible that this square is _already_ known, in
                // which case we don't try to add it to the list twice.
                if grid[i] == COVERED {
                    if mine {
                        grid[i] = FLAGGED; // and don't open it!
                    } else {
                        grid[i] = ctx.open(x + xx, y + yy) as i8;
                        assert!(grid[i] != -1); // *bang*
                    }
                    ctx.note_known(i, mine);
                    std.add(i as i32);
                }
            }
            bit <<= 1;
        }
    }
}

/// Solves as far as deduction goes, asking the generator to change the
/// layout whenever it gets stuck.
///
/// Returns -1 if it gets stuck for good, 0 if it finishes without help,
/// and otherwise the number of times the layout had to be changed.
fn minesolve(w: i32, h: i32, n: i32, grid: &mut [i8], ctx: &mut MineCtx) -> i32 {
    let wh = (w * h) as usize;
    let mut ss = SetStore::new(w, h);
    let mut std = SquareTodo { next: vec![0; wh], head: -1, tail: -1 };
    let mut list: Vec<u32> = Vec::new();
    let mut nperturbs = 0;
    ctx.start_solve(grid);

    // Initialise that list with all known squares in the input grid.
    for (i, &v) in grid.iter().enumerate() {
        if v != COVERED {
            std.add(i as i32);
        }
    }

    // Main deductive loop.
    loop {
        let mut done_something = false;

        // If there are any known squares on the todo list, process
        // them and construct a set for each.
        while std.head != -1 {
            let i = std.head;
            std.head = std.next[i as usize];
            if std.head == -1 {
                std.tail = -1;
            }
            let (x, y) = (i % w, i / w);
            let known = grid[i as usize];

            if known >= 0 {
                // Empty square. Construct the set of non-known squares
                // around this one, and determine its mine count.
                let mut count = known as i32;
                let mut bit = 1;
                let mut val = 0;
                for dy in -1..=1 {
                    for dx in -1..=1 {
                        if x + dx >= 0 && x + dx < w && y + dy >= 0 && y + dy < h {
                            match grid[(i + dy * w + dx) as usize] {
                                FLAGGED => count -= 1,
                                COVERED => val |= bit,
                                _ => {}
                            }
                        }
                        bit <<= 1;
                    }
                }
                if val != 0 {
                    ss.add(x - 1, y - 1, val, count);
                }
            }

            // Now, whether the square is empty or full, we must find
            // any set which contains it and replace it with one which
            // does not.
            ss.overlap(x, y, 1, &mut list);
            for &id in &list {
                let s = ss.get(id);

                // Compute the mask for this set minus the newly known
                // square.
                let newmask = setmunge(s.x, s.y, s.mask, x, y, 1, true);

                // Compute the new mine count.
                let newmines = s.mines - (known == FLAGGED) as i32;

                // Insert the new set into the collection, unless it's
                // been whittled right down to nothing.
                if newmask != 0 {
                    ss.add(s.x, s.y, newmask, newmines);
                }

                // Destroy the old one; it is actually obsolete.
                ss.remove(id);
            }

            // Marking a fresh square as known certainly counts as
            // doing something.
            done_something = true;
        }

        // Now pick a set off the to-do list and attempt deductions
        // based on it.
        if let Some(id) = ss.todo() {
            let s = ss.get(id);

            // Firstly, see if this set has a mine count of zero or of
            // its own cardinality.
            if s.mines == 0 || s.mines == bitcount16(s.mask) {
                // If so, we can immediately mark all the squares in the
                // set as known.
                known_squares(w, &mut std, grid, ctx, s.x, s.y, s.mask, s.mines != 0);

                // Having done that, we need do nothing further with
                // this set; marking all the squares in it as known will
                // eventually eliminate it, and will also permit further
                // deductions about anything that overlaps it.
                continue;
            }

            // Failing that, we now search through all the sets which
            // overlap this one.
            ss.overlap(s.x, s.y, s.mask, &mut list);
            for &id2 in &list {
                let s2 = ss.get(id2);

                // Find the non-overlapping parts s2-s and s-s2, and
                // their cardinalities.
                let swing = setmunge(s.x, s.y, s.mask, s2.x, s2.y, s2.mask, true);
                let s2wing = setmunge(s2.x, s2.y, s2.mask, s.x, s.y, s.mask, true);
                let swc = bitcount16(swing);
                let s2wc = bitcount16(s2wing);

                // If one set has more mines than the other, and the
                // number of extra mines is equal to the cardinality of
                // that set's wing, then we can mark every square in the
                // wing as a known mine, and every square in the other
                // wing as known clear.
                if swc == s.mines - s2.mines || s2wc == s2.mines - s.mines {
                    known_squares(w, &mut std, grid, ctx, s.x, s.y, swing, swc == s.mines - s2.mines);
                    known_squares(w, &mut std, grid, ctx, s2.x, s2.y, s2wing, s2wc == s2.mines - s.mines);
                    continue;
                }

                // Failing that, see if one set is a subset of the
                // other. If so, we can divide up the mine count of the
                // larger set between the smaller set and its complement,
                // even if neither smaller set ends up being immediately
                // clearable.
                if swc == 0 && s2wc != 0 {
                    // s is a subset of s2.
                    assert!(s2.mines > s.mines);
                    ss.add(s2.x, s2.y, s2wing, s2.mines - s.mines);
                } else if s2wc == 0 && swc != 0 {
                    // s2 is a subset of s.
                    assert!(s.mines > s2.mines);
                    ss.add(s.x, s.y, swing, s.mines - s2.mines);
                }
            }

            // In this situation we have definitely done _something_,
            // even if it's only reducing the size of our to-do list.
            done_something = true;
        } else {
            // We have nothing left on our todo list, which means all
            // localised deductions have failed. Our next step is to
            // resort to global deduction based on the total mine count.
            // (The C counts these up from the grid each time.)
            let mut squaresleft = ctx.ncovered;
            let mut minesleft = n - ctx.nflagged;
            debug_assert_eq!(squaresleft, grid.iter().filter(|&&v| v == COVERED).count() as i32);
            debug_assert_eq!(ctx.nflagged, grid.iter().filter(|&&v| v == FLAGGED).count() as i32);

            // If there _are_ no unknown squares, we have actually
            // finished.
            if squaresleft == 0 {
                assert!(minesleft == 0);
                break;
            }

            // First really simple case: if there are no more mines
            // left, or if there are exactly as many mines left as
            // squares to play them in, then it's all easy.
            if minesleft == 0 || minesleft == squaresleft {
                for i in 0..wh as i32 {
                    if grid[i as usize] == COVERED {
                        known_squares(w, &mut std, grid, ctx, i % w, i / w, 1, minesleft != 0);
                    }
                }
                continue; // now go back to main deductive loop
            }

            // Failing that, we have to do some _real_ global deduction
            // based on the total mine count: looking for a combination
            // of disjoint sets that leaves the remaining unknown squares
            // either all clear or all mines. This is only tried when
            // there are few sets, as it takes time exponential in their
            // number.
            const MAX_SETS: usize = 10;
            let nsets = ss.count();
            if nsets <= MAX_SETS {
                let mut setused = [false; MAX_SETS];
                let blank = Set {
                    x: 0,
                    y: 0,
                    mask: 0,
                    mines: 0,
                    todo: false,
                    prev: NONE,
                    next: NONE,
                    same_corner: NONE,
                };
                let mut sets = [blank; MAX_SETS];
                ss.first_sets(&mut sets[..nsets]);

                let mut cursor: i32 = 0;
                loop {
                    if (cursor as usize) < nsets {
                        let cur = sets[cursor as usize];

                        // See if any existing set overlaps this one.
                        let ok = !(0..cursor as usize).any(|i| {
                            setused[i]
                                && setmunge(cur.x, cur.y, cur.mask, sets[i].x, sets[i].y, sets[i].mask, false)
                                    != 0
                        });

                        if ok {
                            // We're adding this set to our union, so
                            // adjust minesleft and squaresleft
                            // appropriately.
                            minesleft -= cur.mines;
                            squaresleft -= bitcount16(cur.mask);
                        }

                        setused[cursor as usize] = ok;
                        cursor += 1;
                    } else {
                        // We've chosen all the sets we can; see if the
                        // squares outside them are all clear or all
                        // mines.
                        if squaresleft > 0 && (minesleft == 0 || minesleft == squaresleft) {
                            for i in 0..wh as i32 {
                                if grid[i as usize] == COVERED {
                                    let (x, y) = (i % w, i / w);
                                    let outside = !(0..nsets).any(|j| {
                                        setused[j]
                                            && setmunge(sets[j].x, sets[j].y, sets[j].mask, x, y, 1, false)
                                                != 0
                                    });
                                    if outside {
                                        known_squares(w, &mut std, grid, ctx, x, y, 1, minesleft != 0);
                                    }
                                }
                            }

                            done_something = true;
                            break; // return to main deductive loop
                        }

                        // If we reach here, then this union hasn't done
                        // us any good, so move on to the next. Backtrack
                        // cursor to the nearest 1, change it to a 0 and
                        // continue.
                        cursor -= 1;
                        while cursor >= 0 && !setused[cursor as usize] {
                            cursor -= 1;
                        }
                        if cursor >= 0 {
                            // We're removing this set from our union.
                            minesleft += sets[cursor as usize].mines;
                            squaresleft += bitcount16(sets[cursor as usize].mask);
                            setused[cursor as usize] = false;
                            cursor += 1;
                        } else {
                            // We've backtracked all the way to the
                            // start without finding a single 1, which
                            // means that our virtual recursion is
                            // complete and nothing helped.
                            break;
                        }
                    }
                }
            }
        }

        if done_something {
            continue;
        }

        // Now we really are at our wits' end as far as solving this grid
        // goes. Our only remaining option is to ask for the layout to be
        // changed, in such a way as to make the grid easier without
        // changing anything we have already deduced, and then carry on.
        nperturbs += 1;

        // Choose a set at random from the current selection, and ask
        // for a change that fills or empties that set. If we have no
        // sets at all, we must give up.
        let changes = if ss.count() == 0 {
            ctx.perturb(grid, 0, 0, 0)
        } else {
            let pick = ctx.rs.upto(ss.count() as _) as usize;
            let s = ss.get(ss.index(pick));
            ctx.perturb(grid, s.x, s.y, s.mask)
        };

        let Some(changes) = changes else { break };
        assert!(!changes.is_empty()); // otherwise should have been None

        // A number of squares have been fiddled with, and the grid
        // already shows their new contents. We must find every set
        // containing one of them and adjust its mine count, and for the
        // squares already known, re-do the deductions from them.
        for change in &changes {
            let i = change.y * w + change.x;
            if change.delta < 0 && grid[i as usize] != COVERED {
                std.add(i);
            }

            ss.overlap(change.x, change.y, 1, &mut list);
            for &id in &list {
                ss.table[id as usize].mines += change.delta;
                ss.add_todo(id);
            }
        }

        // And now we can go back round the deductive loop.
    }

    // If we get here, even that didn't work (either we didn't have a
    // perturb function or it returned failure), so we give up entirely.

    // See if we've got any unknown squares left.
    if grid.contains(&COVERED) {
        nperturbs = -1; // failed to complete
    }

    nperturbs
}

// ----------------------------------------------------------------------
// Grid generator which uses the above solver.

/// Squares in each of `perturb`'s three orders of preference: each
/// with its place on the C's list, then x and y.
type Sections = [Vec<(u32, i32, i32)>; 3];

struct MineCtx<'a> {
    grid: &'a mut [bool],
    opened: Vec<bool>,
    w: i32,
    h: i32,
    sx: i32,
    sy: i32,
    allow_big_perturbs: bool,
    nperturbs_since_last_new_open: i32,
    rs: &'a mut RandomState,

    // Book-keeping about the solver's knowledge, kept up as it goes so
    // that the questions it and `perturb` keep asking need not be
    // answered by looking at every square of the grid each time (as
    // the C does).
    /// How many known squares there are round each square.
    adj_known: Vec<u8>,
    /// Every square that has had a known square beside it, which
    /// includes all the unknown squares on the edge of known space.
    frontier: Vec<u32>,
    /// How many squares the solver has yet to work out.
    ncovered: i32,
    /// How many it knows to be mines.
    nflagged: i32,
}

impl<'a> MineCtx<'a> {
    fn new(
        grid: &'a mut [bool],
        w: i32,
        h: i32,
        sx: i32,
        sy: i32,
        allow_big_perturbs: bool,
        rs: &'a mut RandomState,
    ) -> MineCtx<'a> {
        let wh = grid.len();
        MineCtx {
            grid,
            opened: vec![false; wh],
            w,
            h,
            sx,
            sy,
            allow_big_perturbs,
            nperturbs_since_last_new_open: 0,
            rs,
            adj_known: vec![0; wh],
            frontier: Vec::new(),
            ncovered: 0,
            nflagged: 0,
        }
    }

    /// Starts the book-keeping afresh for a solver run.
    fn start_solve(&mut self, grid: &[i8]) {
        self.adj_known.fill(0);
        self.frontier.clear();
        self.ncovered = grid.len() as i32;
        self.nflagged = 0;
        for (i, &v) in grid.iter().enumerate() {
            if v != COVERED {
                self.note_known(i, v == FLAGGED);
            }
        }
    }

    /// Records that the solver has found out what is in a square.
    fn note_known(&mut self, i: usize, mine: bool) {
        self.ncovered -= 1;
        if mine {
            self.nflagged += 1;
        }
        let (x, y) = (i as i32 % self.w, i as i32 / self.w);
        for dy in -1..=1 {
            for dx in -1..=1 {
                if x + dx >= 0 && x + dx < self.w && y + dy >= 0 && y + dy < self.h {
                    let near = ((y + dy) * self.w + (x + dx)) as usize;
                    self.adj_known[near] += 1;
                    if self.adj_known[near] == 1 {
                        self.frontier.push(near as u32);
                    }
                }
            }
        }
    }

    /// The squares `perturb` may swap with, in the three sections of its
    /// order of preference, each with its place in the order the C
    /// lists them (which decides its random number); and how many are
    /// listed in all. This looks at every square.
    fn scan_sections(&self, grid: &[i8], setx: i32, sety: i32, mask: i32) -> (Sections, u32) {
        let (w, h) = (self.w, self.h);
        let at = |x: i32, y: i32| (y * w + x) as usize;
        let mut sections: Sections = [Vec::new(), Vec::new(), Vec::new()];
        let mut listed = 0u32;
        for y in 0..h {
            for x in 0..w {
                // If this square is too near the starting position,
                // don't put it on the list at all.
                if (y - self.sy).abs() <= 1 && (x - self.sx).abs() <= 1 {
                    continue;
                }

                // If this square is in the input set, also don't put it
                // on the list!
                if (mask == 0 && grid[at(x, y)] == COVERED)
                    || (x >= setx
                        && x < setx + 3
                        && y >= sety
                        && y < sety + 3
                        && mask & (1 << ((y - sety) * 3 + (x - setx))) != 0)
                {
                    continue;
                }

                let section = if grid[at(x, y)] != COVERED {
                    2 // known square
                } else {
                    // Unknown square. Examine everything around it and
                    // see if it borders on any known squares. If it
                    // does, it's in the first section, otherwise the
                    // second.
                    let mut section = 1;
                    for dy in -1..=1 {
                        for dx in -1..=1 {
                            if x + dx >= 0
                                && x + dx < w
                                && y + dy >= 0
                                && y + dy < h
                                && grid[at(x + dx, y + dy)] != COVERED
                            {
                                section = 0;
                            }
                        }
                    }
                    section
                };

                sections[section].push((listed, x, y));
                listed += 1;
            }
        }
        (sections, listed)
    }

    /// Opens a square for the solver: -1 for a mine, else the number of
    /// mines round it.
    fn open(&mut self, x: i32, y: i32) -> i32 {
        assert!(x >= 0 && x < self.w && y >= 0 && y < self.h);
        let i = (y * self.w + x) as usize;
        if self.grid[i] {
            return -1; // *bang*
        }

        if !self.opened[i] {
            self.opened[i] = true;
            self.nperturbs_since_last_new_open = 0;
        }

        let mut n = 0;
        for dx in -1..=1 {
            if x + dx < 0 || x + dx >= self.w {
                continue;
            }
            for dy in -1..=1 {
                if y + dy < 0 || y + dy >= self.h {
                    continue;
                }
                if dx == 0 && dy == 0 {
                    continue;
                }
                if self.grid[((y + dy) * self.w + (x + dx)) as usize] {
                    n += 1;
                }
            }
        }
        n
    }

    /// Changes the layout so that a set the solver is stuck on becomes
    /// all mines or all clear, by swapping its contents with squares
    /// elsewhere. With no mask, the set is every unknown square.
    ///
    /// `grid` is the solver's knowledge, updated to match.
    fn perturb(&mut self, grid: &mut [i8], setx: i32, sety: i32, mask: i32) -> Option<Vec<Perturbation>> {
        let (w, h) = (self.w, self.h);
        let at = |x: i32, y: i32| (y * w + x) as usize;

        if mask == 0 && !self.allow_big_perturbs {
            return None;
        }

        // The C tests the counter against the width and then, only if
        // that passes, against the height, adding one each time.
        let count = self.nperturbs_since_last_new_open;
        self.nperturbs_since_last_new_open += 1;
        if count > w {
            return None;
        }
        let count = self.nperturbs_since_last_new_open;
        self.nperturbs_since_last_new_open += 1;
        if count > h {
            return None;
        }

        // Make a list of all the squares in the grid which we can
        // possibly use. This list should be in preference order, which
        // means
        //
        //  - first, unknown squares on the boundary of known space
        //  - next, unknown squares beyond that boundary
        //  - as a very last resort, known squares, but not within one
        //    square of the starting position.
        //
        // Each of these sections needs to be shuffled independently.
        // The C does this by giving every square on the list a random
        // number and sorting the whole list, and then uses only the
        // first few entries. That is most of the time taken to make a
        // dense layout, so here the squares are only sorted into their
        // sections, and a section's random numbers are worked out (as
        // the same numbers the C would have drawn for those squares)
        // when the search gets to it.
        //
        // Nor, for a set, is the whole grid looked at to begin with:
        // the first section is found from the list kept of squares
        // beside known ones, and the other two are only worked out if
        // the search gets through it, which is rare.
        let quick = mask != 0;
        let (mut sections, listed) = if quick {
            // The squares left off the list: those by the start, and
            // those in the set.
            let mut left_off: Vec<i32> = Vec::with_capacity(18);
            for dy in -1..=1 {
                for dx in -1..=1 {
                    let (x, y) = (self.sx + dx, self.sy + dy);
                    if x >= 0 && x < w && y >= 0 && y < h {
                        left_off.push(y * w + x);
                    }
                }
            }
            for dy in 0..3 {
                for dx in 0..3 {
                    let (x, y) = (setx + dx, sety + dy);
                    if mask & (1 << (dy * 3 + dx)) != 0 && x >= 0 && x < w && y >= 0 && y < h {
                        left_off.push(y * w + x);
                    }
                }
            }
            left_off.sort_unstable();
            left_off.dedup();

            // Squares the solver has since worked out are of no further
            // interest to this list.
            self.frontier.retain(|&i| grid[i as usize] == COVERED);
            let mut first: Vec<(u32, i32, i32)> = Vec::with_capacity(self.frontier.len());
            for &i in &self.frontier {
                let i = i as i32;
                if left_off.binary_search(&i).is_ok() {
                    continue;
                }
                // Its place on the C's list is its place in the grid,
                // less the squares before it that are left off.
                let before = left_off.partition_point(|&other| other < i);
                first.push(((i - before as i32) as u32, i % w, i / w));
            }
            let listed = (w * h) as u32 - left_off.len() as u32;

            #[cfg(debug_assertions)]
            {
                let (full, full_listed) = self.scan_sections(grid, setx, sety, mask);
                let mut quick_first = first.clone();
                quick_first.sort_unstable();
                assert_eq!(quick_first, full[0]);
                assert_eq!(listed, full_listed);
            }

            ([first, Vec::new(), Vec::new()], listed)
        } else {
            self.scan_sections(grid, setx, sety, mask)
        };

        // Now count up the number of full and empty squares in the set
        // we've been provided.
        let (mut nfull, mut nempty) = (0, 0);
        let mut count_square = |mine: bool| {
            if mine {
                nfull += 1;
            } else {
                nempty += 1;
            }
        };
        if mask != 0 {
            for dy in 0..3 {
                for dx in 0..3 {
                    if mask & (1 << (dy * 3 + dx)) != 0 {
                        assert!(setx + dx <= w);
                        assert!(sety + dy <= h);
                        count_square(self.grid[at(setx + dx, sety + dy)]);
                    }
                }
            }
        } else {
            for (i, &v) in grid.iter().enumerate() {
                if v == COVERED {
                    count_square(self.grid[i]);
                }
            }
        }

        // Now go through our sorted list until we find either `nfull'
        // empty squares, or `nempty' full squares; these will be
        // swapped with the appropriate squares in the set to either
        // completely fill or completely empty the set.
        //
        // There must be at least one such, since otherwise the set is
        // the whole grid apart from the start, which can't be stuck on.
        let mut tofill: Vec<(i32, i32)> = Vec::new();
        let mut toempty: Vec<(i32, i32)> = Vec::new();
        {
            // Each square on the list took a 31-bit number, four bytes
            // of the random stream, in the order they were listed.
            let mut ahead = self.rs.lookahead();
            let mut ordered: Vec<(u32, i32, i32)> = Vec::new();
            'search: for index in 0..3 {
                if quick && index == 1 {
                    // The edge of known space was not enough.
                    let (full, _) = self.scan_sections(grid, setx, sety, mask);
                    let [_, second, third] = full;
                    sections[1] = second;
                    sections[2] = third;
                }
                let section = &sections[index];
                ordered.clear();
                ordered.extend(section.iter().map(|&(place, x, y)| (ahead.bits31(4 * place as u64), y, x)));
                ordered.sort_unstable();
                for &(_, y, x) in &ordered {
                    if self.grid[at(x, y)] {
                        toempty.push((x, y));
                    } else {
                        tofill.push((x, y));
                    }
                    if tofill.len() == nfull || toempty.len() == nempty {
                        break 'search;
                    }
                }
            }
        }
        self.rs.skip_bytes(4 * listed as u64);
        let (ntofill, ntoempty) = (tofill.len(), toempty.len());

        // If we haven't found enough empty squares outside the set to
        // empty it into _or_ enough full squares outside it to fill it
        // up with, we'll have to settle for doing only a partial job.
        // In this case we choose to always _fill_ the set (because this
        // case will tend to crop up when we're working with very high
        // mine densities and the only way to get a solvable grid is
        // going to be to pack most of the mines solidly around the
        // edges). So now our job is to make a list of the empty squares
        // in the set, and shuffle that list so that we fill a random
        // selection of them.
        let setlist: Option<Vec<i32>> = if ntofill != nfull && ntoempty != nempty {
            assert!(ntoempty != 0);

            let mut setlist: Vec<i32> = Vec::new();
            if mask != 0 {
                for dy in 0..3 {
                    for dx in 0..3 {
                        if mask & (1 << (dy * 3 + dx)) != 0 {
                            assert!(setx + dx <= w);
                            assert!(sety + dy <= h);
                            if !self.grid[at(setx + dx, sety + dy)] {
                                setlist.push((sety + dy) * w + (setx + dx));
                            }
                        }
                    }
                }
            } else {
                for (i, &v) in grid.iter().enumerate() {
                    if v == COVERED && !self.grid[i] {
                        setlist.push(i as i32);
                    }
                }
            }
            assert!(setlist.len() > ntoempty);

            // Now pick `ntoempty' items at random from the list.
            for k in 0..ntoempty {
                let index = k + self.rs.upto((setlist.len() - k) as _) as usize;
                setlist.swap(k, index);
            }
            Some(setlist)
        } else {
            None
        };

        // Now we're pretty much there. We need to either
        //  (a) put a mine in each of the empty squares in the set, and
        //      take one out of each square in `toempty'
        //  (b) take a mine out of each of the full squares in the set,
        //      and put one in each square in `tofill'
        // depending on which one we've found enough squares to do.
        //
        // So we start by constructing our list of changes to return to
        // the solver, so that it can update its data structures
        // efficiently rather than having to rescan the whole grid.
        let (todo, dtodo, dset, emptying) =
            if ntofill == nfull { (tofill, 1, -1, false) } else { (toempty, -1, 1, true) };
        let mut changes: Vec<Perturbation> = Vec::with_capacity(2 * todo.len());
        for &(x, y) in &todo {
            changes.push(Perturbation { x, y, delta: dtodo });
        }
        if let Some(setlist) = &setlist {
            assert!(emptying);
            for &i in &setlist[..ntoempty] {
                changes.push(Perturbation { x: i % w, y: i / w, delta: dset });
            }
        } else if mask != 0 {
            for dy in 0..3 {
                for dx in 0..3 {
                    if mask & (1 << (dy * 3 + dx)) != 0 {
                        let currval = if self.grid[at(setx + dx, sety + dy)] { 1 } else { -1 };
                        if dset == -currval {
                            changes.push(Perturbation { x: setx + dx, y: sety + dy, delta: dset });
                        }
                    }
                }
            }
        } else {
            for y in 0..h {
                for x in 0..w {
                    if grid[at(x, y)] == COVERED {
                        let currval = if self.grid[at(x, y)] { 1 } else { -1 };
                        if dset == -currval {
                            changes.push(Perturbation { x, y, delta: dset });
                        }
                    }
                }
            }
        }
        assert!(changes.len() == 2 * todo.len());

        // Having set up the precise list of changes we're going to
        // make, we now simply make them and return.
        for change in &changes {
            let (x, y, delta) = (change.x, change.y, change.delta);

            // Check we're not trying to add an existing mine or remove
            // an absent one.
            assert!((delta < 0) ^ !self.grid[at(x, y)]);

            // Actually make the change.
            self.grid[at(x, y)] = delta > 0;

            // Update any numbers already present in the grid.
            for dy in -1..=1 {
                for dx in -1..=1 {
                    if x + dx >= 0
                        && x + dx < w
                        && y + dy >= 0
                        && y + dy < h
                        && grid[at(x + dx, y + dy)] != COVERED
                    {
                        if dx == 0 && dy == 0 {
                            // The square itself is marked as known in
                            // the grid. Mark it as a mine if it's a
                            // mine, or else work out its number.
                            if delta > 0 {
                                grid[at(x, y)] = FLAGGED;
                                self.nflagged += 1;
                            } else {
                                self.nflagged -= 1;
                                let mut minecount = 0;
                                for dy2 in -1..=1 {
                                    for dx2 in -1..=1 {
                                        if x + dx2 >= 0
                                            && x + dx2 < w
                                            && y + dy2 >= 0
                                            && y + dy2 < h
                                            && self.grid[at(x + dx2, y + dy2)]
                                        {
                                            minecount += 1;
                                        }
                                    }
                                }
                                grid[at(x, y)] = minecount;
                            }
                        } else if grid[at(x + dx, y + dy)] >= 0 {
                            grid[at(x + dx, y + dy)] += delta as i8;
                        }
                    }
                }
            }
        }

        Some(changes)
    }
}

/// Lays `n` mines in a grid, none within one square of (x, y); with
/// `unique`, such that the grid can be solved from there by deduction.
fn minegen(w: i32, h: i32, n: i32, x: i32, y: i32, unique: bool, rs: &mut RandomState) -> Vec<bool> {
    let wh = (w * h) as usize;
    let mut ret = vec![false; wh];
    let mut ntries = 0;
    let mut tmp: Vec<i32> = Vec::with_capacity(wh);
    let mut solvegrid: Vec<i8> = Vec::new();

    loop {
        ntries += 1;
        ret.fill(false);

        // Start by placing n mines, none of which is at x,y or within
        // one square of it.

        // Write down the list of possible mine locations.
        tmp.clear();
        for i in 0..h {
            for j in 0..w {
                if (i - y).abs() > 1 || (j - x).abs() > 1 {
                    tmp.push(i * w + j);
                }
            }
        }

        // Now pick n off the list at random.
        let mut k = tmp.len();
        for _ in 0..n {
            let i = rs.upto(k as _) as usize;
            ret[tmp[i] as usize] = true;
            k -= 1;
            tmp[i] = tmp[k];
        }

        if !unique {
            return ret;
        }

        // Now set up a results grid to run the solver in, and a
        // context for the solver to open squares. Then run the solver
        // repeatedly; if the number of perturb steps ever goes up or
        // it ever returns -1, give up completely.
        solvegrid.clear();
        solvegrid.resize(wh, COVERED);
        let mut ctx = MineCtx::new(&mut ret, w, h, x, y, ntries > 100, &mut *rs);

        let success = loop {
            solvegrid.fill(COVERED);
            solvegrid[(y * w + x) as usize] = ctx.open(x, y) as i8;
            assert!(solvegrid[(y * w + x) as usize] == 0); // by deliberate arrangement

            let solveret = minesolve(w, h, n, &mut solvegrid, &mut ctx);
            if solveret < 0 {
                break false;
            } else if solveret == 0 {
                break true;
            }
        };

        if success {
            return ret;
        }
    }
}

/// The description of a layout: the starting square and the mines as a
/// bitmap in hex, lightly disguised unless asked otherwise so that the
/// answer cannot be read at a glance from a game ID.
fn describe_layout(grid: &[bool], x: i32, y: i32, obfuscate: bool) -> String {
    let area = grid.len();

    // Set up the mine bitmap and obfuscate it.
    let mut bmp = vec![0u8; area.div_ceil(8)];
    for (i, &mine) in grid.iter().enumerate() {
        if mine {
            bmp[i / 8] |= 0x80 >> (i % 8);
        }
    }
    if obfuscate {
        unsafe { ffi::obfuscate_bitmap(bmp.as_mut_ptr(), area as _, false) };
    }

    // Now encode the resulting bitmap in hex. We can work to nibble
    // rather than byte granularity, since the obfuscation function
    // guarantees to return a bit string of the same length as its input.
    let mut ret = format!("{x},{y},{}", if obfuscate { 'm' } else { 'u' }); // 'm' == masked
    for i in 0..area.div_ceil(4) {
        let mut v = bmp[i / 2];
        if i % 2 == 0 {
            v >>= 4;
        }
        ret.push(b"0123456789abcdef"[(v & 0xf) as usize] as char);
    }
    ret
}

/// Opens a square, making the layout first if this is the first, and
/// spreading outwards from squares with no mines round them. Returns -1
/// if it was a mine.
fn open_square(state: &mut State, x: i32, y: i32) -> i32 {
    let (w, h) = (state.w, state.h);
    let mut layout = state.layout.borrow_mut();

    if layout.mines.is_none() {
        // We have a preliminary game in which the mine layout hasn't
        // been generated yet. Generate it based on the initial click
        // location.
        let (n, unique, me) = (layout.n, layout.unique, layout.me);
        let mut rs = layout.rs.take().expect("an unstarted game has its random state");
        let made = minegen(w, h, n, x, y, unique, &mut rs);
        let desc = describe_layout(&made, x, y, true);
        layout.mines = Some(made);

        // Record the first-click location, so that if the user undoes
        // this move they can still remember where it was.
        layout.startx = x;
        layout.starty = y;

        // Find the trailing substring of the game description
        // corresponding to just the mine layout; we will use this as our
        // second `private' game ID for serialisation.
        let bytes = desc.as_bytes();
        let mut p = digits(bytes);
        if bytes.get(p) == Some(&b',') {
            p += 1;
        }
        p += digits(&bytes[p..]);
        if bytes.get(p) == Some(&b',') {
            p += 1;
        }
        assert!(bytes[p] == b'm');
        if !me.is_null() {
            let mut c_desc = Vec::with_capacity(bytes.len() + 1);
            c_desc.extend_from_slice(bytes);
            c_desc.push(0);
            unsafe {
                ffi::midend_supersede_game_desc(
                    me,
                    c_desc.as_ptr() as *const c_char,
                    c_desc[p..].as_ptr() as *const c_char,
                );
            }
        }
    }

    let mined = layout.mines.as_ref().expect("the layout exists by now");
    let at = |x: i32, y: i32| (y * w + x) as usize;

    if mined[at(x, y)] {
        // The player has landed on a mine. Bad luck. Expose the mine
        // that killed them, but not the rest (in case they want to
        // Undo and carry on playing).
        state.dead = true;
        state.grid[at(x, y)] = MINE_HIT;
        return -1;
    }

    // Otherwise, the player has opened a safe square. Work out its
    // number, and if that is zero open every covered square round it,
    // and so on. (The C sweeps the whole grid repeatedly until nothing
    // changes; a list of squares to visit gives the same result.)
    const PENDING: i8 = -10;
    state.grid[at(x, y)] = PENDING;
    let mut pending = vec![(x, y)];
    while let Some((xx, yy)) = pending.pop() {
        let mut v = 0;
        for dx in -1..=1 {
            for dy in -1..=1 {
                if xx + dx >= 0 && xx + dx < w && yy + dy >= 0 && yy + dy < h && mined[at(xx + dx, yy + dy)] {
                    v += 1;
                }
            }
        }
        state.grid[at(xx, yy)] = v;

        if v == 0 {
            for dx in -1..=1 {
                for dy in -1..=1 {
                    if xx + dx >= 0
                        && xx + dx < w
                        && yy + dy >= 0
                        && yy + dy < h
                        && state.grid[at(xx + dx, yy + dy)] == COVERED
                    {
                        state.grid[at(xx + dx, yy + dy)] = PENDING;
                        pending.push((xx + dx, yy + dy));
                    }
                }
            }
        }
    }

    // If the player has already lost, don't let them win as well.
    if state.dead {
        return 0;
    }

    // Finally, scan the grid and see if exactly as many squares are
    // still covered as there are mines. If so, set the `won' flag and
    // fill in mine markers on all covered squares.
    let ncovered = state.grid.iter().filter(|&&v| v < 0).count();
    let nmines = mined.iter().filter(|&&mine| mine).count();
    assert!(ncovered >= nmines);
    if ncovered == nmines {
        for v in state.grid.iter_mut() {
            if *v < 0 {
                *v = FLAGGED;
            }
        }
        state.won = true;
    }

    0
}

impl State {
    fn at(&self, x: i32, y: i32) -> i8 {
        self.grid[(y * self.w + x) as usize]
    }

    fn in_grid(&self, x: i32, y: i32) -> bool {
        x >= 0 && x < self.w && y >= 0 && y < self.h
    }

    /// How many flags there are on and around a square.
    fn flags_around(&self, cx: i32, cy: i32) -> i32 {
        let mut n = 0;
        for dy in -1..=1 {
            for dx in -1..=1 {
                if self.in_grid(cx + dx, cy + dy) && self.at(cx + dx, cy + dy) == FLAGGED {
                    n += 1;
                }
            }
        }
        n
    }

    /// Whether a square is known (to the program) to hold a mine.
    fn is_mine(&self, x: i32, y: i32) -> bool {
        self.layout.borrow().mines.as_ref().is_some_and(|m| m[(y * self.w + x) as usize])
    }

    /// The move for a click on an open number: if as many flags surround
    /// it as it says, open the rest.
    fn uncover(&self, ui: &mut Ui, cx: i32, cy: i32) -> Move {
        // Clear all neighbours of a square. This only works if the
        // square is uncovered _and_ the number of flags round it equals
        // its mine count.
        if self.at(cx, cy) > 0 && ui.validradius == 1 && self.flags_around(cx, cy) == self.at(cx, cy) as i32 {
            // Now see if any of the squares we're clearing contains a
            // mine (which will happen iff you've incorrectly marked the
            // mines around the clicked square). If so, we open _just_
            // those squares, to reveal as little additional information
            // as we can.
            let mut buf = String::new();
            for dy in -1..=1 {
                for dx in -1..=1 {
                    if self.in_grid(cx + dx, cy + dy)
                        && self.at(cx + dx, cy + dy) != FLAGGED
                        && self.is_mine(cx + dx, cy + dy)
                    {
                        if !buf.is_empty() {
                            buf.push(';');
                        }
                        let _ = write!(buf, "O{},{}", cx + dx, cy + dy);
                    }
                }
            }

            if !buf.is_empty() {
                ui.deaths += 1;
            } else {
                let _ = write!(buf, "C{cx},{cy}");
            }
            return Move::Make(buf);
        }

        Move::UiUpdate
    }
}

/// Reads "x,y" off the front of a move.
fn scan_pair(mv: &[u8]) -> Option<(i32, i32)> {
    let (x, rest) = scan_int(mv)?;
    let (y, _) = scan_int(rest.strip_prefix(b",")?)?;
    Some((x, y))
}

fn hex_value(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        b'A'..=b'F' => c - b'A' + 10,
        _ => 0,
    }
}

fn highlight_width(tilesize: i32) -> i32 {
    if tilesize / 10 != 0 {
        tilesize / 10
    } else {
        1
    }
}

fn draw_tile(dr: &mut Drawing, ts: i32, x: i32, y: i32, mut v: i32, mut bg: i32) {
    dr.clip(x, y, ts, ts);

    if v < 0 {
        if v == -22 || v == -23 || v == -24 {
            v += 20;

            // Omit the highlights in this case.
            dr.rect(x, y, ts, ts, if bg == COL_BACKGROUND { COL_BACKGROUND2 } else { bg });
            dr.line(x, y, x + ts - 1, y, COL_LOWLIGHT);
            dr.line(x, y, x, y + ts - 1, COL_LOWLIGHT);
        } else {
            // Draw highlights to indicate the square is covered.
            if dr.modern() {
                // The app's look: a flat tile, lighter than the board.
                let face = if bg == COL_BACKGROUND { COL_HIGHLIGHT } else { bg };
                dr.tile(x, y, ts, ts, face, COL_LOWLIGHT, COL_BACKGROUND2);
            } else {
                let mut coords = [x + ts - 1, y + ts - 1, x + ts - 1, y, x, y + ts - 1];
                dr.polygon(&coords, COL_LOWLIGHT, COL_LOWLIGHT);

                coords[0] = x;
                coords[1] = y;
                dr.polygon(&coords, COL_HIGHLIGHT, COL_HIGHLIGHT);

                let hw = highlight_width(ts);
                dr.rect(x + hw, y + hw, ts - 2 * hw, ts - 2 * hw, bg);
            }
        }

        if v == -1 {
            // Draw a flag.
            let pt = |dx: f32, dy: f32| [x + (ts as f32 * dx) as i32, y + (ts as f32 * dy) as i32];
            let base =
                [pt(0.6, 0.35), pt(0.6, 0.7), pt(0.8, 0.8), pt(0.25, 0.8), pt(0.55, 0.7), pt(0.55, 0.35)];
            dr.polygon(base.as_flattened(), COL_FLAGBASE, COL_FLAGBASE);
            let flag = [pt(0.6, 0.2), pt(0.6, 0.5), pt(0.2, 0.35)];
            dr.polygon(flag.as_flattened(), COL_FLAG, COL_FLAG);
        } else if v == -3 {
            // Draw a question mark.
            dr.text(
                x + ts / 2,
                y + ts / 2,
                ffi::FONT_VARIABLE,
                ts * 6 / 8,
                ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                COL_QUERY,
                "?",
            );
        } else if v == -4 {
            // The 'start here' cross.
            let c0 = ts / 4;
            let c1 = ts - 1 - c0;
            dr.line(x + c0, y + c0, x + c1, y + c1, COL_MINE);
            dr.line(x + c0, y + c1, x + c1, y + c0, COL_MINE);
        }
    } else {
        // Clear the square to the background colour, and draw thin grid
        // lines along the top and left.
        //
        // Exception is that for value 65 (mine we've just trodden on),
        // we clear the square to COL_BANG.
        if v & 32 != 0 {
            bg = COL_WRONGNUMBER;
            v &= !32;
        }
        dr.rect(
            x,
            y,
            ts,
            ts,
            if v == 65 {
                COL_BANG
            } else if bg == COL_BACKGROUND {
                COL_BACKGROUND2
            } else {
                bg
            },
        );
        dr.line(x, y, x + ts - 1, y, COL_LOWLIGHT);
        dr.line(x, y, x, y + ts - 1, COL_LOWLIGHT);

        if v > 0 && v <= 8 {
            // Mark a number.
            let digit = [b'0' + v as u8];
            dr.text(
                x + ts / 2,
                y + ts / 2,
                ffi::FONT_VARIABLE,
                ts * 7 / 8,
                ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                (COL_1 - 1) + v,
                core::str::from_utf8(&digit).expect("a digit"),
            );
        } else if v >= 64 {
            // Mark a mine.
            let cx = x + ts / 2;
            let cy = y + ts / 2;
            let r = ts / 2 - 3;

            dr.circle(cx, cy, 5 * r / 6, COL_MINE, COL_MINE);
            dr.rect(cx - r / 6, cy - r, 2 * (r / 6) + 1, 2 * r + 1, COL_MINE);
            dr.rect(cx - r, cy - r / 6, 2 * r + 1, 2 * (r / 6) + 1, COL_MINE);
            dr.rect(cx - r / 3, cy - r / 3, r / 3, r / 4, COL_HIGHLIGHT);

            if v == 66 {
                // Cross through the mine.
                for dx in -1..=1 {
                    dr.line(x + 3 + dx, y + 2, x + ts - 3 + dx, y + ts - 2, COL_CROSS);
                    dr.line(x + ts - 3 + dx, y + 2, x + 3 + dx, y + ts - 2, COL_CROSS);
                }
            }
        }
    }

    dr.unclip();
    dr.update(x, y, ts, ts);
}

pub struct Mines;

impl Game for Mines {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Mines";
    const WINHELP_TOPIC: &'static CStr = c"games.mines";
    const HTMLHELP_TOPIC: &'static CStr = c"mines";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const IS_TIMED: bool = true;
    // BUTTON_BEATS(LEFT_BUTTON, RIGHT_BUTTON) | REQUIRE_RBUTTON
    const FLAGS: i32 = (1 << (ffi::RIGHT_BUTTON - ffi::LEFT_BUTTON)) | ffi::REQUIRE_RBUTTON;
    const HAS_UI_ENCODING: bool = true;
    const HAS_PUBLIC_DESC: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 9, h: 9, n: 10, unique: true, first_click_x: -1, first_click_y: -1 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        // The build is for small screens, which leave out the two 30x16
        // presets.
        const PRESETS: [(i32, i32, i32); 4] = [(9, 9, 10), (9, 9, 35), (16, 16, 40), (16, 16, 99)];
        let &(w, h, n) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((
            format!("{w}x{h}, {n} mines"),
            Params { w, h, n, unique: true, first_click_x: -1, first_click_y: -1 },
        ))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;
        params.w = atoi(p);
        p = &p[digits(p)..];
        if p.first() == Some(&b'x') {
            p = &p[1..];
            params.h = atoi(p);
            p = &p[digits(p)..];
        } else {
            params.h = params.w;
        }
        if p.first() == Some(&b'n') {
            p = &p[1..];
            params.n = atoi(p);
            let skip = p.iter().take_while(|&&c| c == b'.' || c.is_ascii_digit()).count();
            p = &p[skip..];
        } else if params.h > 0 && params.w > 0 && params.w <= i32::MAX / params.h {
            params.n = params.w * params.h / 10;
        }

        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            match c {
                b'a' => params.unique = false,
                b'X' => {
                    params.first_click_x = atoi(p);
                    p = &p[digits(p)..];
                }
                b'Y' => {
                    params.first_click_y = atoi(p);
                    p = &p[digits(p)..];
                }
                _ => {} // skip any other gunk
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.w, params.h);
        // Mine count is a generation-time parameter, since it can be
        // deduced from the mine bitmap!
        if full {
            let _ = write!(ret, "n{}", params.n);
            if !params.unique {
                ret.push('a');
            }
            if params.first_click_x >= 0 {
                let _ = write!(ret, "X{}", params.first_click_x);
            }
            if params.first_click_y >= 0 {
                let _ = write!(ret, "Y{}", params.first_click_y);
            }
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::String { name: c"Mines", kw: None, value: format!("{}", params.n) },
            ConfigItem::Boolean { name: c"Ensure solubility", kw: None, value: params.unique },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        let (w, h) = (atoi(cfg.string(0)), atoi(cfg.string(1)));
        let mut n = atoi(cfg.string(2));
        if cfg.string(2).contains(&b'%') {
            n = n.wrapping_mul(w.wrapping_mul(h)) / 100;
        }
        Params { w, h, n, unique: cfg.boolean(3), first_click_x: -1, first_click_y: -1 }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        // Lower limit on grid size: each dimension must be at least 3.
        // 1 is theoretically workable if rather boring, but 2 is a real
        // problem: there is often _no_ way to generate a uniquely
        // solvable 2xn Mines grid. You either run into two mines blocking
        // the way and no idea what's behind them, or one mine and no way
        // to know which of the two rows it's in. If the mine count is
        // even you can create a soluble grid by packing all the mines at
        // one end (so that when you hit a two-mine wall there are only
        // as many covered squares left as there are mines); but if it's
        // odd, you are doomed, because you _have_ to have a gap
        // somewhere which you can't determine the position of.
        if full && params.unique && (params.w <= 2 || params.h <= 2) {
            return Some(c"Width and height must both be greater than two");
        }
        if params.w < 1 || params.h < 1 {
            return Some(c"Width and height must both be at least one");
        }
        if params.w > i16::MAX as i32 || params.h > i16::MAX as i32 {
            return Some(c"Neither width nor height may be unreasonably large");
        }
        // We use random_upto() to place mines, and its maximum limit is
        // 2^28-1.
        if params.w > ((1 << 28) - 1) / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.n < 0 {
            return Some(c"Mine count may not be negative");
        }
        if params.n < 1 {
            return Some(c"Number of mines must be greater than zero");
        }
        if params.n > params.w * params.h - 9 {
            return Some(c"Too many mines for grid size");
        }
        if params.first_click_x >= params.w {
            return Some(c"First-click x coordinate must be inside the grid");
        }
        if params.first_click_y >= params.h {
            return Some(c"First-click y coordinate must be inside the grid");
        }

        // FIXME: Need more constraints here. Not sure what the sensible
        // limits for Minesweeper actually are. The limits probably ought
        // to change, however, depending on uniqueness.
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, interactive: bool) -> NewDesc {
        // We generate the coordinates of an initial click even if they
        // aren't actually used. This has the effect of harmonising the
        // random number usage between interactive and batch use: if you
        // use `mines --generate' with an explicit random seed, you
        // should get exactly the same results as if you type the same
        // random seed into the interactive game and click in the same
        // initial location. (Of course you won't get the same grid if
        // you click in a _different_ initial location, but there's
        // nothing to be done about that.)
        let mut x = rs.upto(params.w as _) as i32;
        let mut y = rs.upto(params.h as _) as i32;
        if params.first_click_x >= 0 {
            x = params.first_click_x;
        }
        if params.first_click_y >= 0 {
            y = params.first_click_y;
        }

        let desc = if !interactive {
            // For batch-generated grids, pre-open one square.
            let grid = minegen(params.w, params.h, params.n, x, y, params.unique, rs);
            describe_layout(&grid, x, y, true)
        } else {
            // The layout is made at the first click; until then the
            // game is described by the state of the random numbers.
            let encoded = rs.encode();
            format!(
                "r{},{},{}",
                params.n,
                if params.unique { 'u' } else { 'a' },
                core::str::from_utf8(&encoded).expect("hex digits")
            )
        };
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let wh = params.w * params.h;
        let is_digit = |p: &[u8]| p.first().is_some_and(u8::is_ascii_digit);
        let mut p = desc;

        if p.first() == Some(&b'r') {
            p = &p[1..];
            if !is_digit(p) {
                return Some(c"No initial mine count in game description");
            }
            if atoi(p) > wh - 9 {
                return Some(c"Too many mines for grid size");
            }
            p = &p[digits(p)..]; // skip over mine count
            if p.first() != Some(&b',') {
                return Some(c"No ',' after initial x-coordinate in game description");
            }
            p = &p[1..];
            if p.first() != Some(&b'u') && p.first() != Some(&b'a') {
                return Some(c"No uniqueness specifier in game description");
            }
            p = &p[1..];
            if p.first() != Some(&b',') {
                return Some(c"No ',' after uniqueness specifier in game description");
            }
            // now ignore the rest
        } else {
            if is_digit(p) {
                let x = atoi(p);
                if x < 0 || x >= params.w {
                    return Some(c"Initial x-coordinate was out of range");
                }
                p = &p[digits(p)..]; // skip over x coordinate
                if p.first() != Some(&b',') {
                    return Some(c"No ',' after initial x-coordinate in game description");
                }
                p = &p[1..]; // eat comma
                if !is_digit(p) {
                    return Some(c"No initial y-coordinate in game description");
                }
                let y = atoi(p);
                if y < 0 || y >= params.h {
                    return Some(c"Initial y-coordinate was out of range");
                }
                p = &p[digits(p)..]; // skip over y coordinate
                if p.first() != Some(&b',') {
                    return Some(c"No ',' after initial y-coordinate in game description");
                }
                p = &p[1..]; // eat comma
            }
            // eat `m' for `masked' or `u' for `unmasked', if present
            if matches!(p.first(), Some(&b'm') | Some(&b'u')) {
                p = &p[1..];
            }
            // now just check length of remainder
            if p.len() as i64 != ((wh + 3) / 4) as i64 {
                return Some(c"Game description is wrong length");
            }
        }

        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        Self::new_game_in_midend(core::ptr::null_mut(), params, desc)
    }

    fn new_game_in_midend(me: *mut ffi::midend, params: &Params, desc: &[u8]) -> State {
        let wh = (params.w * params.h) as usize;
        let mut layout = Layout {
            mines: None,
            n: 0,
            unique: false,
            rs: None,
            me: core::ptr::null_mut(),
            startx: -1,
            starty: -1,
        };
        let mut p = desc;
        let eat = |p: &mut &[u8]| {
            if !p.is_empty() {
                *p = &p[1..];
            }
        };
        let mut start = None;

        if p.first() == Some(&b'r') {
            p = &p[1..];
            layout.n = atoi(p);
            p = &p[digits(p)..]; // skip over mine count
            eat(&mut p); // eat comma
            layout.unique = p.first() != Some(&b'a');
            eat(&mut p);
            eat(&mut p); // eat comma

            layout.rs = Some(RandomState::decode(p));
            layout.me = me;
        } else {
            let (mut x, mut y) = (-1, -1);
            if p.first().is_some_and(u8::is_ascii_digit) {
                x = atoi(p);
                p = &p[digits(p)..]; // skip over x coordinate
                eat(&mut p); // eat comma
                y = atoi(p);
                p = &p[digits(p)..]; // skip over y coordinate
                eat(&mut p); // eat comma
            }

            let masked = if p.first() == Some(&b'm') {
                p = &p[1..];
                true
            } else {
                if p.first() == Some(&b'u') {
                    p = &p[1..];
                }
                // We permit game IDs to be entered by hand without the
                // masking transformation.
                false
            };

            let mut bmp = vec![0u8; wh.div_ceil(8)];
            for i in 0..wh.div_ceil(4) {
                // validate_desc has checked the length
                bmp[i / 2] |= hex_value(p[i]) << (4 * (1 - (i % 2)));
            }

            if masked {
                unsafe { ffi::obfuscate_bitmap(bmp.as_mut_ptr(), wh as _, true) };
            }

            layout.mines = Some((0..wh).map(|i| bmp[i / 8] & (0x80 >> (i % 8)) != 0).collect());

            if x >= 0 && y >= 0 {
                start = Some((x, y));
            }
        }

        let mut state = State {
            w: params.w,
            h: params.h,
            dead: false,
            won: false,
            used_solve: false,
            layout: Rc::new(RefCell::new(layout)),
            grid: vec![COVERED; wh],
        };
        if let Some((x, y)) = start {
            open_square(&mut state, x, y);
        }
        state
    }

    /// A game restored from a save file is described privately by its
    /// layout alone; the public description says where it was started.
    fn set_public_desc(state: &mut State, pubdesc: &[u8]) {
        let (mut x, mut y) = (-1, -1);
        if pubdesc.first().is_some_and(u8::is_ascii_digit) {
            x = atoi(pubdesc);
            let mut p = &pubdesc[digits(pubdesc)..]; // skip over x coordinate
            if !p.is_empty() {
                p = &p[1..]; // eat comma
            }
            y = atoi(p);
        }
        if x >= 0 && y >= 0 && x < state.w && y < state.h {
            let mut layout = state.layout.borrow_mut();
            layout.startx = x;
            layout.starty = y;
        }
    }

    fn solve(state: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if state.layout.borrow().mines.is_none() {
            return Err(c"Game has not been started yet");
        }
        Ok(String::from("S"))
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let mut ret = String::with_capacity(((state.w + 1) * state.h) as usize);
        for row in state.grid.chunks(state.w as usize) {
            for &v in row {
                ret.push(match v {
                    0 => '-',
                    1..=8 => (b'0' + v as u8) as char,
                    FLAGGED => '*',
                    COVERED | QUERIED => '?',
                    _ => '!',
                });
            }
            ret.push('\n');
        }
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            hx: -1,
            hy: -1,
            hradius: 0,
            validradius: 0,
            deaths: 0,
            completed: false,
            flash_is_death: false, // *shrug*
            cur_x: 0,
            cur_y: 0,
            cur_visible: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
        }
    }

    fn encode_ui(ui: &Ui) -> Option<String> {
        // The deaths counter and completion status need preserving
        // across a serialisation.
        let mut buf = format!("D{}", ui.deaths);
        if ui.completed {
            buf.push('C');
        }
        Some(buf)
    }

    fn decode_ui(ui: &mut Ui, encoding: &[u8], _state: Option<&State>) {
        let mut rest = encoding;
        if let Some(after) = encoding.strip_prefix(b"D") {
            if let Some((deaths, after)) = scan_int(after) {
                ui.deaths = deaths;
                rest = after;
            }
        }
        if rest.first() == Some(&b'C') {
            ui.completed = true;
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        if new.won {
            ui.completed = true;
        }
        new.won && !new.used_solve && old.is_some_and(|old| !old.won)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        let (cx, cy) = (ui.cur_x, ui.cur_y);
        let v = state.at(cx, cy);

        if state.dead || state.won || !ui.cur_visible {
            return c"";
        }
        if button == ffi::CURSOR_SELECT2 {
            return match v {
                COVERED => c"Mark",
                FLAGGED => c"Unmark",
                _ => c"",
            };
        }
        if button == ffi::CURSOR_SELECT {
            if v == COVERED || v == QUERIED {
                return c"Uncover";
            }
            if v == 0 {
                return c"";
            }
            // Count mine markers.
            if state.flags_around(cx, cy) == v as i32 {
                return c"Clear";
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
        if state.dead || state.won {
            return Move::Unused; // no further moves permitted
        }

        let ts = ds.map_or(PREFERRED_TILE_SIZE, |ds| ds.tilesize);
        let from_coord = |v: i32| (v - BORDER + ts) / ts - 1;
        let (cx, cy) = (from_coord(x), from_coord(y));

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
        }
        if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            let v = state.at(ui.cur_x, ui.cur_y);

            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            if button == ffi::CURSOR_SELECT2 {
                // As for RIGHT_BUTTON; only works on covered square.
                if v != COVERED && v != FLAGGED {
                    return Move::NoEffect;
                }
                return Move::Make(format!("F{},{}", ui.cur_x, ui.cur_y));
            }
            // Otherwise, treat as LEFT_BUTTON, for a single square.
            if v == COVERED || v == QUERIED {
                if state.is_mine(ui.cur_x, ui.cur_y) {
                    ui.deaths += 1;
                }
                return Move::Make(format!("O{},{}", ui.cur_x, ui.cur_y));
            }
            ui.validradius = 1;
            return state.uncover(ui, ui.cur_x, ui.cur_y);
        }

        if matches!(button, ffi::LEFT_BUTTON | ffi::LEFT_DRAG | ffi::MIDDLE_BUTTON | ffi::MIDDLE_DRAG) {
            if !state.in_grid(cx, cy) {
                return Move::Unused;
            }

            // Mouse-downs and mouse-drags just cause highlighting
            // updates.
            ui.hx = cx;
            ui.hy = cy;
            ui.hradius = if state.at(cx, cy) >= 0 { 1 } else { 0 };
            if button == ffi::LEFT_BUTTON {
                ui.validradius = ui.hradius;
            } else if button == ffi::MIDDLE_BUTTON {
                ui.validradius = 1;
            }
            ui.cur_visible = false;
            return Move::UiUpdate;
        }

        if button == ffi::RIGHT_BUTTON {
            if !state.in_grid(cx, cy) {
                return Move::Unused;
            }

            // Right-clicking only works on a covered square, and it
            // toggles between -1 (marked as mine) and -2 (not marked as
            // mine).
            //
            // FIXME: question marks.
            ui.cur_visible = false;
            if state.at(cx, cy) != COVERED && state.at(cx, cy) != FLAGGED {
                ui.validradius = 1;
                return state.uncover(ui, cx, cy);
            }

            return Move::Make(format!("F{cx},{cy}"));
        }

        if button == ffi::LEFT_RELEASE || button == ffi::MIDDLE_RELEASE {
            ui.hx = -1;
            ui.hy = -1;
            ui.hradius = 0;

            // At this stage we must never return Unused: we have
            // adjusted the ui, so at worst we return UiUpdate.
            if !state.in_grid(cx, cy) {
                return Move::UiUpdate;
            }

            // Left-clicking on a covered square opens a tile. Not
            // permitted if the tile is marked as a mine, for safety.
            // (Unmark it and _then_ open it.)
            if button == ffi::LEFT_RELEASE
                && (state.at(cx, cy) == COVERED || state.at(cx, cy) == QUERIED)
                && ui.validradius == 0
            {
                // Check if you've killed yourself.
                if state.is_mine(cx, cy) {
                    ui.deaths += 1;
                }
                return Move::Make(format!("O{cx},{cy}"));
            }
            return state.uncover(ui, cx, cy);
        }

        Move::Unused
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        if mv == b"S" {
            from.layout.borrow().mines.as_ref()?; // Game not started.

            let mut ret = from.clone();
            {
                let layout = ret.layout.borrow();
                let mined = layout.mines.as_ref().expect("checked above");
                let (w, h) = (ret.w, ret.h);
                if !ret.dead {
                    // If the player is still alive at the moment of
                    // pressing Solve, expose the entire grid as if it
                    // were a completed solution.
                    for yy in 0..h {
                        for xx in 0..w {
                            let pos = (yy * w + xx) as usize;
                            if mined[pos] {
                                ret.grid[pos] = FLAGGED;
                            } else {
                                let mut v = 0;
                                for dx in -1..=1 {
                                    for dy in -1..=1 {
                                        if xx + dx >= 0
                                            && xx + dx < w
                                            && yy + dy >= 0
                                            && yy + dy < h
                                            && mined[((yy + dy) * w + (xx + dx)) as usize]
                                        {
                                            v += 1;
                                        }
                                    }
                                }
                                ret.grid[pos] = v;
                            }
                        }
                    }
                } else {
                    // If the player pressed Solve _after dying_, show a
                    // full corrections grid in the style of standard
                    // Minesweeper. Players who don't like Mines's
                    // behaviour on death of only showing the mine that
                    // killed you (so that in case of a typo you can undo
                    // and carry on without the rest of the grid being
                    // spoiled) can use this to get the display that
                    // ordinary Minesweeper would have given them.
                    for (pos, v) in ret.grid.iter_mut().enumerate() {
                        if (*v == COVERED || *v == QUERIED) && mined[pos] {
                            *v = MINE_SHOWN;
                        } else if *v == FLAGGED && !mined[pos] {
                            *v = MINE_WRONG;
                        }
                    }
                }
            }
            ret.used_solve = true;
            return Some(ret);
        }

        // Dead players should stop trying to move.
        if from.dead {
            return None;
        }
        let mut ret = from.clone();
        let mut mv = mv;

        while let Some((&c, rest)) = mv.split_first() {
            let (cx, cy) = scan_pair(rest).filter(|&(cx, cy)| from.in_grid(cx, cy))?;
            match c {
                b'F' if ret.at(cx, cy) == FLAGGED || ret.at(cx, cy) == COVERED => {
                    ret.grid[(cy * from.w + cx) as usize] ^= COVERED ^ FLAGGED;
                }
                b'O' => {
                    open_square(&mut ret, cx, cy);
                }
                b'C' => {
                    for dy in -1..=1 {
                        for dx in -1..=1 {
                            if ret.in_grid(cx + dx, cy + dy)
                                && (ret.at(cx + dx, cy + dy) == COVERED
                                    || ret.at(cx + dx, cy + dy) == QUERIED)
                            {
                                open_square(&mut ret, cx + dx, cy + dy);
                            }
                        }
                    }
                }
                _ => return None,
            }

            let end = mv.iter().position(|&ch| ch == b';').map_or(mv.len(), |i| i + 1);
            mv = &mv[end..];
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (BORDER * 2 + tilesize * params.w, BORDER * 2 + tilesize * params.h)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let background = fe.default_colour();
        let mut set = |colour: i32, rgb: [f32; 3]| {
            ret[colour as usize * 3..colour as usize * 3 + 3].copy_from_slice(&rgb);
        };
        set(COL_BACKGROUND, background);
        set(COL_BACKGROUND2, background.map(|c| c * 19.0 / 20.0));
        set(COL_1, [0.0, 0.0, 1.0]);
        set(COL_2, [0.0, 0.5, 0.0]);
        set(COL_3, [1.0, 0.0, 0.0]);
        set(COL_4, [0.0, 0.0, 0.5]);
        set(COL_5, [0.5, 0.0, 0.0]);
        set(COL_6, [0.0, 0.5, 0.5]);
        set(COL_7, [0.0, 0.0, 0.0]);
        set(COL_8, [0.5, 0.5, 0.5]);
        set(COL_MINE, [0.0, 0.0, 0.0]);
        set(COL_BANG, [1.0, 0.0, 0.0]);
        set(COL_CROSS, [1.0, 0.0, 0.0]);
        set(COL_FLAG, [1.0, 0.0, 0.0]);
        set(COL_FLAGBASE, [0.0, 0.0, 0.0]);
        set(COL_QUERY, [0.0, 0.0, 0.0]);
        set(COL_HIGHLIGHT, [1.0, 1.0, 1.0]);
        set(COL_LOWLIGHT, background.map(|c| c * 2.0 / 3.0));
        set(COL_WRONGNUMBER, [1.0, 0.6, 0.6]);
        // Red tinge to a light colour, for the cursor.
        set(COL_CURSOR, [1.0, 1.0 / 2.0, 1.0 / 2.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            w: state.w,
            h: state.h,
            started: false,
            tilesize: 0, // not decided yet
            grid: vec![-99; (state.w * state.h) as usize],
            bg: -1,
            cur_x: -1,
            cur_y: -1,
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
        flashtime: f32,
    ) {
        let ts = ds.tilesize;
        let coord = |v: i32| v * ts + BORDER;

        let bg = if flashtime != 0.0 {
            let frame = (flashtime / FLASH_FRAME) as i32;
            if frame % 2 != 0 {
                if ui.flash_is_death {
                    COL_BACKGROUND
                } else {
                    COL_LOWLIGHT
                }
            } else if ui.flash_is_death {
                COL_BANG
            } else {
                COL_HIGHLIGHT
            }
        } else {
            COL_BACKGROUND
        };

        if !ds.started {
            // Recessed area containing the whole puzzle.
            let mut coords = [0i32; 10];
            coords[0] = coord(state.w) + OUTER_HIGHLIGHT_WIDTH - 1;
            coords[1] = coord(state.h) + OUTER_HIGHLIGHT_WIDTH - 1;
            coords[2] = coord(state.w) + OUTER_HIGHLIGHT_WIDTH - 1;
            coords[3] = coord(0) - OUTER_HIGHLIGHT_WIDTH;
            coords[4] = coords[2] - ts;
            coords[5] = coords[3] + ts;
            coords[8] = coord(0) - OUTER_HIGHLIGHT_WIDTH;
            coords[9] = coord(state.h) + OUTER_HIGHLIGHT_WIDTH - 1;
            coords[6] = coords[8] + ts;
            coords[7] = coords[9] - ts;
            if dr.modern() {
                // The app's look: a rounded outline in place of the recess.
                let (at, hw) = (coord(0) - OUTER_HIGHLIGHT_WIDTH, OUTER_HIGHLIGHT_WIDTH);
                dr.frame(at, at, state.w * ts + 2 * hw, state.h * ts + 2 * hw, hw, COL_LOWLIGHT);
            } else {
                dr.polygon(&coords, COL_HIGHLIGHT, COL_HIGHLIGHT);

                coords[1] = coord(0) - OUTER_HIGHLIGHT_WIDTH;
                coords[0] = coord(0) - OUTER_HIGHLIGHT_WIDTH;
                dr.polygon(&coords, COL_LOWLIGHT, COL_LOWLIGHT);
            }

            ds.started = true;
        }

        let (cx, cy) = if ui.cur_visible { (ui.cur_x, ui.cur_y) } else { (-1, -1) };
        let cmoved = cx != ds.cur_x || cy != ds.cur_y;

        // Now draw the tiles. Also in this loop, count up the number of
        // mines, mine markers, and closed squares.
        let layout = state.layout.borrow();
        let (mut nmines, mut markers, mut closed) = (0, 0, 0);
        for y in 0..ds.h {
            for x in 0..ds.w {
                let pos = (y * ds.w + x) as usize;
                let mut v = state.grid[pos] as i32;

                if v < 0 {
                    closed += 1;
                }
                if v == -1 {
                    markers += 1;
                }
                if layout.mines.as_ref().is_some_and(|m| m[pos]) {
                    nmines += 1;
                }

                if (0..=8).contains(&v) {
                    // Count up the flags around this tile, and if
                    // there are too _many_, highlight the tile.
                    if state.flags_around(x, y) > v {
                        v |= 32;
                    }
                }

                if v == -2 && x == layout.startx && y == layout.starty {
                    v = -4; // 'start here' cross
                }
                if (v == -2 || v == -3 || v == -4)
                    && (x - ui.hx).abs() <= ui.hradius
                    && (y - ui.hy).abs() <= ui.hradius
                {
                    v -= 20;
                }

                // if cursor has moved, force redraw of curr and prev pos
                let cc = cmoved && ((x == cx && y == cy) || (x == ds.cur_x && y == ds.cur_y));

                if ds.grid[pos] as i32 != v || bg != ds.bg || cc {
                    draw_tile(
                        dr,
                        ts,
                        coord(x),
                        coord(y),
                        v,
                        if x == cx && y == cy { COL_CURSOR } else { bg },
                    );
                    ds.grid[pos] = v as i8;
                }
            }
        }
        ds.bg = bg;
        ds.cur_x = cx;
        ds.cur_y = cy;

        if layout.mines.is_none() {
            nmines = layout.n;
        }

        // Update the status bar.
        let mut statusbar = String::new();
        if state.dead {
            statusbar.push_str("DEAD!");
        } else if state.won {
            statusbar.push_str(if state.used_solve { "Auto-solved." } else { "COMPLETED!" });
        } else {
            let safe_closed = closed - nmines;
            let _ = write!(statusbar, "Marked: {markers} / {nmines}");
            if safe_closed > 0 && safe_closed <= 9 {
                // In the situation where there's a very small number of
                // _non_-mine squares left unopened, it's helpful to
                // mention that number in the status line, to save the
                // player from having to count it up painstakingly. This
                // is particularly important if the player has turned up
                // the mine density to the point where game generation
                // resorts to its weird pathological fallback of 'a
                // maze of mines with a few safe squares'.
                //
                // The threshold of 9 squares is arbitrary but sensible.
                if safe_closed == 1 {
                    statusbar.push_str(" (1 safe square remains)");
                } else {
                    let _ = write!(statusbar, " ({safe_closed} safe squares remain)");
                }
            }
        }
        if ui.deaths != 0 {
            let _ = write!(statusbar, "  Deaths: {}", ui.deaths);
        }
        dr.status_bar(&statusbar);
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, dir: i32, ui: &mut Ui) -> f32 {
        if old.used_solve || new.used_solve {
            return 0.0;
        }

        if dir > 0 && !old.dead && !old.won {
            if new.dead {
                ui.flash_is_death = true;
                return 3.0 * FLASH_FRAME;
            }
            if new.won {
                ui.flash_is_death = false;
                return 2.0 * FLASH_FRAME;
            }
        }
        0.0
    }

    fn cursor_location(
        ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        let ts = ds.tilesize;
        ui.cur_visible.then(|| (ui.cur_x * ts + BORDER, ui.cur_y * ts + BORDER, ts, ts))
    }

    fn status(state: &State) -> i32 {
        // We report the game as lost only if the player has used the
        // Solve function to reveal all the mines. Otherwise, we assume
        // they'll undo and continue play.
        if state.won {
            if state.used_solve {
                -1
            } else {
                1
            }
        } else {
            0
        }
    }

    fn timing_state(state: &State, ui: &mut Ui) -> bool {
        !(state.dead || state.won || ui.completed || state.layout.borrow().mines.is_none())
    }
}

crate::export_game!(mines, Mines);

// ----------------------------------------------------------------------
// The ending (the app's own; see `celebrate`). When the field is
// cleared, each flag in turn comes off to show its mine made safe. When
// a mine is trodden on it goes up, and then every flag is marked: a
// green tick if there was a mine under it, a red cross if not.

use crate::celebrate as party;

/// How long the mines or the marks take to appear, one after another.
const SCENE_SPREAD: f32 = 2.0;
/// How long the explosion lasts.
const SCENE_BANG: f32 = 1.2;

fn scene_length(state: &State) -> f32 {
    if state.dead {
        SCENE_BANG + SCENE_SPREAD + 0.4
    } else {
        SCENE_SPREAD + 0.6
    }
}

/// Whether a mine has just gone off: the scene plays then too.
fn scene_also(state: &State) -> bool {
    state.dead && !state.used_solve
}

/// A tick or a cross in a disc, `r` in radius.
fn scene_mark(dr: &mut Drawing, cx: f32, cy: f32, r: f32, good: bool) {
    if r < 2.0 {
        return;
    }
    let colour = if good { party::GREEN } else { party::RED };
    dr.circle(cx as i32, cy as i32, r as i32, colour, party::WHITE);
    let pen = (r * 0.3).max(1.0);
    let k = r * 0.5;
    if good {
        dr.thick_line(pen, cx - k, cy, cx - k * 0.25, cy + k * 0.7, party::WHITE);
        dr.thick_line(pen, cx - k * 0.25, cy + k * 0.7, cx + k, cy - k * 0.65, party::WHITE);
    } else {
        dr.thick_line(pen, cx - k, cy - k, cx + k, cy + k, party::WHITE);
        dr.thick_line(pen, cx - k, cy + k, cx + k, cy - k, party::WHITE);
    }
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    if ts < 4.0 {
        return;
    }
    let origin = |x: i32, y: i32| (BORDER + x * ds.tilesize, BORDER + y * ds.tilesize);
    // Each flag has its moment, in an order that looks like chance.
    let turn = |x: i32, y: i32| SCENE_SPREAD * party::chance((y * state.w + x) as u32, 7);
    let layout = state.layout.borrow();
    let mined = |x: i32, y: i32| layout.mines.as_ref().is_some_and(|m| m[(y * state.w + x) as usize]);

    if state.dead {
        // The flags are judged once the smoke has cleared.
        for y in 0..state.h {
            for x in 0..state.w {
                let v = state.at(x, y);
                if v != FLAGGED && v != MINE_WRONG {
                    continue;
                }
                let at = SCENE_BANG * 0.8 + turn(x, y);
                let pop = party::ease_out(party::phase(t, at, at + 0.2));
                let (ox, oy) = origin(x, y);
                let good = v == FLAGGED && mined(x, y);
                scene_mark(dr, ox as f32 + ts * 0.68, oy as f32 + ts * 0.68, ts * 0.3 * pop, good);
            }
        }
        // The mine that was trodden on: a flash, a ball of fire with
        // sparks thrown out of it, and smoke.
        for y in 0..state.h {
            for x in 0..state.w {
                if state.at(x, y) != MINE_HIT {
                    continue;
                }
                let (ox, oy) = origin(x, y);
                let (cx, cy) = (ox as f32 + ts / 2.0, oy as f32 + ts / 2.0);
                let p = party::phase(t, 0.0, SCENE_BANG);
                if p < 1.0 {
                    let swell = party::ease_out(party::phase(p, 0.0, 0.35));
                    let fade = 1.0 - party::phase(p, 0.35, 0.8);
                    for (colour, size) in
                        [(party::RED, 1.6), (party::ORANGE, 1.2), (party::GOLD, 0.8), (party::WHITE, 0.4)]
                    {
                        let r = ts * size * swell * fade;
                        if r >= 1.0 {
                            dr.circle(cx as i32, cy as i32, r as i32, colour, colour);
                        }
                    }
                    party::burst(dr, cx, cy, ts * 3.2, p, 18, 1, party::ORANGE);
                    party::burst(dr, cx, cy, ts * 2.2, p, 12, 2, party::BLACK);
                    for k in 0..4u32 {
                        let a = party::TURN * k as f32 / 4.0 + 0.6;
                        let (sx, sy) = (cx + ts * 0.7 * party::cos(a), cy + ts * 0.7 * party::sin(a));
                        party::puff(dr, sx, sy, ts * 1.6, party::phase(p, 0.25, 1.0), k + 5, party::GREY);
                    }
                }
            }
        }
    } else {
        // (After Solve the mines are shown, not flagged: those count too.)
        for y in 0..state.h {
            for x in 0..state.w {
                let v = state.at(x, y);
                if (v != FLAGGED && v != MINE_SHOWN) || t < turn(x, y) {
                    continue;
                }
                let since = t - turn(x, y);
                let (ox, oy) = origin(x, y);
                let (cx, cy) = (ox as f32 + ts / 2.0, oy as f32 + ts / 2.0);
                // The square opened, and the mine in it gone grey: safe.
                draw_tile(dr, ds.tilesize, ox, oy, 0, COL_BACKGROUND);
                let r = ts / 2.0 - 3.0;
                if r >= 2.0 {
                    let body = (r * 5.0 / 6.0) as i32;
                    let arm = (r / 6.0) as i32;
                    dr.circle(cx as i32, cy as i32, body, party::GREY, party::GREY);
                    dr.rect(cx as i32 - arm, (cy - r) as i32, 2 * arm + 1, (2.0 * r) as i32 + 1, party::GREY);
                    dr.rect((cx - r) as i32, cy as i32 - arm, (2.0 * r) as i32 + 1, 2 * arm + 1, party::GREY);
                    dr.circle(
                        (cx - r * 0.25) as i32,
                        (cy - r * 0.25) as i32,
                        (r / 6.0).max(1.0) as i32,
                        party::PALE,
                        party::PALE,
                    );
                }
                let pop = party::ease_out(party::phase(since, 0.1, 0.3));
                scene_mark(dr, ox as f32 + ts * 0.7, oy as f32 + ts * 0.7, ts * 0.26 * pop, true);
                party::puff(dr, cx, cy, ts * 1.1, since / 0.5, (y * state.w + x) as u32, party::PALE);
            }
        }
    }
    dr.update(0, 0, 2 * BORDER + state.w * ds.tilesize, 2 * BORDER + state.h * ds.tilesize);
}

pub static SCENE: party::Scene =
    crate::scene!(c"Mines", State, DrawState, Ui, scene_length, scene_draw, scene_also);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_mines: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(state: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_mines) }
    }

    fn params(text: &str) -> Params {
        let mut p = Mines::default_params();
        Mines::decode_params(&mut p, text.as_bytes());
        p
    }

    /// A description made away from the screen, with the first square
    /// already chosen, by the C.
    fn c_desc(params: &str, seed: &str) -> String {
        unsafe {
            let g = &c().0;
            let p = g.default_params.unwrap()();
            let text = alloc::ffi::CString::new(params).unwrap();
            g.decode_params.unwrap()(p, text.as_ptr());
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let mut aux: *mut c_char = core::ptr::null_mut();
            let desc = g.new_desc.unwrap()(p, rs as *mut _, &mut aux, false);
            let out = CStr::from_ptr(desc).to_str().unwrap().into();
            free(desc as *mut c_void);
            cref_random_free(rs);
            g.free_params.unwrap()(p);
            out
        }
    }

    /// The same from the Rust.
    fn rust_desc(text: &str, seed: &str) -> String {
        let p = params(text);
        let mut rs = RandomState::new(seed.as_bytes());
        let desc = Mines::new_desc(&p, &mut rs, false).desc;
        assert_eq!(Mines::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        desc
    }

    fn game(text: &str, desc: &str) -> State {
        let p = params(text);
        assert_eq!(Mines::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Mines::new_game(&p, desc.as_bytes())
    }

    /// A game from a picture of where the mines (`*`) are, not started.
    fn layout(rows: &[&str]) -> State {
        let (w, h) = (rows[0].len(), rows.len());
        let mined: Vec<bool> = rows.iter().flat_map(|row| row.bytes()).map(|ch| ch == b'*').collect();
        let desc = describe_layout(&mined, 0, 0, false);
        let desc = desc.strip_prefix("0,0,").unwrap();
        game(&format!("{w}x{h}"), desc)
    }

    fn mined(state: &State) -> Vec<bool> {
        state.layout.borrow().mines.clone().expect("a started game")
    }

    fn play(state: &State, mv: &str) -> State {
        Mines::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            _ => panic!("expected a move"),
        }
    }

    fn text(state: &State) -> Vec<String> {
        Mines::text_format(state).lines().map(String::from).collect()
    }

    fn drawstate(state: &State) -> DrawState {
        DrawState {
            w: state.w,
            h: state.h,
            tilesize: 20,
            bg: -1,
            started: false,
            grid: vec![-99; state.grid.len()],
            cur_x: -1,
            cur_y: -1,
        }
    }

    /// The middle of a square in the 20 pixel layout.
    fn px(square: i32) -> i32 {
        BORDER + 20 * square + 10
    }

    /// A deterministic stream of small numbers.
    fn stream(seed: u64) -> impl FnMut(u64) -> u64 {
        let mut rng = seed.wrapping_mul(0x9e3779b97f4a7c15) | 1;
        move |limit| {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng >> 11) % limit
        }
    }

    fn click(s: &mut Session, x: i32, y: i32) {
        s.key(px(x), px(y), ffi::LEFT_BUTTON);
        s.key(px(x), px(y), ffi::LEFT_RELEASE);
    }

    /// The description of the game a session is showing, from its save
    /// file: once a square has been opened, this holds the layout.
    fn session_desc(s: &Session) -> String {
        let save = String::from_utf8(s.save()).unwrap();
        let line = save.lines().find(|line| line.starts_with("DESC ")).expect("a description");
        line.splitn(3, ':').nth(2).unwrap().into()
    }

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [None, Some("9x9n35"), Some("16x16n40"), Some("16x16n99")] {
            for seed in 0..6 {
                compare(c(), &mines, p, &format!("seed{seed}"), seed, 300, "");
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes() {
        for p in [
            "3x4n3", "4x3n1", "4x4n7", "5x3n6", "3x12n10", "12x3n20", "1x20n5a", "20x1n8a", "2x9n6a",
            "5x5n16a", "7x7n40",
        ] {
            for seed in 0..5 {
                compare(c(), &mines, Some(p), &format!("odd{seed}"), seed, 200, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (p, steps) in
            [("30x16n99", 150), ("30x16n170", 150), ("40x40n400", 80), ("70x50n900", 40), ("25x60n500", 40)]
        {
            compare(c(), &mines, Some(p), "big", 1, steps, "");
        }
    }

    /// Plays a whole game in both implementations by someone who knows
    /// where the mines are but is not always careful.
    fn knowing_play(p: &str, seed: u64, careless: bool) -> i32 {
        let name = format!("known{seed}");
        let run = |game: &'static GameTable| {
            let pr = params(p);
            let mut s = Session::new(game, Some(p), &name);
            let mut next = stream(seed + 5);
            let (fx, fy) = (next(pr.w as u64) as i32, next(pr.h as u64) as i32);
            // Nothing to solve before the first square is opened.
            s.solve();
            click(&mut s, fx, fy);
            let desc = session_desc(&s);
            assert!(desc.starts_with(&format!("{fx},{fy},m")), "{desc}");
            let known = mined(&Mines::new_game(&pr, desc.as_bytes()));
            assert_eq!(known.iter().filter(|&&m| m).count() as i32, pr.n);

            let mut squares: Vec<i32> = (0..pr.w * pr.h).collect();
            for i in (1..squares.len()).rev() {
                squares.swap(i, next(i as u64 + 1) as usize);
            }
            for (step, &sq) in squares.iter().enumerate() {
                let (x, y) = (sq % pr.w, sq / pr.w);
                if known[sq as usize] {
                    match next(if careless { 12 } else { 3 }) {
                        // Flag it, and perhaps think better of it.
                        0 | 1 => {
                            s.key(px(x), px(y), ffi::RIGHT_BUTTON);
                            if next(5) == 0 {
                                s.key(px(x), px(y), ffi::RIGHT_BUTTON);
                            }
                        }
                        // Tread on it, look at the damage, and undo.
                        11 => {
                            click(&mut s, x, y);
                            if next(2) == 0 {
                                s.solve();
                                s.key(0, 0, b'u' as i32);
                            }
                            s.key(0, 0, b'u' as i32);
                        }
                        _ => {}
                    }
                } else {
                    match next(8) {
                        // Press, wander off and come back.
                        0 => {
                            s.key(px(x), px(y), ffi::LEFT_BUTTON);
                            s.key(px(x) + 25, px(y) + 3, ffi::LEFT_DRAG);
                            s.key(px(x), px(y), ffi::LEFT_DRAG);
                            s.key(px(x), px(y), ffi::LEFT_RELEASE);
                        }
                        // Clear round it with the middle button or a
                        // second click, whether or not that is wise.
                        1 => {
                            click(&mut s, x, y);
                            s.key(px(x), px(y), ffi::MIDDLE_BUTTON);
                            s.key(px(x), px(y), ffi::MIDDLE_RELEASE);
                            if !careless && s.status() == 0 {
                                // A wrong flag may have cost a life.
                                click(&mut s, x, y);
                            }
                        }
                        2 => {
                            click(&mut s, x, y);
                            s.key(px(x), px(y), ffi::RIGHT_BUTTON);
                        }
                        _ => click(&mut s, x, y),
                    }
                }
                if step == squares.len() / 2 {
                    // Half way: save, wander, and come back.
                    let save = s.save();
                    s.key(0, 0, b'u' as i32);
                    s.key(0, 0, b'u' as i32);
                    s.load(&save).unwrap();
                }
            }
            (s.status(), s.transcript())
        };
        let (c_run, r_run) = (run(c()), run(&mines));
        assert_same(&format!("{p} {name}"), &c_run.1, &r_run.1);
        assert_eq!(c_run.0, r_run.0);
        r_run.0
    }

    #[test]
    fn matches_c_through_whole_games() {
        for (p, seeds) in
            [("9x9n10", 6), ("9x9n35", 4), ("16x16n40", 3), ("16x16n99", 2), ("30x16n99", 1), ("6x5n9a", 4)]
        {
            for seed in 0..seeds {
                knowing_play(p, seed, true);
            }
        }
    }

    #[test]
    fn matches_c_through_keyboard_play() {
        for (p, seed) in [("9x9n10", 0u64), ("9x9n10", 1), ("9x9n35", 2), ("16x16n40", 3), ("5x4n3", 4)] {
            let name = format!("keys{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), &name);
                let mut next = stream(seed + 23);
                const ARROWS: [i32; 4] =
                    [ffi::CURSOR_UP, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_RIGHT];
                for _ in 0..400 {
                    match next(20) {
                        0..=11 => s.key(0, 0, ARROWS[next(4) as usize]),
                        12..=14 => s.key(0, 0, ffi::CURSOR_SELECT),
                        15..=17 => s.key(0, 0, ffi::CURSOR_SELECT2),
                        _ => s.key(0, 0, b'u' as i32),
                    }
                }
                s.transcript()
            };
            assert_same(&format!("{p} {name}"), &run(c()), &run(&mines));
        }
    }

    #[test]
    fn careful_play_wins() {
        // Without the careless branches every safe square is opened and
        // no mine is: the game must end won in both.
        for seed in 0..4 {
            assert_eq!(knowing_play("9x9n10", 100 + seed, false), 1);
        }
        assert_eq!(knowing_play("16x16n60", 200, false), 1);
    }

    #[test]
    fn generates_the_same_layouts_as_c() {
        for p in [
            "9x9n10",
            "9x9n35",
            "16x16n40",
            "16x16n99",
            "30x16n99",
            "30x16n170",
            "9x9n10X0Y0",
            "9x9n30X8Y4",
            "12x7n20X3",
            "12x7n20Y6",
            "9x9n10a",
            "9x9n60a",
            "4x4n7",
            "4x3n3",
            "3x4n2",
            "5x5n16",
            "8x8n50",
            "10x10n80",
            "1x30n10a",
            "2x12n9a",
            "40x25n300",
        ] {
            for seed in 0..6 {
                let seed = format!("gen{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn generates_the_same_large_layouts_as_c() {
        for p in ["60x60n700", "80x50n1000", "50x50n900"] {
            assert_eq!(rust_desc(p, "large"), c_desc(p, "large"), "{p}");
        }
    }

    // ---- Parameters and descriptions ----

    #[test]
    fn presets_and_defaults() {
        let d = Mines::default_params();
        assert_eq!((d.w, d.h, d.n, d.unique, d.first_click_x, d.first_click_y), (9, 9, 10, true, -1, -1));
        let names: Vec<String> = (0..4).map(|i| Mines::fetch_preset(i).unwrap().0).collect();
        assert_eq!(names, ["9x9, 10 mines", "9x9, 35 mines", "16x16, 40 mines", "16x16, 99 mines"]);
        assert!(Mines::fetch_preset(4).is_none());
        assert!(Mines::fetch_preset(-1).is_none());
        for i in 0..4 {
            assert_eq!(Mines::validate_params(&Mines::fetch_preset(i).unwrap().1, true), None);
        }
    }

    #[test]
    fn params_encoding() {
        let p = params("12x8n20");
        assert_eq!((p.w, p.h, p.n, p.unique), (12, 8, 20, true));
        // Without a count, a tenth of the squares are mines.
        let p = params("12x8");
        assert_eq!((p.w, p.h, p.n), (12, 8, 9));
        let p = params("7");
        assert_eq!((p.w, p.h, p.n), (7, 7, 4));
        let p = params("9x9n10a");
        assert!(!p.unique);
        let p = params("9x9n10X3Y5");
        assert_eq!((p.first_click_x, p.first_click_y, p.unique), (3, 5, true));
        let p = params("9x9n10aY2qqX7");
        assert_eq!((p.first_click_x, p.first_click_y, p.unique), (7, 2, false));
        // A count with a decimal point in it (from an old way of
        // writing densities) is read as far as the point.
        let p = params("9x9n10.5a");
        assert_eq!((p.n, p.unique), (10, false));

        assert_eq!(Mines::encode_params(&params("12x8n20"), true), "12x8n20");
        assert_eq!(Mines::encode_params(&params("12x8n20"), false), "12x8");
        assert_eq!(Mines::encode_params(&params("12x8n20a"), true), "12x8n20a");
        assert_eq!(Mines::encode_params(&params("12x8n20aX0Y7"), true), "12x8n20aX0Y7");
        assert_eq!(Mines::encode_params(&params("12x8n20Y7"), true), "12x8n20Y7");
        assert_eq!(Mines::encode_params(&params("12x8n20aX0Y7"), false), "12x8");
    }

    #[test]
    fn params_validation() {
        let msg =
            |text: &str, full: bool| Mines::validate_params(&params(text), full).map(|m| m.to_str().unwrap());
        assert_eq!(msg("9x9n10", true), None);
        assert_eq!(msg("3x3n0", true), Some("Number of mines must be greater than zero"));
        assert_eq!(msg("2x9n3", true), Some("Width and height must both be greater than two"));
        assert_eq!(msg("9x2n3", true), Some("Width and height must both be greater than two"));
        assert_eq!(msg("2x9n3", false), None, "only checked when a game is to be made");
        assert_eq!(msg("2x9n3a", true), None);
        assert_eq!(msg("0x9n3a", true), Some("Width and height must both be at least one"));
        assert_eq!(msg("40000x3n5", true), Some("Neither width nor height may be unreasonably large"));
        assert_eq!(msg("30000x30000n5", true), Some("Width times height must not be unreasonably large"));
        assert_eq!(msg("9x9n73", true), Some("Too many mines for grid size"));
        assert_eq!(msg("9x9n72", true), None);
        assert_eq!(msg("9x9n10X9", true), Some("First-click x coordinate must be inside the grid"));
        assert_eq!(msg("9x9n10Y9", true), Some("First-click y coordinate must be inside the grid"));
        assert_eq!(msg("9x9n10X8Y8", true), None);
        let mut p = params("9x9n10");
        p.n = -1;
        assert_eq!(Mines::validate_params(&p, true).unwrap().to_bytes(), b"Mine count may not be negative");
    }

    #[test]
    fn description_validation() {
        let msg = |text: &str, desc: &str| {
            Mines::validate_desc(&params(text), desc.as_bytes()).map(|m| m.to_str().unwrap())
        };
        // 4x4 has sixteen squares: four hex digits.
        assert_eq!(msg("4x4", "0,0,m0000"), None);
        assert_eq!(msg("4x4", "0,0,u0000"), None);
        assert_eq!(msg("4x4", "3,3,0000"), None);
        assert_eq!(msg("4x4", "0000"), Some("No ',' after initial x-coordinate in game description"));
        assert_eq!(msg("4x4", "m0000"), None);
        assert_eq!(msg("4x4", "ufff0"), None);
        assert_eq!(msg("4x4", "ufff"), Some("Game description is wrong length"));
        assert_eq!(msg("4x4", "ufff00"), Some("Game description is wrong length"));
        assert_eq!(msg("4x4", "4,0,m0000"), Some("Initial x-coordinate was out of range"));
        assert_eq!(msg("4x4", "0,4,m0000"), Some("Initial y-coordinate was out of range"));
        assert_eq!(msg("4x4", "0;0,m0000"), Some("No ',' after initial x-coordinate in game description"));
        assert_eq!(msg("4x4", "0,m0000"), Some("No initial y-coordinate in game description"));
        assert_eq!(msg("4x4", "0,0m0000"), Some("No ',' after initial y-coordinate in game description"));
        // 5x3: fifteen squares still take four digits.
        assert_eq!(msg("5x3", "1,1,m0000"), None);
        assert_eq!(msg("5x3", "1,1,m000"), Some("Game description is wrong length"));

        // The description of a game not yet started.
        assert_eq!(msg("9x9", "r10,u,0123abcd"), None);
        assert_eq!(msg("9x9", "r10,a,"), None);
        assert_eq!(msg("9x9", "r72,u,00"), None);
        assert_eq!(msg("9x9", "r73,u,00"), Some("Too many mines for grid size"));
        assert_eq!(msg("9x9", "r,u,00"), Some("No initial mine count in game description"));
        assert_eq!(msg("9x9", "r"), Some("No initial mine count in game description"));
        assert_eq!(msg("9x9", "r10u,00"), Some("No ',' after initial x-coordinate in game description"));
        assert_eq!(msg("9x9", "r10,x,00"), Some("No uniqueness specifier in game description"));
        assert_eq!(msg("9x9", "r10,u00"), Some("No ',' after uniqueness specifier in game description"));
    }

    #[test]
    fn descriptions_read_back_as_written() {
        let rows = ["*....", "..*..", ".....", "...**"];
        let state = layout(&rows);
        let want: Vec<bool> = rows.iter().flat_map(|r| r.bytes()).map(|ch| ch == b'*').collect();
        assert_eq!(mined(&state), want);
        // In the clear the bitmap can be read off: 10000 00100 00000
        // 00011, padded to a whole hex digit.
        assert_eq!(describe_layout(&want, 2, 2, false), "2,2,u81003");
        // Disguised, it is the same length and reads back the same.
        let masked = describe_layout(&want, 2, 2, true);
        assert!(masked.starts_with("2,2,m") && masked.len() == "2,2,u81003".len());
        assert_ne!(&masked[5..], "81003");
        assert_eq!(mined(&game("5x4", &masked)), want);
        // Capitals are accepted, and anything else counts as zero.
        assert_eq!(mined(&game("4x2", "uA5")), [true, false, true, false, false, true, false, true]);
        assert_eq!(mined(&game("4x2", "uzF")), [false, false, false, false, true, true, true, true]);
    }

    #[test]
    fn a_description_with_a_start_opens_it() {
        let rows = ["....*", ".....", ".....", "*...."];
        let want: Vec<bool> = rows.iter().flat_map(|r| r.bytes()).map(|ch| ch == b'*').collect();
        let state = game("5x4", &describe_layout(&want, 0, 0, true));
        // Which here leaves only the mines, so the game is won at once.
        assert_eq!(text(&state), ["---1*", "---11", "11---", "*1---"]);
        assert!(state.won && !state.dead);
        // Without one, everything is covered.
        let state = game("5x4", "u08008");
        assert_eq!(text(&state), ["?????"; 4]);
        // The start is remembered only when given to a restored game.
        assert_eq!((state.layout.borrow().startx, state.layout.borrow().starty), (-1, -1));
        let mut state = state;
        Mines::set_public_desc(&mut state, b"3,2,m0000");
        assert_eq!((state.layout.borrow().startx, state.layout.borrow().starty), (3, 2));
        Mines::set_public_desc(&mut state, b"7,2,m0000");
        Mines::set_public_desc(&mut state, b"m0000");
        Mines::set_public_desc(&mut state, b"r10,u,00");
        assert_eq!(
            (state.layout.borrow().startx, state.layout.borrow().starty),
            (3, 2),
            "nonsense is ignored"
        );
    }

    // ---- The solver's sets ----

    #[test]
    fn set_arithmetic() {
        assert_eq!(bitcount16(0), 0);
        assert_eq!(bitcount16(511), 9);
        assert_eq!(bitcount16(0b1_0100_0001), 3);
        // The same place: intersection and difference are plain.
        assert_eq!(setmunge(4, 4, 0b111, 4, 4, 0b011, false), 0b011);
        assert_eq!(setmunge(4, 4, 0b111, 4, 4, 0b011, true), 0b100);
        // One column to the right: its left column is our middle one.
        assert_eq!(setmunge(4, 4, 0b111_111_111, 5, 4, 0b001_001_001, false), 0b010_010_010);
        assert_eq!(setmunge(4, 4, 0b111_111_111, 3, 4, 0b010_010_010, false), 0b001_001_001);
        assert_eq!(setmunge(4, 4, 0b111_111_111, 4, 5, 0b000_000_111, false), 0b000_111_000);
        assert_eq!(setmunge(4, 4, 0b111_111_111, 4, 3, 0b000_111_000, false), 0b000_000_111);
        // Two away in both directions only the corner can meet.
        assert_eq!(setmunge(4, 4, 511, 6, 6, 511, false), 0b100_000_000);
        assert_eq!(setmunge(4, 4, 511, 2, 2, 511, false), 0b000_000_001);
        assert_eq!(setmunge(4, 4, 511, 6, 6, 511, true), 0b011_111_111);
        // Three away: nothing in common, so the difference is everything.
        assert_eq!(setmunge(4, 4, 0b101, 7, 4, 511, false), 0);
        assert_eq!(setmunge(4, 4, 0b101, 7, 4, 511, true), 0b101);
        assert_eq!(setmunge(4, 4, 0b101, 4, 1, 511, true), 0b101);
    }

    #[test]
    fn set_store_keeps_order_and_a_queue() {
        let mut ss = SetStore::new(12, 12);
        // Sets are moved to their true corner as they go in.
        ss.add(3, 3, 0b110_110_000, 2);
        assert_eq!(ss.count(), 1);
        let s = ss.get(ss.index(0));
        assert_eq!((s.x, s.y, s.mask, s.mines), (4, 4, 0b011_011, 2));
        // The same set again, described from another corner, is not new.
        ss.add(4, 4, 0b011_011, 3);
        assert_eq!(ss.count(), 1);
        assert_eq!(ss.get(ss.index(0)).mines, 2);

        ss.add(1, 1, 0b1, 1);
        ss.add(9, 2, 0b11, 1);
        ss.add(4, 4, 0b1, 0);
        // Order is by row, then column, then mask.
        let order: Vec<(i32, i32, i32)> =
            (0..4).map(|i| ss.get(ss.index(i))).map(|s| (s.x, s.y, s.mask)).collect();
        assert_eq!(order, [(1, 1, 1), (9, 2, 3), (4, 4, 1), (4, 4, 27)]);

        // The queue gives them back in the order they went in.
        let first = ss.todo().unwrap();
        assert_eq!(ss.get(first).mask, 27);
        assert!(!ss.get(first).todo);
        // One taken out of the middle of the queue is skipped.
        let middle = ss.find(9, 2, 3).unwrap();
        assert_eq!(ss.find(9, 2, 1), None);
        ss.remove(middle);
        assert_eq!(ss.count(), 3);
        let second = ss.todo().unwrap();
        assert_eq!((ss.get(second).x, ss.get(second).mask), (1, 1));
        // Putting one back at the end; doing so twice changes nothing.
        ss.add_todo(first);
        ss.add_todo(first);
        let third = ss.todo().unwrap();
        assert_eq!((ss.get(third).x, ss.get(third).mask), (4, 1));
        assert_eq!(ss.todo(), Some(first));
        assert_eq!(ss.todo(), None);
        // A freed place in the table is used again.
        ss.add(0, 0, 0b1, 1);
        assert_eq!(ss.table.len(), 4);
        assert_eq!(ss.todo().map(|id| ss.get(id).x), Some(0));
    }

    #[test]
    fn set_store_finds_overlaps_in_c_order() {
        let mut ss = SetStore::new(12, 12);
        ss.add(5, 5, 0b111, 1); // squares (5..8, 5)
        ss.add(7, 4, 0b001_001, 1); // (7, 4) and (7, 5)
        ss.add(7, 5, 0b1, 1); // (7, 5)
        ss.add(6, 3, 0b11, 1); // (6..8, 3): elsewhere
        ss.add(4, 5, 0b1, 0); // (4, 5): beside, not touching
        let mut list = Vec::new();
        ss.overlap(7, 5, 1, &mut list);
        let found: Vec<(i32, i32, i32)> =
            list.iter().map(|&id| ss.get(id)).map(|s| (s.x, s.y, s.mask)).collect();
        // By column of the corner first, then row, then mask.
        assert_eq!(found, [(5, 5, 7), (7, 4, 9), (7, 5, 1)]);
        ss.overlap(4, 4, 0b011_011, &mut list);
        let found: Vec<(i32, i32, i32)> =
            list.iter().map(|&id| ss.get(id)).map(|s| (s.x, s.y, s.mask)).collect();
        assert_eq!(found, [(4, 5, 1), (5, 5, 7)]);
        ss.overlap(0, 0, 511, &mut list);
        assert!(list.is_empty());
    }

    // ---- The generator ----

    /// Runs the solver on a finished layout, from its first square.
    fn solve_layout(w: i32, h: i32, mined: &[bool], x: i32, y: i32) -> (i32, Vec<i8>, Vec<bool>) {
        let mut layout = mined.to_vec();
        let n = layout.iter().filter(|&&m| m).count() as i32;
        let mut rs = RandomState::new(b"solver");
        let mut grid = vec![COVERED; layout.len()];
        let mut ctx = MineCtx::new(&mut layout, w, h, x, y, false, &mut rs);
        grid[(y * w + x) as usize] = ctx.open(x, y) as i8;
        let ret = minesolve(w, h, n, &mut grid, &mut ctx);
        (ret, grid, layout)
    }

    #[test]
    fn generated_layouts_need_no_guessing() {
        for (p, seeds) in
            [("9x9n10", 8), ("9x9n35", 6), ("16x16n99", 4), ("30x16n170", 2), ("5x5n16", 6), ("4x4n7", 6)]
        {
            for seed in 0..seeds {
                let pr = params(p);
                let desc = rust_desc(p, &format!("noguess{seed}"));
                let mut parts = desc.split(',');
                let x: i32 = parts.next().unwrap().parse().unwrap();
                let y: i32 = parts.next().unwrap().parse().unwrap();
                let state = game(p, &desc);
                let known = mined(&state);
                assert_eq!(known.iter().filter(|&&m| m).count() as i32, pr.n);
                // No mine on or beside the first square.
                for (i, &m) in known.iter().enumerate() {
                    let (sx, sy) = (i as i32 % pr.w, i as i32 / pr.w);
                    assert!(!(m && (sx - x).abs() <= 1 && (sy - y).abs() <= 1));
                }
                assert_eq!(state.at(x, y), 0);
                // The solver gets to the end without asking for the
                // layout to be changed, and finds exactly the mines.
                let (ret, grid, after) = solve_layout(pr.w, pr.h, &known, x, y);
                assert_eq!(ret, 0, "{p} {desc}");
                assert_eq!(after, known);
                for (i, &m) in known.iter().enumerate() {
                    assert_eq!(grid[i] == FLAGGED, m);
                }
            }
        }
    }

    #[test]
    fn layouts_not_checked_are_simply_random() {
        let pr = params("9x9n60a");
        let desc = rust_desc("9x9n60aX4Y4", "random");
        let known = mined(&game("9x9", &desc));
        assert_eq!(known.iter().filter(|&&m| m).count(), 60);
        // Sixty mines in the seventy-two squares away from the start.
        for y in 3..=5 {
            for x in 3..=5 {
                assert!(!known[(y * pr.w + x) as usize]);
            }
        }
    }

    #[test]
    fn solver_changes_a_layout_it_cannot_solve() {
        // Layouts made without the check, given to the solver: where it
        // has to ask for changes, mines are moved, never added or lost,
        // and never to beside the start; and if it then gets to the
        // end, what it believes is what the layout has become.
        let (w, h, n) = (9, 9, 20);
        let (mut untouched, mut changed, mut stuck) = (0, 0, 0);
        for seed in 0..60 {
            let mut rs = RandomState::new(format!("change{seed}").as_bytes());
            let before = minegen(w, h, n, 4, 4, false, &mut rs);
            let (ret, grid, after) = solve_layout(w, h, &before, 4, 4);
            assert_eq!(after.iter().filter(|&&m| m).count() as i32, n);
            for y in 3..=5 {
                for x in 3..=5 {
                    assert!(!after[(y * w + x) as usize]);
                }
            }
            match ret {
                0 => {
                    untouched += 1;
                    assert_eq!(after, before);
                }
                -1 => {
                    stuck += 1;
                    assert!(grid.contains(&COVERED));
                }
                _ => {
                    changed += 1;
                    assert_ne!(after, before);
                }
            }
            if ret >= 0 {
                for (i, &m) in after.iter().enumerate() {
                    assert_eq!(grid[i] == FLAGGED, m);
                }
            }
        }
        assert!(untouched > 0 && changed > 5 && stuck > 0, "{untouched} {changed} {stuck}");
    }

    #[test]
    fn a_game_made_at_the_first_click_matches_one_made_beforehand() {
        // The same random seed and the same first square give the same
        // layout either way.
        for (p, seed) in [("9x9n10", "one"), ("16x16n99", "two"), ("9x9n35", "three"), ("9x9n20a", "four")] {
            let pr = params(p);
            let beforehand = rust_desc(p, seed);
            let mut parts = beforehand.split(',');
            let x: i32 = parts.next().unwrap().parse().unwrap();
            let y: i32 = parts.next().unwrap().parse().unwrap();

            let mut rs = RandomState::new(seed.as_bytes());
            let waiting = Mines::new_desc(&pr, &mut rs, true).desc;
            assert!(waiting.starts_with(&format!("r{},{},", pr.n, if pr.unique { 'u' } else { 'a' })));
            assert_eq!(Mines::validate_desc(&pr, waiting.as_bytes()), None);
            let state = Mines::new_game(&pr, waiting.as_bytes());
            assert!(state.layout.borrow().mines.is_none());
            assert_eq!(
                Mines::solve(&state, &state, None).unwrap_err().to_bytes(),
                b"Game has not been started yet"
            );
            assert!(Mines::execute_move(&state, b"S").is_none());
            let mut ui = Mines::new_ui(Some(&state));
            assert!(!Mines::timing_state(&state, &mut ui), "the clock waits for the first square");

            let started = play(&state, &format!("O{x},{y}"));
            assert_eq!(mined(&started), mined(&game(p, &beforehand)));
            assert_eq!(started.grid, game(p, &beforehand).grid);
            // The layout belongs to every state of the game, including
            // the one from before the click, which is still covered.
            assert!(state.layout.borrow().mines.is_some());
            assert!(state.layout.borrow().rs.is_none());
            assert_eq!((state.layout.borrow().startx, state.layout.borrow().starty), (x, y));
            assert!(state.grid.iter().all(|&v| v == COVERED));
            assert_eq!(Mines::solve(&state, &state, None).unwrap(), "S");
            assert!(Mines::timing_state(&started, &mut ui));
        }
    }

    // ---- Opening squares ----

    /// The C's way of spreading an opening: sweep the whole grid until
    /// nothing changes.
    fn plain_open(w: i32, h: i32, mined: &[bool], grid: &mut [i8], x: i32, y: i32) {
        let at = |x: i32, y: i32| (y * w + x) as usize;
        grid[at(x, y)] = -10;
        loop {
            let mut done_something = false;
            for yy in 0..h {
                for xx in 0..w {
                    if grid[at(xx, yy)] == -10 {
                        let mut v = 0;
                        for dx in -1..=1 {
                            for dy in -1..=1 {
                                if xx + dx >= 0
                                    && xx + dx < w
                                    && yy + dy >= 0
                                    && yy + dy < h
                                    && mined[at(xx + dx, yy + dy)]
                                {
                                    v += 1;
                                }
                            }
                        }
                        grid[at(xx, yy)] = v;
                        if v == 0 {
                            for dx in -1..=1 {
                                for dy in -1..=1 {
                                    if xx + dx >= 0
                                        && xx + dx < w
                                        && yy + dy >= 0
                                        && yy + dy < h
                                        && grid[at(xx + dx, yy + dy)] == -2
                                    {
                                        grid[at(xx + dx, yy + dy)] = -10;
                                    }
                                }
                            }
                        }
                        done_something = true;
                    }
                }
            }
            if !done_something {
                break;
            }
        }
    }

    #[test]
    fn openings_spread_as_in_the_c_method() {
        let mut next = stream(77);
        for round in 0..300 {
            let (w, h) = (2 + next(14) as i32, 2 + next(14) as i32);
            let density = 1 + next(6);
            let known: Vec<bool> = (0..w * h).map(|_| next(20) < density).collect();
            let desc = describe_layout(&known, 0, 0, false);
            let mut state = game(&format!("{w}x{h}"), desc.strip_prefix("0,0,").unwrap());
            let mut plain = state.grid.clone();
            // Flags and question marks stand in the way of an opening.
            for _ in 0..next(6) {
                let i = next((w * h) as u64) as usize;
                let mark = if next(3) == 0 { QUERIED } else { FLAGGED };
                state.grid[i] = mark;
                plain[i] = mark;
            }
            for _ in 0..6 {
                let (x, y) = (next(w as u64) as i32, next(h as u64) as i32);
                if known[(y * w + x) as usize] || state.dead || state.won {
                    continue;
                }
                plain_open(w, h, &known, &mut plain, x, y);
                assert_eq!(open_square(&mut state, x, y), 0);
                if state.won {
                    // Every square left is a mine, and is flagged.
                    for v in plain.iter_mut().filter(|v| **v < 0) {
                        *v = FLAGGED;
                    }
                }
                assert_eq!(state.grid, plain, "round {round}");
            }
        }
    }

    #[test]
    fn opening_a_blank_square_spreads_to_the_numbers() {
        let state = layout(&["......", "......", "..*...", "......", "*....."]);
        let s = play(&state, "O5,0");
        assert_eq!(text(&s), ["------", "-111--", "-1*1--", "1211--", "*1----"]);
        assert!(s.won, "nothing but mines is left, and they are flagged");
        // A numbered square opens alone.
        let s = play(&state, "O1,1");
        assert_eq!(text(&s), ["??????", "?1????", "??????", "??????", "??????"]);
        // A flag is not opened by the spread, and stops it.
        let s = play(&state, "F1,0;F1,1;O0,0");
        assert_eq!(text(&s), ["-*????", "-*????", "-1????", "12????", "??????"]);
    }

    #[test]
    fn opening_the_last_safe_square_wins_and_flags_the_rest() {
        let state = layout(&["*..", "...", "..*"]);
        let s = play(&state, "O2,0;O0,1");
        assert_eq!(text(&s), ["?1-", "121", "???"]);
        assert!(!s.won);
        assert_eq!(Mines::status(&s), 0);
        let s = play(&s, "O0,2");
        assert!(s.won && !s.dead && !s.used_solve);
        assert_eq!(text(&s), ["*1-", "121", "-1*"]);
        assert_eq!(Mines::status(&s), 1);
        // Solve afterwards changes the verdict but not the picture.
        let solved = play(&s, "S");
        assert_eq!(text(&solved), text(&s));
        assert_eq!(Mines::status(&solved), -1);
    }

    #[test]
    fn treading_on_a_mine_shows_only_that_mine() {
        let state = layout(&["*..", "...", "..*"]);
        let s = play(&state, "F2,2;F1,2;O1,1;O0,0");
        assert!(s.dead && !s.won);
        assert_eq!(text(&s), ["!??", "?2?", "?**"]);
        assert_eq!(s.at(0, 0), MINE_HIT);
        assert_eq!(Mines::status(&s), 0, "an undo away from carrying on");
        // The dead make no more moves, but may ask to see the damage:
        // the mine not found, and the flag that was wrong.
        assert!(Mines::execute_move(&s, b"O1,0").is_none());
        assert!(Mines::execute_move(&s, b"F1,0").is_none());
        let shown = play(&s, "S");
        assert!(shown.used_solve && shown.dead && !shown.won);
        assert_eq!(shown.at(0, 0), MINE_HIT);
        assert_eq!(shown.at(1, 2), MINE_WRONG);
        assert_eq!(shown.at(2, 2), FLAGGED);
        assert_eq!(shown.at(1, 1), 2);
        assert_eq!(shown.at(2, 0), COVERED);
        assert_eq!(Mines::status(&shown), 0);
        // An unflagged mine elsewhere is uncovered by it.
        let s = play(&state, "O0,0");
        assert_eq!(play(&s, "S").at(2, 2), MINE_SHOWN);
    }

    #[test]
    fn several_mines_opened_at_once_cannot_also_win() {
        // Opening the last safe square after a mine in the same move
        // leaves the player dead, not victorious.
        let state = layout(&["*.", ".."]);
        let s = play(&state, "O1,0;O0,1;O0,0;O1,1");
        assert!(s.dead && !s.won);
        assert_eq!(text(&s), ["!1", "11"]);
    }

    #[test]
    fn solve_reveals_everything_to_the_living() {
        let state = layout(&["*..", "...", "..*"]);
        let s = play(&play(&state, "O1,1;F0,1"), "S");
        assert_eq!(text(&s), ["*1-", "121", "-1*"]);
        assert!(s.used_solve && !s.won && !s.dead);
        assert_eq!(Mines::status(&s), 0);
    }

    #[test]
    fn flags_toggle_on_covered_squares_only() {
        let state = layout(&["*..", "...", "..*"]);
        let s = play(&state, "F0,0;F1,0");
        assert_eq!(text(&s), ["**?", "???", "???"]);
        let s = play(&s, "F1,0");
        assert_eq!(text(&s), ["*??", "???", "???"]);
        let s = play(&s, "O1,1");
        assert!(Mines::execute_move(&s, b"F1,1").is_none(), "not on an open square");
    }

    #[test]
    fn clearing_round_a_number_opens_what_is_not_flagged() {
        let state = layout(&["*...", "....", "....", "...*"]);
        let s = play(&state, "O1,1;F0,0");
        let cleared = play(&s, "C1,1");
        assert_eq!(text(&cleared), ["*1--", "11--", "--11", "--1*"]);
        assert!(cleared.won, "which here finishes the game");
        // With the flag in the wrong place the mine goes off, and the
        // squares after it are still opened.
        let s = play(&state, "O1,1;F1,0");
        let cleared = play(&s, "C1,1");
        assert!(cleared.dead);
        assert_eq!(cleared.at(0, 0), MINE_HIT);
        assert_eq!(cleared.at(2, 2), 1);
    }

    #[test]
    fn malformed_moves_are_refused() {
        let state = layout(&["*..", "...", "..*"]);
        for mv in
            ["X1,1", "O3,0", "O0,3", "O-1,0", "O1", "O", "F1;1", "C9,9", "O1,1;Q", "SS", "S;O1,1", "o1,1"]
        {
            assert!(Mines::execute_move(&state, mv.as_bytes()).is_none(), "{mv}");
        }
        for mv in ["", "O1,1", "O1,1;", "F0,0;O1,1;C1,1", "O1,1junk;F0,0", "S"] {
            assert!(Mines::execute_move(&state, mv.as_bytes()).is_some(), "{mv}");
        }
    }

    // ---- The mouse and the keyboard ----

    #[test]
    fn a_square_opens_when_the_button_is_let_go() {
        let state = layout(&["*..", "...", "..*"]);
        let ds = drawstate(&state);
        let mut ui = Mines::new_ui(Some(&state));
        ui.cur_visible = true;
        let mouse = |ui: &mut Ui, x: i32, y: i32, button: i32| {
            Mines::interpret_move(&state, ui, Some(&ds), x, y, button)
        };
        assert!(matches!(mouse(&mut ui, px(1), px(1), ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hradius, ui.validradius), (1, 1, 0, 0));
        assert!(!ui.cur_visible);
        // Dragging moves the pressed look with it.
        assert!(matches!(mouse(&mut ui, px(2), px(1), ffi::LEFT_DRAG), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy), (2, 1));
        assert_eq!(made(mouse(&mut ui, px(2), px(1), ffi::LEFT_RELEASE)), "O2,1");
        assert_eq!((ui.hx, ui.hy, ui.hradius), (-1, -1, 0));
        assert_eq!(ui.deaths, 0);
        // Letting go outside the grid opens nothing.
        mouse(&mut ui, px(1), px(1), ffi::LEFT_BUTTON);
        assert!(matches!(mouse(&mut ui, 2, px(1), ffi::LEFT_RELEASE), Move::UiUpdate));
        assert!(matches!(mouse(&mut ui, px(3), px(1), ffi::LEFT_RELEASE), Move::UiUpdate));
        // Pressing outside it is nothing to do with the game.
        assert!(matches!(mouse(&mut ui, 2, px(1), ffi::LEFT_BUTTON), Move::Unused));
        assert!(matches!(mouse(&mut ui, px(1), px(3), ffi::RIGHT_BUTTON), Move::Unused));
        assert!(matches!(mouse(&mut ui, px(1), px(1), b'x' as i32), Move::Unused));
        // Letting go on a mine is counted against the player at once.
        mouse(&mut ui, px(0), px(0), ffi::LEFT_BUTTON);
        assert_eq!(made(mouse(&mut ui, px(0), px(0), ffi::LEFT_RELEASE)), "O0,0");
        assert_eq!(ui.deaths, 1);
    }

    #[test]
    fn right_button_flags_and_clears() {
        let state = layout(&["*...", "....", "....", "...*"]);
        let ds = drawstate(&state);
        let mut ui = Mines::new_ui(Some(&state));
        let mouse = |state: &State, ui: &mut Ui, x: i32, y: i32, button: i32| {
            Mines::interpret_move(state, ui, Some(&ds), px(x), px(y), button)
        };
        assert_eq!(made(mouse(&state, &mut ui, 0, 0, ffi::RIGHT_BUTTON)), "F0,0");
        let s = play(&state, "F0,0;O1,1");
        assert_eq!(made(mouse(&s, &mut ui, 0, 0, ffi::RIGHT_BUTTON)), "F0,0");
        // A flagged square is not opened by a click.
        mouse(&s, &mut ui, 0, 0, ffi::LEFT_BUTTON);
        assert!(matches!(mouse(&s, &mut ui, 0, 0, ffi::LEFT_RELEASE), Move::UiUpdate));
        // On a number with its flags in place, either a right click or
        // a left click clears round it.
        assert_eq!(made(mouse(&s, &mut ui, 1, 1, ffi::RIGHT_BUTTON)), "C1,1");
        mouse(&s, &mut ui, 1, 1, ffi::LEFT_BUTTON);
        assert_eq!((ui.hradius, ui.validradius), (1, 1));
        assert_eq!(made(mouse(&s, &mut ui, 1, 1, ffi::LEFT_RELEASE)), "C1,1");
        // So does the middle button.
        mouse(&s, &mut ui, 1, 1, ffi::MIDDLE_BUTTON);
        assert_eq!(made(mouse(&s, &mut ui, 1, 1, ffi::MIDDLE_RELEASE)), "C1,1");
        assert_eq!(ui.deaths, 0);
        // Without the right number of flags nothing happens.
        let bare = play(&state, "O1,1");
        assert!(matches!(mouse(&bare, &mut ui, 1, 1, ffi::RIGHT_BUTTON), Move::UiUpdate));
        // With a flag in the wrong place, only the mine is opened.
        let wrong = play(&state, "O1,1;F2,2");
        assert_eq!(made(mouse(&wrong, &mut ui, 1, 1, ffi::RIGHT_BUTTON)), "O0,0");
        assert_eq!(ui.deaths, 1);
        // The middle button on a covered square does not open it.
        mouse(&state, &mut ui, 2, 2, ffi::MIDDLE_BUTTON);
        assert_eq!(ui.validradius, 1);
        assert!(matches!(mouse(&state, &mut ui, 2, 2, ffi::MIDDLE_RELEASE), Move::UiUpdate));
    }

    #[test]
    fn nothing_moves_once_the_game_is_over() {
        let state = layout(&["*..", "...", "..*"]);
        let ds = drawstate(&state);
        let mut ui = Mines::new_ui(Some(&state));
        let dead = play(&state, "O0,0");
        let won = play(&state, "O2,0;O0,1;O0,2");
        assert!(won.won && dead.dead);
        for over in [&dead, &won] {
            for button in
                [ffi::LEFT_BUTTON, ffi::LEFT_RELEASE, ffi::RIGHT_BUTTON, ffi::CURSOR_SELECT, ffi::CURSOR_DOWN]
            {
                assert!(matches!(
                    Mines::interpret_move(over, &mut ui, Some(&ds), px(1), px(1), button),
                    Move::Unused
                ));
            }
            ui.cur_visible = true;
            assert_eq!(Mines::current_key_label(&ui, over, ffi::CURSOR_SELECT).to_bytes(), b"");
        }
        assert_eq!((ui.cur_x, ui.cur_y), (0, 0));
    }

    #[test]
    fn keyboard_opens_flags_and_clears() {
        let state = layout(&["*...", "....", "....", "...*"]);
        let mut ui = Mines::new_ui(Some(&state));
        ui.cur_visible = false;
        let key =
            |state: &State, ui: &mut Ui, button: i32| Mines::interpret_move(state, ui, None, 0, 0, button);
        // The first press only shows the cursor.
        assert_eq!(Mines::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_bytes(), b"");
        assert!(matches!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert!(ui.cur_visible);
        assert_eq!(Mines::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_bytes(), b"Uncover");
        assert_eq!(Mines::current_key_label(&ui, &state, ffi::CURSOR_SELECT2).to_bytes(), b"Mark");
        assert_eq!(made(key(&state, &mut ui, ffi::CURSOR_SELECT2)), "F0,0");
        let s = play(&state, "F0,0");
        assert_eq!(Mines::current_key_label(&ui, &s, ffi::CURSOR_SELECT2).to_bytes(), b"Unmark");
        assert_eq!(Mines::current_key_label(&ui, &s, ffi::CURSOR_SELECT).to_bytes(), b"");
        // A flagged square has to be unmarked before it can be opened.
        assert!(matches!(key(&s, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));

        assert!(matches!(key(&s, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate));
        assert!(matches!(key(&s, &mut ui, ffi::CURSOR_DOWN), Move::UiUpdate));
        assert_eq!((ui.cur_x, ui.cur_y), (1, 1));
        assert_eq!(made(key(&s, &mut ui, ffi::CURSOR_SELECT)), "O1,1");
        let s = play(&s, "O1,1");
        assert_eq!(Mines::current_key_label(&ui, &s, ffi::CURSOR_SELECT).to_bytes(), b"Clear");
        assert_eq!(Mines::current_key_label(&ui, &s, ffi::CURSOR_SELECT2).to_bytes(), b"");
        assert!(matches!(key(&s, &mut ui, ffi::CURSOR_SELECT2), Move::NoEffect));
        assert_eq!(made(key(&s, &mut ui, ffi::CURSOR_SELECT)), "C1,1");
        // No label, and no move, without the flag.
        let bare = play(&state, "O1,1");
        assert_eq!(Mines::current_key_label(&ui, &bare, ffi::CURSOR_SELECT).to_bytes(), b"");
        assert!(matches!(key(&bare, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        // Opening a mine with the keyboard counts too.
        (ui.cur_x, ui.cur_y) = (3, 3);
        assert_eq!(made(key(&bare, &mut ui, ffi::CURSOR_SELECT)), "O3,3");
        assert_eq!(ui.deaths, 1);
        // The cursor stops at the edges.
        key(&bare, &mut ui, ffi::CURSOR_RIGHT);
        key(&bare, &mut ui, ffi::CURSOR_DOWN);
        assert_eq!((ui.cur_x, ui.cur_y), (3, 3));
        // A blank square has nothing to offer.
        let open = play(&state, "O3,0");
        (ui.cur_x, ui.cur_y) = (3, 0);
        assert_eq!(open.at(3, 0), 0);
        assert_eq!(Mines::current_key_label(&ui, &open, ffi::CURSOR_SELECT).to_bytes(), b"");
        assert_eq!(Mines::current_key_label(&ui, &open, b'x' as i32).to_bytes(), b"");
    }

    // ---- What is remembered and shown ----

    #[test]
    fn deaths_and_completion_are_saved_with_the_game() {
        let state = layout(&["*..", "...", "..*"]);
        let mut ui = Mines::new_ui(Some(&state));
        assert_eq!(Mines::encode_ui(&ui).unwrap(), "D0");
        ui.deaths = 12;
        assert_eq!(Mines::encode_ui(&ui).unwrap(), "D12");
        ui.completed = true;
        assert_eq!(Mines::encode_ui(&ui).unwrap(), "D12C");

        let read = |text: &str| {
            let mut ui = Mines::new_ui(Some(&state));
            Mines::decode_ui(&mut ui, text.as_bytes(), Some(&state));
            (ui.deaths, ui.completed)
        };
        assert_eq!(read("D12C"), (12, true));
        assert_eq!(read("D3"), (3, false));
        assert_eq!(read("D0C"), (0, true));
        assert_eq!(read("C"), (0, true));
        assert_eq!(read(""), (0, false));
        assert_eq!(read("DC"), (0, false), "as the C reads it: nothing after a D without a number");
        assert_eq!(read("X5C"), (0, false));
    }

    #[test]
    fn winning_is_reported_once_and_stops_the_clock() {
        let state = layout(&["*..", "...", "..*"]);
        let nearly = play(&state, "O2,0;O0,1");
        let won = play(&nearly, "O0,2");
        let dead = play(&nearly, "O0,0");
        let mut ui = Mines::new_ui(Some(&state));
        assert!(Mines::timing_state(&nearly, &mut ui));
        assert!(!Mines::changed_state(&mut ui, Some(&state), &nearly));
        assert!(!ui.completed);
        assert!(!Mines::timing_state(&dead, &mut ui));
        assert!(Mines::changed_state(&mut ui, Some(&nearly), &won));
        assert!(ui.completed);
        assert!(!Mines::timing_state(&won, &mut ui));
        assert!(!Mines::timing_state(&nearly, &mut ui), "nor does it restart after an undo");
        assert!(!Mines::changed_state(&mut ui, Some(&won), &won));
        assert!(!Mines::changed_state(&mut ui, None, &won));
        assert!(!Mines::changed_state(&mut ui, Some(&nearly), &play(&won, "S")));

        // A flash for a win, a longer one for a death, none for Solve
        // or for going backwards.
        assert_eq!(Mines::flash_length(&nearly, &won, 1, &mut ui), 2.0 * FLASH_FRAME);
        assert!(!ui.flash_is_death);
        assert_eq!(Mines::flash_length(&nearly, &dead, 1, &mut ui), 3.0 * FLASH_FRAME);
        assert!(ui.flash_is_death);
        assert_eq!(Mines::flash_length(&won, &nearly, -1, &mut ui), 0.0);
        assert_eq!(Mines::flash_length(&nearly, &won, -1, &mut ui), 0.0);
        assert_eq!(Mines::flash_length(&state, &nearly, 1, &mut ui), 0.0);
        assert_eq!(Mines::flash_length(&nearly, &play(&nearly, "S"), 1, &mut ui), 0.0);
        assert_eq!(Mines::flash_length(&dead, &play(&dead, "S"), 1, &mut ui), 0.0);
        assert_eq!(Mines::anim_length(&nearly, &won, 1, &mut ui), 0.0);
    }

    #[test]
    fn text_format_shows_what_the_player_knows() {
        let state = layout(&["*...", "....", "....", "...*"]);
        assert!(Mines::can_format_as_text_now(&params("4x4")));
        let mut s = play(&state, "O1,1;F3,3");
        s.grid[14] = QUERIED;
        assert_eq!(Mines::text_format(&s), "????\n?1??\n????\n???*\n");
        let dead = play(&play(&state, "O0,0"), "S");
        assert_eq!(Mines::text_format(&dead), "!???\n????\n????\n???!\n");
    }

    #[test]
    fn sizes_and_cursor_location() {
        // A fixed border of 8 pixels on each side.
        assert_eq!(Mines::compute_size(&params("9x9"), 20, None), (196, 196));
        assert_eq!(Mines::compute_size(&params("30x16"), 7, None), (226, 128));
        let state = layout(&["*..", "...", "..*"]);
        let ds = drawstate(&state);
        let mut ui = Mines::new_ui(Some(&state));
        ui.cur_visible = false;
        assert_eq!(Mines::cursor_location(&ui, &ds, &state, &params("3x3")), None);
        ui.cur_visible = true;
        (ui.cur_x, ui.cur_y) = (2, 1);
        assert_eq!(Mines::cursor_location(&ui, &ds, &state, &params("3x3")), Some((48, 28, 20, 20)));
        Mines::set_cursor_visibility(&mut ui, false);
        assert!(!ui.cur_visible);
        assert_eq!(highlight_width(20), 2);
        assert_eq!(highlight_width(9), 1);
        assert_eq!(highlight_width(35), 3);
    }

    #[test]
    fn game_constants() {
        assert_eq!(Mines::NAME.to_bytes(), b"Mines");
        // Left beats right when both are pressed, and a right button
        // (or a stand-in for one) is needed to play.
        assert_eq!(Mines::FLAGS, 4 | ffi::REQUIRE_RBUTTON);
        const {
            assert!(Mines::IS_TIMED && Mines::WANTS_STATUSBAR && Mines::CAN_SOLVE && !Mines::HAS_REQUEST_KEYS)
        };
    }
}
