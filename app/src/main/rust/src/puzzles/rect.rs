//! Rectangles: divide the grid into rectangles, each holding one number
//! and covering as many squares as the number says.
//!
//! Ported from `rect.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits, format_g, scan_int, strtod};
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};

const COL_BACKGROUND: i32 = 0;
const COL_CORRECT: i32 = 1;
const COL_LINE: i32 = 2;
const COL_TEXT: i32 = 3;
const COL_GRID: i32 = 4;
const COL_DRAG: i32 = 5;
const COL_DRAGERASE: i32 = 6;
const COL_CURSOR: i32 = 7;
const NCOLOURS: usize = 8;

const PREFERRED_TILE_SIZE: i32 = 24;
/// (The Android build is a small screen: the border is two pixels and
/// not three quarters of a tile.)
const BORDER: i32 = 2;

const CORNER_TOLERANCE: f32 = 0.15;
const CENTRE_TOLERANCE: f32 = 0.15;

const FLASH_TIME: f32 = 0.13;

/// Bits of what a square is drawn with, above its edges and corners.
const CORRECT: u32 = 1 << 16;
const CURSOR: u32 = 1 << 17;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    expandfactor: f32,
    unique: bool,
}

/// (Without 17x17 and 19x19, which the C leaves out on a small screen.)
const PRESETS: [i32; 5] = [7, 9, 11, 13, 15];

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    /// The numbers, 0 where there is none.
    grid: Rc<[i32]>,
    /// Whether there is an edge to the left of each square.
    vedge: Vec<u8>,
    /// Whether there is an edge above each square.
    hedge: Vec<u8>,
    completed: bool,
    cheated: bool,
    /// Whether each square is in a finished rectangle.
    correct: Vec<u8>,
}

impl State {
    /// Whether there can be an edge above square (x, y).
    fn hrange(&self, x: i32, y: i32) -> bool {
        x >= 0 && x < self.w && y >= 1 && y < self.h
    }

    /// Whether there can be an edge to the left of square (x, y).
    fn vrange(&self, x: i32, y: i32) -> bool {
        x >= 1 && x < self.w && y >= 0 && y < self.h
    }

    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.w + x) as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Point {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Rect {
    x: i32,
    y: i32,
    w: i32,
    h: i32,
}

impl Rect {
    fn contains(&self, x: i32, y: i32) -> bool {
        x >= self.x && x < self.x + self.w && y >= self.y && y < self.y + self.h
    }

    fn contains_rect(&self, other: &Rect) -> bool {
        other.x >= self.x
            && other.x + other.w <= self.x + self.w
            && other.y >= self.y
            && other.y + other.h <= self.y + self.h
    }
}

/// A number and the squares it may yet be put in.
#[derive(Clone, Debug, PartialEq)]
struct NumberData {
    area: i32,
    points: Vec<Point>,
}

// ----------------------------------------------------------------------
// The solver.
//
// It does more than solve: the generator runs it on a grid of rectangles
// before the numbers are placed, with every square of a rectangle a
// candidate for its number, and has it choose where the numbers must go
// for the solution to be the only one.
//
// The C keeps, for every rectangle, a list of the places it may be and,
// for every rectangle and square, how many of those cover the square, and
// goes over all of it again after every change, which takes it seconds
// at 60x60 and longer from there. This does the same things in the same
// order (which matters: an entry taken out of a list is replaced by the
// last, and the generator picks from the lists by number) but looks only
// at what a change can have affected.

struct Solver<'a> {
    w: i32,
    h: i32,
    numbers: &'a mut [NumberData],
    /// The places each rectangle may still be.
    places: Vec<Vec<Rect>>,
    /// For each of those, how many squares in it are candidates for some
    /// other rectangle's number (kept only for the generator).
    foreign: Vec<Vec<i32>>,
    foreign_sum: Vec<i64>,
    winnowing: bool,
    /// The part of the grid each rectangle's places were within at the
    /// start, and over it, how many of them cover each square.
    boxes: Vec<Rect>,
    counts: Vec<Vec<i32>>,
    /// For each square, how many rectangles have a place covering it,
    /// and the squares not known to be anyone's where that is one.
    cover: Vec<i32>,
    lone: BTreeSet<usize>,
    /// For each square, the rectangle it is known to be part of, or -1.
    owner: Vec<i32>,
    /// For each square, the rectangle whose number may go there, or -1.
    rectbyplace: Vec<i32>,
    /// Rectangles whose list has changed since the squares common to all
    /// their places were last marked.
    restudy: Vec<bool>,
    /// Whether no place has been looked at yet.
    fresh: bool,
    /// For each rectangle, squares found to be another's that some place
    /// of it covers.
    bad: Vec<Vec<Point>>,
    /// Rectangles that have lost candidates for their own number.
    lost: Vec<bool>,
    /// The rectangle whose candidates were last reduced, and the others
    /// that have a place covering one of those left.
    moved: Option<usize>,
    crowd: Vec<bool>,
}

impl<'a> Solver<'a> {
    fn new(w: i32, h: i32, numbers: &'a mut [NumberData], winnowing: bool) -> Solver<'a> {
        let n = numbers.len();
        let area = (w * h) as usize;

        // Start with a list of candidate positions for each rectangle.
        let mut places = Vec::with_capacity(n);
        let mut boxes = Vec::with_capacity(n);
        let mut counts = Vec::with_capacity(n);
        let mut cover = vec![0; area];
        for number in numbers.iter() {
            // The bounding rectangle of the candidates for the number.
            let (mut minx, mut miny, mut maxx, mut maxy) = (w, h, -1, -1);
            for p in &number.points {
                minx = minx.min(p.x);
                miny = miny.min(p.y);
                maxx = maxx.max(p.x);
                maxy = maxy.max(p.y);
            }
            // When the candidates fill it, anything that overlaps it
            // holds one.
            let filled = !number.points.is_empty()
                && number.points.len() as i64 == (maxx - minx + 1) as i64 * (maxy - miny + 1) as i64;

            // Every placement that overlaps it and holds a candidate.
            let mut list = Vec::new();
            let area = number.area;
            let mut rw = 1;
            while rw <= area && rw <= w {
                let rh = area / rw;
                if area % rw == 0 && rh <= h {
                    for y in (miny - rh + 1).max(0)..=maxy.min(h - rh) {
                        for x in (minx - rw + 1).max(0)..=maxx.min(w - rw) {
                            let r = Rect { x, y, w: rw, h: rh };
                            if filled || number.points.iter().any(|p| r.contains(p.x, p.y)) {
                                list.push(r);
                            }
                        }
                    }
                }
                rw += 1;
            }

            // How many of them cover each square.
            let (mut x0, mut y0, mut x1, mut y1) = (w, h, 0, 0);
            for r in &list {
                x0 = x0.min(r.x);
                y0 = y0.min(r.y);
                x1 = x1.max(r.x + r.w);
                y1 = y1.max(r.y + r.h);
            }
            let bx =
                if list.is_empty() { Rect::default() } else { Rect { x: x0, y: y0, w: x1 - x0, h: y1 - y0 } };
            let count = tally(&bx, &list);
            for y in 0..bx.h {
                for x in 0..bx.w {
                    if count[(y * bx.w + x) as usize] > 0 {
                        cover[((y + bx.y) * w + x + bx.x) as usize] += 1;
                    }
                }
            }
            places.push(list);
            boxes.push(bx);
            counts.push(count);
        }

        // Which rectangle's number may go in each square. (No square is a
        // candidate for two: the solver is given either numbers in their
        // places or rectangles that do not overlap.)
        let mut rectbyplace = vec![-1; area];
        for (i, number) in numbers.iter().enumerate() {
            for p in &number.points {
                let sq = (p.y * w + p.x) as usize;
                assert!(rectbyplace[sq] == -1);
                rectbyplace[sq] = i as i32;
            }
        }

        Solver {
            w,
            h,
            foreign: places.iter().map(|list| vec![0; if winnowing { list.len() } else { 0 }]).collect(),
            foreign_sum: vec![0; n],
            winnowing,
            lone: (0..area).filter(|&sq| cover[sq] == 1).collect(),
            places,
            boxes,
            counts,
            cover,
            owner: vec![-1; area],
            rectbyplace,
            restudy: vec![true; n],
            fresh: true,
            bad: vec![Vec::new(); n],
            lost: vec![false; n],
            moved: None,
            crowd: vec![false; n],
            numbers,
        }
    }

    /// How many places of rectangle `i` cover a square.
    fn count(&self, i: usize, x: i32, y: i32) -> i32 {
        let b = &self.boxes[i];
        if b.contains(x, y) {
            self.counts[i][((y - b.y) * b.w + (x - b.x)) as usize]
        } else {
            0
        }
    }

    /// Takes a place out of a rectangle's list, putting the last in the
    /// list where it was.
    fn remove_place(&mut self, i: usize, j: usize) {
        let r = self.places[i].swap_remove(j);
        let b = self.boxes[i];
        for y in r.y..r.y + r.h {
            for x in r.x..r.x + r.w {
                let c = &mut self.counts[i][((y - b.y) * b.w + (x - b.x)) as usize];
                *c -= 1;
                if *c == 0 {
                    let sq = (y * self.w + x) as usize;
                    self.cover[sq] -= 1;
                    if self.cover[sq] == 1 && self.owner[sq] < 0 {
                        self.lone.insert(sq);
                    } else if self.cover[sq] == 0 {
                        self.lone.remove(&sq);
                    }
                }
            }
        }
        if self.winnowing {
            self.foreign_sum[i] -= self.foreign[i].swap_remove(j) as i64;
        }
        self.restudy[i] = true;
    }

    /// Takes a candidate out of the list for a rectangle's number, putting
    /// the last in the list where it was.
    fn remove_number(&mut self, k: usize, m: usize) {
        let p = self.numbers[k].points.swap_remove(m);
        self.rectbyplace[(p.y * self.w + p.x) as usize] = -1;
        for i in 0..self.places.len() {
            if i != k && self.count(i, p.x, p.y) > 0 {
                for (j, r) in self.places[i].iter().enumerate() {
                    if r.contains(p.x, p.y) {
                        self.foreign[i][j] -= 1;
                        self.foreign_sum[i] -= 1;
                    }
                }
            }
        }
    }

    /// Records that a square is part of rectangle `i`, if that is
    /// possible.
    fn mark(&mut self, i: usize, x: i32, y: i32) -> bool {
        let sq = (y * self.w + x) as usize;
        if self.owner[sq] == i as i32 {
            return true;
        }
        if self.owner[sq] >= 0 || self.count(i, x, y) <= 0 {
            return false; // inconsistency
        }
        self.owner[sq] = i as i32;
        self.lone.remove(&sq);
        for j in 0..self.places.len() {
            if j != i && self.count(j, x, y) > 0 {
                self.bad[j].push(Point { x, y });
            }
        }
        true
    }

    /// Rules out places for the first time, when none has been looked at
    /// before and every rule has to be tried on every one. Returns whether
    /// any went.
    ///
    /// (The C goes over the squares of each place, which on a large grid
    /// is hundreds of millions of squares. This asks the same of each by
    /// sums over the grid, and for all the places of one shape at once
    /// which of them have room for the whole of another rectangle's
    /// candidates.)
    fn first_pass(&mut self) -> bool {
        let n = self.places.len();
        let (w, h) = (self.w, self.h);
        let mut done_something = false;

        // The squares that are a candidate for some number, the squares
        // known to be some rectangle's, and each rectangle's own of those.
        let candidates = Sums::new(w, h, |sq| self.rectbyplace[sq] >= 0);
        let owned = Sums::new(w, h, |sq| self.owner[sq] >= 0);
        let mut mine = vec![Vec::new(); n];
        for (sq, &o) in self.owner.iter().enumerate() {
            if o >= 0 {
                mine[o as usize].push(Point { x: sq as i32 % w, y: sq as i32 / w });
            }
        }
        // The bounding rectangle of each number's candidates, and whether
        // they fill it.
        let spans: Vec<(Rect, bool)> = self
            .numbers
            .iter()
            .map(|number| {
                let (mut x0, mut y0, mut x1, mut y1) = (w, h, 0, 0);
                for p in &number.points {
                    x0 = x0.min(p.x);
                    y0 = y0.min(p.y);
                    x1 = x1.max(p.x + 1);
                    y1 = y1.max(p.y + 1);
                }
                let span = Rect { x: x0, y: y0, w: x1 - x0, h: y1 - y0 };
                (span, number.points.len() as i64 == span.w as i64 * span.h as i64)
            })
            .collect();

        let mut room = Vec::new();
        for i in 0..n {
            let list = core::mem::take(&mut self.places[i]);
            let mut del = vec![false; list.len()];
            let mut foreign = vec![0; list.len()];

            // The list is in runs of one shape.
            let mut start = 0;
            while start < list.len() {
                let (rw, rh) = (list[start].w, list[start].h);
                let len = list[start..].iter().take_while(|r| (r.w, r.h) == (rw, rh)).count();
                let run = &list[start..start + len];

                // Where a place of this shape has the whole of another
                // rectangle's candidates in it.
                let (mut x0, mut y0, mut x1, mut y1) = (w, h, 0, 0);
                for r in run {
                    x0 = x0.min(r.x);
                    y0 = y0.min(r.y);
                    x1 = x1.max(r.x);
                    y1 = y1.max(r.y);
                }
                let (gw, gh) = ((x1 - x0 + 2) as usize, (y1 - y0 + 2) as usize);
                room.clear();
                room.resize(gw * gh, 0i32);
                for (k, (span, _)) in spans.iter().enumerate() {
                    if k == i || span.w > rw || span.h > rh {
                        continue;
                    }
                    let (xa, xb) = ((span.x + span.w - rw).max(x0), span.x.min(x1));
                    let (ya, yb) = ((span.y + span.h - rh).max(y0), span.y.min(y1));
                    if xa > xb || ya > yb {
                        continue;
                    }
                    let (xa, xb, ya, yb) =
                        ((xa - x0) as usize, (xb - x0) as usize, (ya - y0) as usize, (yb - y0) as usize);
                    room[ya * gw + xa] += 1;
                    room[ya * gw + xb + 1] -= 1;
                    room[(yb + 1) * gw + xa] -= 1;
                    room[(yb + 1) * gw + xb + 1] += 1;
                }
                for y in 0..gh {
                    for x in 0..gw {
                        let mut v = room[y * gw + x];
                        if x > 0 {
                            v += room[y * gw + x - 1];
                        }
                        if y > 0 {
                            v += room[(y - 1) * gw + x];
                        }
                        if x > 0 && y > 0 {
                            v -= room[(y - 1) * gw + x - 1];
                        }
                        room[y * gw + x] = v;
                    }
                }

                for (j, r) in run.iter().enumerate() {
                    // The candidates for its own number that it holds.
                    let (span, filled) = &spans[i];
                    let own = if *filled {
                        let across = (r.x + r.w).min(span.x + span.w) - r.x.max(span.x);
                        let down = (r.y + r.h).min(span.y + span.h) - r.y.max(span.y);
                        across.max(0) * down.max(0)
                    } else {
                        self.numbers[i].points.iter().filter(|p| r.contains(p.x, p.y)).count() as i32
                    };
                    let others =
                        owned.within(r) - mine[i].iter().filter(|p| r.contains(p.x, p.y)).count() as i32;
                    del[start + j] =
                        others > 0 || room[(r.y - y0) as usize * gw + (r.x - x0) as usize] > 0 || own == 0;
                    foreign[start + j] = candidates.within(r) - own;
                }
                start += len;
            }

            // Take them out as the C does, each replaced by the last in
            // the list.
            let mut list = list;
            let before = list.len();
            let mut j = 0;
            while j < list.len() {
                if del[j] {
                    list.swap_remove(j);
                    del.swap_remove(j);
                    foreign.swap_remove(j);
                } else {
                    j += 1;
                }
            }

            if list.len() != before {
                done_something = true;
                self.restudy[i] = true;

                // Count again what covers each square.
                let b = self.boxes[i];
                let count = tally(&b, &list);
                for y in 0..b.h {
                    for x in 0..b.w {
                        let at = (y * b.w + x) as usize;
                        if self.counts[i][at] > 0 && count[at] == 0 {
                            let sq = ((y + b.y) * w + x + b.x) as usize;
                            self.cover[sq] -= 1;
                            if self.cover[sq] == 1 && self.owner[sq] < 0 {
                                self.lone.insert(sq);
                            } else if self.cover[sq] == 0 {
                                self.lone.remove(&sq);
                            }
                        }
                    }
                }
                self.counts[i] = count;
            }
            if self.winnowing {
                self.foreign_sum[i] = foreign.iter().map(|&f| f as i64).sum();
                self.foreign[i] = foreign;
            }
            self.places[i] = list;
            self.bad[i].clear();
        }
        done_something
    }

    /// Runs the deductions until nothing more comes of them. Returns
    /// false if the puzzle turned out to be impossible.
    fn run(&mut self, mut rs: Option<&mut RandomState>) -> bool {
        let n = self.places.len();
        let (w, h) = (self.w, self.h);

        loop {
            let mut done_something = false;

            // Rectangles whose number has one candidate position left:
            // that square is theirs.
            for i in 0..n {
                if self.numbers[i].points.len() == 1 {
                    let p = self.numbers[i].points[0];
                    if !self.mark(i, p.x, p.y) {
                        return false;
                    }
                }
            }

            // So are the squares common to every place a rectangle may
            // be.
            for i in 0..n {
                if !core::mem::take(&mut self.restudy[i]) {
                    continue;
                }
                let (mut minx, mut miny, mut maxx, mut maxy) = (0, 0, w, h);
                for r in &self.places[i] {
                    minx = minx.max(r.x);
                    miny = miny.max(r.y);
                    maxx = maxx.min(r.x + r.w);
                    maxy = maxy.min(r.y + r.h);
                }
                for y in miny..maxy {
                    for x in minx..maxx {
                        if !self.mark(i, x, y) {
                            return false;
                        }
                    }
                }
            }

            // Look at each rectangle in turn and rule out places: those
            // that cover a square known to be another's, or every
            // candidate for another's number, or no candidate for its
            // own.
            let moved = self.moved.take().map(|k| {
                let (mut x0, mut y0, mut x1, mut y1) = (w, h, 0, 0);
                for p in &self.numbers[k].points {
                    x0 = x0.min(p.x);
                    y0 = y0.min(p.y);
                    x1 = x1.max(p.x + 1);
                    y1 = y1.max(p.y + 1);
                }
                Rect { x: x0, y: y0, w: x1 - x0, h: y1 - y0 }
            });
            if core::mem::take(&mut self.fresh) {
                done_something = self.first_pass();
            }
            for i in 0..n {
                let bad = core::mem::take(&mut self.bad[i]);
                let crowd = core::mem::take(&mut self.crowd[i]).then_some(moved).flatten();
                let lost = core::mem::take(&mut self.lost[i]);
                if bad.is_empty() && crowd.is_none() && !lost {
                    continue;
                }
                let mut j = 0;
                while j < self.places[i].len() {
                    let r = self.places[i][j];
                    let del = bad.iter().any(|p| r.contains(p.x, p.y))
                        || crowd.is_some_and(|k| r.contains_rect(&k))
                        || (lost && !self.numbers[i].points.iter().any(|p| r.contains(p.x, p.y)));
                    if del {
                        self.remove_place(i, j);
                        done_something = true;
                    } else {
                        j += 1;
                    }
                }
            }

            // Look at each square not known to be anyone's, in order: if
            // only one rectangle can cover it, that rectangle must. (A
            // square that comes down to one rectangle while this is going
            // on is dealt with now if it is further on, and next time
            // round if not.)
            let mut from = 0;
            while let Some(&sq) = self.lone.range(from..).next() {
                from = sq + 1;
                let (x, y) = (sq as i32 % w, sq as i32 / w);
                let index = (0..n).find(|&i| self.count(i, x, y) > 0).expect("a rectangle");
                let mut j = 0;
                while j < self.places[index].len() {
                    if self.places[index][j].contains(x, y) {
                        j += 1;
                    } else {
                        self.remove_place(index, j);
                        done_something = true;
                    }
                }
            }

            if done_something {
                continue;
            }

            // Nothing more follows from the candidates as they are. The
            // generator now narrows them down: it picks a place of some
            // rectangle that covers a candidate for another's number, and
            // takes away that number's candidates outside it, so that the
            // place is ruled out next time round.
            if let Some(rs) = rs.as_deref_mut() {
                let total: i64 = self.foreign_sum.iter().sum();
                if total > 0 {
                    let mut index = rs.upto(total as c_ulong) as i64;
                    let mut i = 0;
                    while index >= self.foreign_sum[i] {
                        index -= self.foreign_sum[i];
                        i += 1;
                    }
                    let mut j = 0;
                    while index >= self.foreign[i][j] as i64 {
                        index -= self.foreign[i][j] as i64;
                        j += 1;
                    }
                    let r = self.places[i][j];
                    let mut k = usize::MAX;
                    'found: for y in r.y..r.y + r.h {
                        for x in r.x..r.x + r.w {
                            let other = self.rectbyplace[(y * w + x) as usize];
                            if other >= 0 && other != i as i32 {
                                if index == 0 {
                                    k = other as usize;
                                    break 'found;
                                }
                                index -= 1;
                            }
                        }
                    }

                    let mut m = 0;
                    while m < self.numbers[k].points.len() {
                        let p = self.numbers[k].points[m];
                        if r.contains(p.x, p.y) {
                            m += 1;
                        } else {
                            self.remove_number(k, m);
                            done_something = true;
                        }
                    }

                    if done_something {
                        self.lost[k] = true;
                        self.moved = Some(k);
                        let p = self.numbers[k].points[0];
                        for i in 0..n {
                            if i != k && self.count(i, p.x, p.y) > 0 {
                                self.crowd[i] = true;
                            }
                        }
                    }
                }
            }

            if !done_something {
                return true;
            }
        }
    }
}

/// How many of some rectangles cover each square of the part of the grid
/// they lie in.
fn tally(bx: &Rect, list: &[Rect]) -> Vec<i32> {
    let (bw, bh) = (bx.w as usize, bx.h as usize);
    // The corners of each, then sums along the rows and down the columns.
    let mut diff = vec![0i32; (bw + 1) * (bh + 1)];
    for r in list {
        let (x0, y0) = ((r.x - bx.x) as usize, (r.y - bx.y) as usize);
        let (x1, y1) = (x0 + r.w as usize, y0 + r.h as usize);
        diff[y0 * (bw + 1) + x0] += 1;
        diff[y0 * (bw + 1) + x1] -= 1;
        diff[y1 * (bw + 1) + x0] -= 1;
        diff[y1 * (bw + 1) + x1] += 1;
    }
    let mut count = vec![0; bw * bh];
    for y in 0..bh {
        let mut along = 0;
        for x in 0..bw {
            along += diff[y * (bw + 1) + x];
            count[y * bw + x] = along + if y > 0 { count[(y - 1) * bw + x] } else { 0 };
        }
    }
    count
}

/// How many squares of some kind there are in any rectangle of the grid.
struct Sums {
    w: i32,
    sums: Vec<i32>,
}

impl Sums {
    fn new(w: i32, h: i32, mut is: impl FnMut(usize) -> bool) -> Sums {
        let stride = (w + 1) as usize;
        let mut sums = vec![0; stride * (h + 1) as usize];
        for y in 0..h as usize {
            let mut along = 0;
            for x in 0..w as usize {
                along += is(y * w as usize + x) as i32;
                sums[(y + 1) * stride + x + 1] = sums[y * stride + x + 1] + along;
            }
        }
        Sums { w, sums }
    }

    fn within(&self, r: &Rect) -> i32 {
        let at = |x: i32, y: i32| self.sums[(y * (self.w + 1) + x) as usize];
        at(r.x + r.w, r.y + r.h) - at(r.x, r.y + r.h) - at(r.x + r.w, r.y) + at(r.x, r.y)
    }
}

/// Solves as far as it can. Returns 0 if the puzzle is impossible, 1 if
/// every rectangle has been placed, and 2 if some could not be, for
/// being ambiguous or too hard. Given edges, it draws those of the
/// rectangles it has placed. Given random numbers, it narrows down the
/// candidates for the numbers until there is one solution.
fn rect_solver(
    w: i32,
    h: i32,
    numbers: &mut [NumberData],
    edges: Option<(&mut [u8], &mut [u8])>,
    rs: Option<&mut RandomState>,
) -> i32 {
    let mut solver = Solver::new(w, h, numbers, rs.is_some());
    solver.run(rs);
    finish(w, h, &solver.places, edges)
}

/// What the solver has to say for itself when it stops. (As in the C, the
/// answer goes by the last rectangle that is not placed: the callers want
/// only to know whether it is 1.)
fn finish(w: i32, h: i32, places: &[Vec<Rect>], mut edges: Option<(&mut [u8], &mut [u8])>) -> i32 {
    let mut ret = 1;
    for list in places {
        if list.is_empty() {
            ret = 0; // inconsistency
        } else if list.len() > 1 {
            ret = 2; // remaining uncertainty
        } else if let Some((hedge, vedge)) = edges.as_mut() {
            // Place the rectangle in its only possible position.
            let r = &list[0];
            for y in 0..r.h {
                if r.x > 0 {
                    vedge[((r.y + y) * w + r.x) as usize] = 1;
                }
                if r.x + r.w < w {
                    vedge[((r.y + y) * w + r.x + r.w) as usize] = 1;
                }
            }
            for x in 0..r.w {
                if r.y > 0 {
                    hedge[(r.y * w + r.x + x) as usize] = 1;
                }
                if r.y + r.h < h {
                    hedge[((r.y + r.h) * w + r.x + x) as usize] = 1;
                }
            }
        }
    }
    ret
}

// ----------------------------------------------------------------------
// Grid generation.

/// The limits of the region within which any rectangle of free squares
/// containing (sx, sy) must fall: for each column, the highest and lowest
/// rows such a rectangle reaching that column can use.
fn region_limits(w: i32, h: i32, grid: &[i32], sx: i32, sy: i32, top: &mut [i32], bottom: &mut [i32]) {
    for dy in [-1, 1] {
        let array: &mut [i32] = if dy == -1 { &mut *top } else { &mut *bottom };
        for dx in [-1, 1] {
            let mut x = sx;
            while x >= 0 && x < w {
                array[x as usize] = -2 * h * dy;
                let mut y = sy;
                while y >= 0 && y < h {
                    if grid[(y * w + x) as usize] == -1
                        && (x == sx || dy * y <= dy * array[(x - dx) as usize])
                    {
                        array[x as usize] = y;
                    } else {
                        break;
                    }
                    y += dy;
                }
                x += dx;
            }
        }
    }
}

/// With `pick` `None`, counts the rectangles that could be placed over
/// the square (sx, sy) and returns the count in `Err`. With a number, it
/// returns that one of them in `Ok`.
///
/// (The C tries every position of every size of rectangle. This goes
/// through the same sizes and columns in the same order and works out
/// how many rows fit for each.)
fn enum_rects(
    w: i32,
    h: i32,
    grid: &[i32],
    pick: Option<i32>,
    sx: i32,
    sy: i32,
    scratch: &mut [i32],
) -> Result<Rect, i32> {
    // Maximum rectangle area is 1/6 of total grid size, unless this means
    // we can't place any rectangles at all in which case we set it to 2
    // at minimum.
    let maxarea = (w * h / 6).max(2);

    let (top, bottom) = scratch.split_at_mut(w as usize);
    region_limits(w, h, grid, sx, sy, top, bottom);

    // The largest rectangle that fits in the region, so that the loops
    // below can stop early when there is not much space left.
    let mut realmaxarea = 0;
    for x in 0..w {
        let rh = bottom[x as usize] - top[x as usize] + 1;
        if rh <= 0 {
            continue; // no rectangles can start here
        }

        let dx = if x > sx { -1 } else { 1 };
        let mut x2 = x;
        while x2 >= 0 && x2 < w {
            if bottom[x2 as usize] < bottom[x as usize] || top[x2 as usize] > top[x as usize] {
                break;
            }
            x2 += dx;
        }

        let rw = (x2 - x).abs();
        realmaxarea = realmaxarea.max(rw * rh);
    }
    realmaxarea = realmaxarea.min(maxarea);

    // Rectangles which go right the way across the grid are boring,
    // although they can't be helped in the case of extremely small grids.
    let mut mw = w - 1;
    if mw < 3 {
        mw += 1;
    }
    let mut mh = h - 1;
    if mh < 3 {
        mh += 1;
    }

    let mut index = 0;
    for rw in 1..=mw {
        for rh in 1..=mh {
            if rw * rh > realmaxarea {
                break;
            }
            if rw * rh == 1 {
                continue;
            }
            for x in (sx - rw + 1).max(0)..=sx.min(w - rw) {
                let (l, r) = (x as usize, (x + rw - 1) as usize);
                let lo = (sy - rh + 1).max(0).max(top[l]).max(top[r]);
                let hi = sy.min(h - rh).min(bottom[l] - rh + 1).min(bottom[r] - rh + 1);
                if hi >= lo {
                    let here = hi - lo + 1;
                    if let Some(pick) = pick {
                        if pick < index + here {
                            return Ok(Rect { x, y: lo + (pick - index), w: rw, h: rh });
                        }
                    }
                    index += here;
                }
            }
        }
    }

    assert!(pick.is_none());
    Err(index)
}

fn place_rect(w: i32, grid: &mut [i32], r: Rect) {
    let idx = r.y * w + r.x;
    for x in r.x..r.x + r.w {
        for y in r.y..r.y + r.h {
            grid[(y * w + x) as usize] = idx;
        }
    }
}

/// The rectangle a square of the grid is in.
fn find_rect(w: i32, h: i32, grid: &[i32], x: i32, y: i32) -> Rect {
    // Find the top left of the rectangle.
    let idx = grid[(y * w + x) as usize];
    if idx < 0 {
        return Rect { x, y, w: 1, h: 1 }; // 1x1 singleton here
    }
    let (x, y) = (idx % w, idx / w);

    // Find the width and height of the rectangle.
    let mut rw = 1;
    while x + rw < w && grid[(y * w + x + rw) as usize] == idx {
        rw += 1;
    }
    let mut rh = 1;
    while y + rh < h && grid[((y + rh) * w + x) as usize] == idx {
        rh += 1;
    }
    Rect { x, y, w: rw, h: rh }
}

/// Divides a grid of the size asked for into rectangles. Each square of
/// what is returned holds the index of the top left square of its
/// rectangle.
fn make_layout(params: &Params, rs: &mut RandomState) -> Vec<i32> {
    // The smaller width and height of the base grid, which is stretched
    // afterwards. (A side of 1 stays 1: the C as it came made it 0 for
    // any expansion at all, and then asked for an array of -1 entries.)
    let small = |n: i32| {
        let small = (n as f32 / (1.0 + params.expandfactor)) as i32;
        if n >= 2 {
            small.max(2)
        } else {
            small.max(1)
        }
    };
    let (mut w2, mut h2) = (small(params.w), small(params.h));
    let (mut pw, mut ph) = (params.w, params.h);

    let mut grid = vec![-1; (w2 * h2) as usize];
    let mut scratch = vec![0; 2 * w2 as usize];
    let mut nsquares = w2 * h2;

    // Place rectangles until we can't any more, by finding a square not
    // yet covered and choosing at random a rectangle to cover it.
    while nsquares > 0 {
        let mut square = rs.upto(nsquares as c_ulong) as i32;
        let at = grid
            .iter()
            .position(|&v| {
                if v == -1 {
                    square -= 1;
                }
                square < 0
            })
            .expect("a free square") as i32;
        let (x, y) = (at % w2, at / w2);

        // Now see how many rectangles fit around this one.
        let n = enum_rects(w2, h2, &grid, None, x, y, &mut scratch).unwrap_err();

        if n == 0 {
            // No rectangle can cover this square, so it must be a
            // singleton. Mark it -2 so we know not to keep trying.
            grid[at as usize] = -2;
            nsquares -= 1;
        } else {
            // Pick one at random and place it.
            let n = rs.upto(n as c_ulong) as i32;
            let r = enum_rects(w2, h2, &grid, Some(n), x, y, &mut scratch).expect("a rectangle");
            place_rect(w2, &mut grid, r);
            nsquares -= r.w * r.h;
        }
    }

    // Deal with the singletons left in the grid, one by one, each by a
    // local change to the layout: a 1 x n rectangle is extended out from
    // the singleton, taking a layer off the end of the rectangle beside
    // it (or all of it, if that is 1 x n itself). When no direction will
    // do, the singleton is surrounded by four rectangles of two squares,
    // and all nine squares become one rectangle.
    for x in 0..w2 {
        for y in 0..h2 {
            if grid[(y * w2 + x) as usize] >= 0 {
                continue;
            }

            // We can extend in a direction if the rectangle on that side
            // is not of two squares and we are at one end of the edge of
            // it we are touching, or it is of two squares (or one) and we
            // are on its short side.
            let across = |r: Rect| (r.w * r.h > 2 && (r.y == y || r.y + r.h - 1 == y)) || r.h == 1;
            let along = |r: Rect| (r.w * r.h > 2 && (r.x == x || r.x + r.w - 1 == x)) || r.w == 1;
            let mut dirs = Vec::with_capacity(4);
            if x < w2 - 1 && across(find_rect(w2, h2, &grid, x + 1, y)) {
                dirs.push(1); // right
            }
            if y > 0 && along(find_rect(w2, h2, &grid, x, y - 1)) {
                dirs.push(2); // up
            }
            if x > 0 && across(find_rect(w2, h2, &grid, x - 1, y)) {
                dirs.push(4); // left
            }
            if y < h2 - 1 && along(find_rect(w2, h2, &grid, x, y + 1)) {
                dirs.push(8); // down
            }

            if dirs.is_empty() {
                place_rect(w2, &mut grid, Rect { x: x - 1, y: y - 1, w: 3, h: 3 });
                continue;
            }

            let dir = dirs[rs.upto(dirs.len() as c_ulong) as usize];
            let (mut r1, r2);
            match dir {
                1 => {
                    r1 = find_rect(w2, h2, &grid, x + 1, y);
                    r2 = Rect { x, y, w: 1 + r1.w, h: 1 };
                    if r1.y == y {
                        r1.y += 1;
                    }
                    r1.h -= 1;
                }
                2 => {
                    r1 = find_rect(w2, h2, &grid, x, y - 1);
                    r2 = Rect { x, y: r1.y, w: 1, h: 1 + r1.h };
                    if r1.x == x {
                        r1.x += 1;
                    }
                    r1.w -= 1;
                }
                4 => {
                    r1 = find_rect(w2, h2, &grid, x - 1, y);
                    r2 = Rect { x: r1.x, y, w: 1 + r1.w, h: 1 };
                    if r1.y == y {
                        r1.y += 1;
                    }
                    r1.h -= 1;
                }
                _ => {
                    r1 = find_rect(w2, h2, &grid, x, y + 1);
                    r2 = Rect { x, y, w: 1, h: 1 + r1.h };
                    if r1.x == x {
                        r1.x += 1;
                    }
                    r1.w -= 1;
                }
            }
            if r1.h > 0 && r1.w > 0 {
                place_rect(w2, &mut grid, r1);
            }
            place_rect(w2, &mut grid, r2);
        }
    }

    // Stretch the grid to the size asked for, in two passes: extend it
    // downwards until it is the right height, transpose it, do the same
    // again (which gets the width right), and transpose it back.
    for _ in 0..2 {
        // Set up the new grid.
        let (w3, h3) = (w2, ph);
        let mut grid2 = vec![0; (w3 * h3) as usize];
        let mut expand = vec![0; (h2 - 1).max(0) as usize];
        let mut whereabouts = vec![0; w2 as usize];
        let at2 = |x: i32, y: i32| (y * w2 + x) as usize;
        let at3 = |x: i32, y: i32| (y * w3 + x) as usize;

        // Decide which horizontal edges are going to get expanded, and by
        // how much.
        for _ in h2..ph {
            expand[rs.upto((h2 - 1) as c_ulong) as usize] += 1;
        }

        // Perform the expansion: alternately copy a row from grid into
        // grid2, and invent some number of rows where there was only a
        // line between rows, deciding at random where among them each
        // rectangle edge that ran along the line goes.
        let (mut y2, mut y2last) = (0, 0);
        for y in 0..h2 {
            // Copy a single line from row y of grid into row y2 of grid2.
            for x in 0..w2 {
                let val = grid[at2(x, y)];
                // If the rectangle starts on this line and isn't already
                // started in the new grid...
                grid2[at3(x, y2)] = if val / w2 == y && (y2 == 0 || grid2[at3(x, y2 - 1)] / w3 < y2last) {
                    y2 * w3 + val % w2
                } else {
                    grid2[at3(x, y2 - 1)]
                };
            }

            // If that was the last line, terminate the loop early.
            y2 += 1;
            if y2 == h3 {
                break;
            }

            y2last = y2;

            // Invent some number of additional lines. First walk along
            // this line working out where to put all the edges that
            // coincide with it.
            let mut yx = -1;
            for x in 0..w2 {
                if grid[at2(x, y)] != grid[at2(x, y + 1)] {
                    // This is a horizontal edge, so it needs placing: a
                    // new decision where it begins, the same as the last
                    // where it carries on.
                    if x == 0
                        || (grid[at2(x - 1, y)] != grid[at2(x, y)]
                            && grid[at2(x - 1, y + 1)] != grid[at2(x, y + 1)])
                    {
                        yx = rs.upto((expand[y as usize] + 1) as c_ulong) as i32;
                    }
                } else {
                    yx = -1;
                }
                whereabouts[x as usize] = yx;
            }

            for yx in 0..expand[y as usize] {
                // Invent a single row. Each square copies the one above
                // it, unless the new rectangle starts here.
                for x in 0..w2 {
                    grid2[at3(x, y2)] = if yx == whereabouts[x as usize] {
                        y2 * w3 + grid[at2(x, y + 1)] % w2
                    } else {
                        grid2[at3(x, y2 - 1)]
                    };
                }
                y2 += 1;
            }
        }

        // Transpose.
        let (nw, nh) = (h3, w3);
        grid = vec![0; (nw * nh) as usize];
        for x in 0..nw {
            for y in 0..nh {
                let tmp = grid2[(x * w3 + y) as usize];
                grid[(y * nw + x) as usize] = (tmp % w3) * nw + tmp / w3;
            }
        }
        (w2, h2) = (nw, nh);
        (pw, ph) = (ph, pw);
    }
    debug_assert!((w2, h2, pw, ph) == (params.w, params.h, params.w, params.h));

    grid
}

/// Each rectangle of a layout as a number to be placed, with every square
/// of it a candidate for where.
fn candidates(w: i32, h: i32, grid: &[i32]) -> Vec<NumberData> {
    let mut nd = Vec::new();
    for y in 0..h {
        for x in 0..w {
            if grid[(y * w + x) as usize] == y * w + x {
                let r = find_rect(w, h, grid, x, y);
                let mut points = Vec::with_capacity((r.w * r.h) as usize);
                for j in 0..r.h {
                    for k in 0..r.w {
                        points.push(Point { x: k + r.x, y: j + r.y });
                    }
                }
                nd.push(NumberData { area: r.w * r.h, points });
            }
        }
    }
    nd
}

/// A grid of numbers as a description: the numbers, with a letter for
/// each run of squares without one (`a` for one square, up to `z` for
/// 26) and `_` between numbers side by side.
fn encode_desc(numbers: &[i32]) -> String {
    let area = numbers.len();
    let mut desc = String::new();
    let mut run = 0;
    for i in 0..=area {
        let n = if i < area { numbers[i] } else { -1 };

        if n == 0 {
            run += 1;
        } else {
            if run > 0 {
                while run > 0 {
                    let c = run.min(26);
                    desc.push((b'a' - 1 + c as u8) as char);
                    run -= c;
                }
            } else if !desc.is_empty() && n > 0 {
                // (If there's a number in the very top left or bottom
                // right, there's no point putting an unnecessary _ before
                // or after it.)
                desc.push('_');
            }
            if n > 0 {
                desc.push_str(&format!("{n}"));
            }
            run = 0;
        }
    }
    desc
}

/// Lays out rectangles, and places the numbers so that the solver can
/// find them again, until that works. Returns the description and the
/// solution.
fn generate(params: &Params, rs: &mut RandomState) -> (String, String) {
    let (w, h) = (params.w, params.h);
    let area = (w * h) as usize;

    let (grid, numbers) = loop {
        let grid = make_layout(params, rs);

        let mut nd = candidates(w, h, &grid);

        // Run the solver to narrow down the possible number placements
        // (or allow any at all).
        let ret = if params.unique { rect_solver(w, h, &mut nd, None, Some(rs)) } else { 1 };

        if ret == 1 {
            // Now place the numbers according to the solver's
            // recommendations.
            let mut numbers = vec![0; area];
            for number in &nd {
                let p = number.points[rs.upto(number.points.len() as c_ulong) as usize];
                numbers[(p.y * w + p.x) as usize] = number.area;
            }
            break (grid, numbers);
        }
        // Otherwise give up and go round again.
    };

    // Store the solution in aux.
    let mut aux = String::with_capacity(2 * area);
    aux.push('S');
    for y in 0..h {
        for x in 1..w {
            aux.push(if grid[(y * w + x) as usize] != grid[(y * w + x - 1) as usize] { '1' } else { '0' });
        }
    }
    for y in 1..h {
        for x in 0..w {
            aux.push(if grid[(y * w + x) as usize] != grid[((y - 1) * w + x) as usize] { '1' } else { '0' });
        }
    }

    (encode_desc(&numbers), aux)
}

/// Which squares are in a rectangle with nothing wrong with it: no edges
/// inside it, one number, and that number its area.
fn get_correct(state: &State) -> Vec<u8> {
    let (w, h) = (state.w, state.h);
    let mut ret = vec![0xFF; (w * h) as usize];

    for x in 0..w {
        for y in 0..h {
            if ret[state.at(x, y)] != 0xFF {
                continue;
            }

            // Find a rectangle starting at this point.
            let mut rw = 1;
            while x + rw < w && state.vedge[state.at(x + rw, y)] == 0 {
                rw += 1;
            }
            let mut rh = 1;
            while y + rh < h && state.hedge[state.at(x, y + rh)] == 0 {
                rh += 1;
            }

            // We know what the dimensions of the rectangle should be if
            // it's there at all. Find out if we really have a valid
            // rectangle.
            let mut valid = true;
            // Check the horizontal edges.
            for xx in x..x + rw {
                for yy in y..=y + rh {
                    let e = !state.hrange(xx, yy) || state.hedge[state.at(xx, yy)] != 0;
                    let ec = yy == y || yy == y + rh;
                    if e != ec {
                        valid = false;
                    }
                }
            }
            // Check the vertical edges.
            for yy in y..y + rh {
                for xx in x..=x + rw {
                    let e = !state.vrange(xx, yy) || state.vedge[state.at(xx, yy)] != 0;
                    let ec = xx == x || xx == x + rw;
                    if e != ec {
                        valid = false;
                    }
                }
            }

            // If this is not a valid rectangle with no other edges inside
            // it, we just mark this square as not complete and proceed to
            // the next square.
            if !valid {
                ret[state.at(x, y)] = 0;
                continue;
            }

            // We have a rectangle. Now see what its area is, and how many
            // numbers are in it.
            let mut num = 0;
            let mut area = 0;
            for xx in x..x + rw {
                for yy in y..y + rh {
                    area += 1;
                    let n = state.grid[state.at(xx, yy)];
                    if n != 0 {
                        if num > 0 {
                            valid = false; // two numbers
                        }
                        num = n;
                    }
                }
            }
            if num != area {
                valid = false;
            }

            // Now fill in the whole rectangle based on the value of
            // `valid`.
            for xx in x..x + rw {
                for yy in y..y + rh {
                    ret[state.at(xx, yy)] = valid as u8;
                }
            }
        }
    }

    ret
}

pub struct Ui {
    // These coordinates are 2 times the obvious grid coordinates. Hence,
    // the top left of the grid is (0,0), the grid point to the right of
    // that is (2,0), the one _below that_ is (2,2) and so on. This is so
    // that we can specify a drag start point on an edge (one odd
    // coordinate) or in the middle of a square (two odd coordinates)
    // rather than always at a corner.
    //
    // -1,-1 means no drag is in progress.
    drag_start_x: i32,
    drag_start_y: i32,
    drag_end_x: i32,
    drag_end_y: i32,
    /// Set as soon as a dragging action moves the mouse pointer away from
    /// its starting point, so that even if the pointer _returns_ to its
    /// starting point the action is treated as a small drag rather than a
    /// click.
    dragged: bool,
    /// Set if we're doing an erase operation (i.e. removing edges in the
    /// centre of the rectangle without altering the outlines).
    erasing: bool,
    // The top-left and bottom-right squares in the drag box, or -1.
    x1: i32,
    y1: i32,
    x2: i32,
    y2: i32,
    // A cursor, whether it's visible, and whether it was used to start a
    // drag.
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    cur_dragging: bool,
}

impl Ui {
    fn reset(&mut self) {
        self.drag_start_x = -1;
        self.drag_start_y = -1;
        self.drag_end_x = -1;
        self.drag_end_y = -1;
        self.x1 = -1;
        self.y1 = -1;
        self.x2 = -1;
        self.y2 = -1;
        self.dragged = false;
    }
}

/// Where a click at a point (in squares) is taken to be, in half squares:
/// a corner, the middle of an edge or the middle of a square.
fn coord_round(x: f32, y: f32) -> (i32, i32) {
    let floor = |v: f32| unsafe { sys::floorf(v) };

    // Find the nearest square-centre.
    let xs = floor(x) + 0.5;
    let ys = floor(y) + 0.5;

    // And find the nearest grid vertex.
    let xv = floor(x + 0.5);
    let yv = floor(y + 0.5);

    // We measure the square distance (i.e. max(dx,dy)) from the click to
    // the nearest corner, and if it's within CORNER_TOLERANCE then we
    // return a corner click. We measure the square distance from the
    // click to the nearest centre, and if that's within CENTRE_TOLERANCE
    // we return a centre click. Failing that, we find which of the two
    // edge centres is nearer to the click and return that edge.
    let dx = (x - xv).abs();
    let dy = (y - yv).abs();
    let dist = if dx > dy { dx } else { dy };
    if dist < CORNER_TOLERANCE {
        return (2 * xv as i32, 2 * yv as i32);
    }

    let dx = (x - xs).abs();
    let dy = (y - ys).abs();
    let dist = if dx > dy { dx } else { dy };
    if dist < CENTRE_TOLERANCE {
        (1 + 2 * xs as i32, 1 + 2 * ys as i32)
    } else if dx > dy {
        // Vertical edge: x-coord of corner, y-coord of square centre.
        (2 * xv as i32, 1 + 2 * floor(ys) as i32)
    } else {
        // Horizontal edge: x-coord of square centre, y-coord of corner.
        (1 + 2 * floor(xs) as i32, 2 * yv as i32)
    }
}

/// Goes over the edges a rectangle drawn from square (x1, y1) to (x2, y2)
/// touches, telling `f` for each whether it is horizontal, where it is,
/// and whether it is on the outline. Without `outline`, only those inside
/// are given.
#[allow(clippy::too_many_arguments)]
fn rect_edges(
    state: &State,
    outline: bool,
    x1: i32,
    y1: i32,
    x2: i32,
    y2: i32,
    mut f: impl FnMut(bool, usize, bool),
) {
    for x in x1..x2 {
        for y in y1..=y2 {
            if state.hrange(x, y) {
                let on = y == y1 || y == y2;
                if !on || outline {
                    f(true, state.at(x, y), on);
                }
            }
        }
    }
    for y in y1..y2 {
        for x in x1..=x2 {
            if state.vrange(x, y) {
                let on = x == x1 || x == x2;
                if !on || outline {
                    f(false, state.at(x, y), on);
                }
            }
        }
    }
}

/// Draws a rectangle in the edges given with the value `c`: its outline
/// (if wanted) is set to `c`, and with a `c` of 1 the edges inside it are
/// cleared.
#[allow(clippy::too_many_arguments)]
fn grid_draw_rect(
    state: &State,
    hedge: &mut [u8],
    vedge: &mut [u8],
    c: u8,
    outline: bool,
    x1: i32,
    y1: i32,
    x2: i32,
    y2: i32,
) {
    rect_edges(state, outline, x1, y1, x2, y2, |horizontal, at, on| {
        let edge = if horizontal { &mut hedge[at] } else { &mut vedge[at] };
        if on {
            *edge = c;
        } else if c == 1 {
            *edge = 0;
        }
    });
}

/// Whether drawing the rectangle being dragged would change anything.
fn drag_changes(state: &State, ui: &Ui) -> bool {
    let mut changed = false;
    rect_edges(state, !ui.erasing, ui.x1, ui.y1, ui.x2, ui.y2, |horizontal, at, on| {
        let edge = if horizontal { state.hedge[at] } else { state.vedge[at] };
        changed |= edge != on as u8;
    });
    changed
}

pub struct DrawState {
    started: bool,
    w: i32,
    h: i32,
    tilesize: i32,
    visible: Vec<u32>,
}

impl DrawState {
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + BORDER
    }

    fn fromcoord(&self, x: f32) -> f32 {
        (x - BORDER as f32) / self.tilesize as f32
    }
}

/// The colour of an edge: one in place, one being drawn, one being
/// rubbed out.
fn colour(k: u8) -> i32 {
    match k {
        1 => COL_LINE,
        2 => COL_DRAG,
        _ => COL_DRAGERASE,
    }
}

#[allow(clippy::too_many_arguments)]
fn draw_tile(
    dr: &mut Drawing,
    ds: &DrawState,
    state: &State,
    x: i32,
    y: i32,
    hedge: &[u8],
    vedge: &[u8],
    corners: &[u8],
    bgflags: u32,
) {
    let (cx, cy) = (ds.coord(x), ds.coord(y));
    let ts = ds.tilesize;

    dr.rect(cx, cy, ts + 1, ts + 1, COL_GRID);
    dr.rect(
        cx + 1,
        cy + 1,
        ts - 1,
        ts - 1,
        if bgflags & CURSOR != 0 {
            COL_CURSOR
        } else if bgflags & CORRECT != 0 {
            COL_CORRECT
        } else {
            COL_BACKGROUND
        },
    );

    let n = state.grid[state.at(x, y)];
    if n != 0 {
        dr.text(
            cx + ts / 2,
            cy + ts / 2,
            ffi::FONT_VARIABLE,
            ts / 2,
            ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
            COL_TEXT,
            &format!("{n}"),
        );
    }

    // Draw edges. (The edge of the grid counts as one.)
    let h = |x, y| if state.hrange(x, y) { hedge[state.at(x, y)] } else { 1 };
    let v = |x, y| if state.vrange(x, y) { vedge[state.at(x, y)] } else { 1 };
    if h(x, y) != 0 {
        dr.rect(cx, cy, ts + 1, 2, colour(h(x, y)));
    }
    if h(x, y + 1) != 0 {
        dr.rect(cx, cy + ts - 1, ts + 1, 2, colour(h(x, y + 1)));
    }
    if v(x, y) != 0 {
        dr.rect(cx, cy, 2, ts + 1, colour(v(x, y)));
    }
    if v(x + 1, y) != 0 {
        dr.rect(cx + ts - 1, cy, 2, ts + 1, colour(v(x + 1, y)));
    }

    // Draw corners.
    let corner = |x, y| if x < state.w && y < state.h { corners[state.at(x, y)] } else { 0 };
    if corner(x, y) != 0 {
        dr.rect(cx, cy, 2, 2, colour(corner(x, y)));
    }
    if corner(x + 1, y) != 0 {
        dr.rect(cx + ts - 1, cy, 2, 2, colour(corner(x + 1, y)));
    }
    if corner(x, y + 1) != 0 {
        dr.rect(cx, cy + ts - 1, 2, 2, colour(corner(x, y + 1)));
    }
    if corner(x + 1, y + 1) != 0 {
        dr.rect(cx + ts - 1, cy + ts - 1, 2, 2, colour(corner(x + 1, y + 1)));
    }

    dr.update(cx, cy, ts + 1, ts + 1);
}

fn is_cursor_select(button: i32) -> bool {
    button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2
}

pub struct Rectangles;

impl Game for Rectangles {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Rectangles";
    const WINHELP_TOPIC: &'static CStr = c"games.rectangles";
    const HTMLHELP_TOPIC: &'static CStr = c"rect";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        Params { w: 7, h: 7, expandfactor: 0.0, unique: true }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let &size = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{size}x{size}"), Params { w: size, h: size, expandfactor: 0.0, unique: true }))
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
        if let Some(rest) = p.strip_prefix(b"e") {
            p = rest;
            params.expandfactor = strtod(p) as f32;
            let n = p.iter().take_while(|&&c| c == b'.' || c.is_ascii_digit()).count();
            p = &p[n..];
        }
        if p.first() == Some(&b'a') {
            params.unique = false;
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.w, params.h);
        if full && params.expandfactor != 0.0 {
            ret.push('e');
            ret.push_str(&format_g(params.expandfactor as f64));
        }
        if full && !params.unique {
            ret.push('a');
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let item = |name, value: String| ConfigItem::String { name, kw: None, value };
        vec![
            item(c"Width", format!("{}", params.w)),
            item(c"Height", format!("{}", params.h)),
            item(c"Expansion factor", format_g(params.expandfactor as f64)),
            ConfigItem::Boolean { name: c"Ensure unique solution", kw: None, value: params.unique },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            expandfactor: strtod(cfg.string(2)) as f32,
            unique: cfg.boolean(3),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w <= 0 || params.h <= 0 {
            return Some(c"Width and height must both be greater than zero");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.w * params.h < 2 {
            return Some(c"Grid area must be greater than one");
        }
        if params.expandfactor < 0.0 {
            return Some(c"Expansion factor may not be negative");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (desc, aux) = generate(params, rs);
        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let area = params.w as i64 * params.h as i64;
        let mut squares = 0i64;

        let mut p = desc;
        while let Some((&n, rest)) = p.split_first() {
            p = rest;
            if n.is_ascii_lowercase() {
                squares += (n - b'a' + 1) as i64;
            } else if n == b'_' {
                // do nothing
            } else if n > b'0' && n <= b'9' {
                squares += 1;
                p = &p[digits(p)..];
            } else {
                return Some(c"Invalid character in game description");
            }
        }

        if squares < area {
            return Some(c"Not enough data to fill grid");
        }
        if squares > area {
            return Some(c"Too much data to fit in grid");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let area = (params.w * params.h) as usize;
        let mut grid = Vec::with_capacity(area);

        let mut p = desc;
        while let Some((&n, rest)) = p.split_first() {
            if n.is_ascii_lowercase() {
                let run = (n - b'a' + 1) as usize;
                assert!(grid.len() + run <= area);
                grid.resize(grid.len() + run, 0);
                p = rest;
            } else if n == b'_' {
                p = rest;
            } else if n > b'0' && n <= b'9' {
                assert!(grid.len() < area);
                grid.push(atoi(p));
                p = &p[digits(p)..];
            } else {
                unreachable!("We can't get here");
            }
        }
        assert!(grid.len() == area);

        let mut state = State {
            w: params.w,
            h: params.h,
            grid: grid.into(),
            vedge: vec![0; area],
            hedge: vec![0; area],
            completed: false,
            cheated: false,
            correct: Vec::new(),
        };
        state.correct = get_correct(&state);
        state
    }

    fn solve(state: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            return Ok(aux.iter().map(|&c| c as char).collect());
        }

        // Attempt the in-built solver, with each number's (very short)
        // candidate position list.
        let (w, h) = (state.w, state.h);
        let mut nd = Vec::new();
        for (i, &n) in state.grid.iter().enumerate() {
            if n != 0 {
                nd.push(NumberData { area: n, points: vec![Point { x: i as i32 % w, y: i as i32 / w }] });
            }
        }

        let mut vedge = vec![0u8; (w * h) as usize];
        let mut hedge = vec![0u8; (w * h) as usize];
        rect_solver(w, h, &mut nd, Some((&mut hedge, &mut vedge)), None);

        let mut ret = String::with_capacity(2 * (w * h) as usize);
        ret.push('S');
        for y in 0..h {
            for x in 1..w {
                ret.push(if vedge[(y * w + x) as usize] != 0 { '1' } else { '0' });
            }
        }
        for y in 1..h {
            for x in 0..w {
                ret.push(if hedge[(y * w + x) as usize] != 0 { '1' } else { '0' });
            }
        }
        Ok(ret)
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w, state.h);

        // The number of spaces required to display a number: at least
        // two, because one looks a bit silly.
        let col = state.grid.iter().map(|n| format!("{n}").len()).max().unwrap_or(0).max(2);

        let hedge = |x: i32, y: i32| state.hrange(x, y) && state.hedge[state.at(x, y)] != 0;
        let vedge = |x: i32, y: i32| state.vrange(x, y) && state.vedge[state.at(x, y)] != 0;

        let mut ret = String::with_capacity(((2 * h + 1) as usize) * (w as usize * (col + 1) + 2));
        for y in 0..=2 * h {
            for x in 0..=2 * w {
                if x & y & 1 != 0 {
                    // Display a number.
                    let v = state.grid[state.at(x / 2, y / 2)];
                    if v != 0 {
                        ret.push_str(&format!("{v:col$}"));
                    } else {
                        ret.push_str(&format!("{:col$}", ""));
                    }
                } else if x & 1 != 0 {
                    // Display a horizontal edge or nothing.
                    let edge = y == 0 || y == 2 * h || hedge(x / 2, y / 2);
                    for _ in 0..col {
                        ret.push(if edge { '-' } else { ' ' });
                    }
                } else if y & 1 != 0 {
                    // Display a vertical edge or nothing.
                    let edge = x == 0 || x == 2 * w || vedge(x / 2, y / 2);
                    ret.push(if edge { '|' } else { ' ' });
                } else {
                    // Display a corner, or a vertical edge, or a
                    // horizontal edge, or nothing.
                    let top_or_bottom = y == 0 || y == 2 * h;
                    let left_or_right = x == 0 || x == 2 * w;
                    let hl = top_or_bottom || hedge((x - 1) / 2, y / 2);
                    let hr = top_or_bottom || hedge((x + 1) / 2, y / 2);
                    let vu = left_or_right || vedge(x / 2, (y - 1) / 2);
                    let vd = left_or_right || vedge(x / 2, (y + 1) / 2);
                    ret.push(if !hl && !hr && !vu && !vd {
                        ' '
                    } else if hl && hr && !vu && !vd {
                        '-'
                    } else if !hl && !hr && vu && vd {
                        '|'
                    } else {
                        '+'
                    });
                }
            }
            ret.push('\n');
        }
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let mut ui = Ui {
            drag_start_x: 0,
            drag_start_y: 0,
            drag_end_x: 0,
            drag_end_y: 0,
            dragged: false,
            erasing: false,
            x1: 0,
            y1: 0,
            x2: 0,
            y2: 0,
            cur_x: 0,
            cur_y: 0,
            cur_visible: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
            cur_dragging: false,
        };
        ui.reset();
        ui
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        // A drag begun with the keyboard ends when the cursor is hidden.
        // (In the C as it came it did not, and the next press of Enter or
        // Backspace failed an assertion.)
        if !visible && ui.cur_dragging {
            ui.reset();
            ui.cur_dragging = false;
        }
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if is_cursor_select(button) && ui.cur_visible && !(ui.drag_start_x >= 0 && !ui.cur_dragging) {
            if ui.cur_dragging {
                if !ui.dragged {
                    return c"Cancel";
                }
                if (button == ffi::CURSOR_SELECT2) == ui.erasing {
                    return c"Done";
                }
                return c"Cancel";
            }
            return if button == ffi::CURSOR_SELECT { c"Mark" } else { c"Erase" };
        }
        c""
    }

    fn interpret_move(
        from: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let ds = ds.expect("a drawstate");
        let (mut startdrag, mut enddrag, mut active, mut erasing) = (false, false, false, false);
        let in_grid = |xc: i32, yc: i32| xc >= 0 && xc <= 2 * from.w && yc >= 0 && yc <= 2 * from.h;

        let button = button & !ffi::MOD_MASK;

        let (mut xc, mut yc) = coord_round(ds.fromcoord(x as f32), ds.fromcoord(y as f32));

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            if ui.drag_start_x >= 0 && ui.cur_dragging {
                ui.reset(); // cancel keyboard dragging
            }
            startdrag = true;
            ui.cur_visible = false;
            ui.cur_dragging = false;
            active = true;
            erasing = button == ffi::RIGHT_BUTTON;
        } else if button == ffi::LEFT_RELEASE || button == ffi::RIGHT_RELEASE {
            if ui.cur_visible {
                ui.cur_visible = false;
                active = true;
            }
            if ui.cur_dragging {
                // A drag begun with the keyboard while the mouse was held
                // down outside the grid. (The C asserts there is none;
                // this ends it.)
                ui.reset();
                ui.cur_dragging = false;
                return Move::UiUpdate;
            }
            enddrag = true;
            erasing = button == ffi::RIGHT_RELEASE;
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let ret = move_cursor(
                button,
                &mut ui.cur_x,
                &mut ui.cur_y,
                from.w,
                from.h,
                false,
                Some(&mut ui.cur_visible),
            );
            active = true;
            if !ui.cur_dragging || ret != Move::UiUpdate {
                return ret;
            }
            (xc, yc) = coord_round(ui.cur_x as f32 + 0.5, ui.cur_y as f32 + 0.5);
        } else if is_cursor_select(button) {
            if ui.drag_start_x >= 0 && !ui.cur_dragging {
                // If a mouse drag is in progress, ignore attempts to
                // start a keyboard one.
                return Move::Unused;
            }
            if !ui.cur_visible {
                assert!(!ui.cur_dragging);
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            (xc, yc) = coord_round(ui.cur_x as f32 + 0.5, ui.cur_y as f32 + 0.5);
            erasing = button == ffi::CURSOR_SELECT2;
            if ui.cur_dragging {
                ui.cur_dragging = false;
                enddrag = true;
            } else {
                ui.cur_dragging = true;
                startdrag = true;
            }
            active = true;
        } else if button == 8 || button == 27 {
            if !ui.cur_dragging {
                ui.cur_visible = false;
            } else {
                assert!(ui.cur_visible);
                ui.reset(); // cancel keyboard dragging
                ui.cur_dragging = false;
            }
            return Move::UiUpdate;
        } else if button != ffi::LEFT_DRAG && button != ffi::RIGHT_DRAG {
            return Move::Unused;
        }

        if startdrag && in_grid(xc, yc) {
            ui.drag_start_x = xc;
            ui.drag_start_y = yc;
            ui.drag_end_x = -1;
            ui.drag_end_y = -1;
            ui.dragged = false;
            ui.erasing = erasing;
            active = true;
        }

        if ui.drag_start_x >= 0 && (xc != ui.drag_end_x || yc != ui.drag_end_y) {
            if ui.drag_end_x != -1 && ui.drag_end_y != -1 {
                ui.dragged = true;
            }
            ui.drag_end_x = xc;
            ui.drag_end_y = yc;
            active = true;

            if in_grid(xc, yc) {
                ui.x1 = ui.drag_start_x.min(ui.drag_end_x) / 2; // rounds down
                ui.x2 = (ui.drag_start_x.max(ui.drag_end_x) + 1) / 2; // rounds up
                ui.y1 = ui.drag_start_y.min(ui.drag_end_y) / 2; // rounds down
                ui.y2 = (ui.drag_start_y.max(ui.drag_end_y) + 1) / 2; // rounds up
            } else {
                ui.x1 = -1;
                ui.y1 = -1;
                ui.x2 = -1;
                ui.y2 = -1;
            }
        }

        let mut ret = None;

        if enddrag && ui.drag_start_x >= 0 {
            if in_grid(xc, yc) && erasing == ui.erasing {
                if ui.dragged {
                    if drag_changes(from, ui) {
                        ret = Some(format!(
                            "{}{},{},{},{}",
                            if ui.erasing { 'E' } else { 'R' },
                            ui.x1,
                            ui.y1,
                            ui.x2 - ui.x1,
                            ui.y2 - ui.y1
                        ));
                    }
                } else {
                    if (xc & 1) != 0 && (yc & 1) == 0 && from.hrange(xc / 2, yc / 2) {
                        ret = Some(format!("H{},{}", xc / 2, yc / 2));
                    }
                    if (yc & 1) != 0 && (xc & 1) == 0 && from.vrange(xc / 2, yc / 2) {
                        ret = Some(format!("V{},{}", xc / 2, yc / 2));
                    }
                }
            }

            ui.reset();
            active = true;
        }

        match ret {
            Some(mv) => Move::Make(mv), // a move has been made
            None if active => Move::UiUpdate,
            None => Move::Unused,
        }
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let (&mode, rest) = mv.split_first()?;
        let (w, h) = (from.w, from.h);

        if mode == b'S' {
            let mut ret = from.clone();
            ret.cheated = true;

            // (Where the string runs out, the rest are no edge.)
            let mut bits = rest.iter().map(|&c| c == b'1');
            for y in 0..h {
                for x in 1..w {
                    ret.vedge[(y * w + x) as usize] = bits.next().unwrap_or(false) as u8;
                }
            }
            for y in 1..h {
                for x in 0..w {
                    ret.hedge[(y * w + x) as usize] = bits.next().unwrap_or(false) as u8;
                }
            }

            ret.correct = get_correct(&ret);
            return Some(ret);
        }

        let mut ret;
        if mode == b'R' || mode == b'E' {
            let (x1, y1, rw, rh) = scan_rect(rest)?;
            if !(x1 >= 0
                && rw >= 0
                && x1.checked_add(rw)? <= w
                && y1 >= 0
                && rh >= 0
                && y1.checked_add(rh)? <= h)
            {
                return None;
            }
            ret = from.clone();
            let State { hedge, vedge, .. } = &mut ret;
            grid_draw_rect(from, hedge, vedge, 1, mode == b'R', x1, y1, x1 + rw, y1 + rh);
        } else if mode == b'H' || mode == b'V' {
            let (x1, s) = scan_int(rest)?;
            let (y1, _) = scan_int(s.strip_prefix(b",")?)?;
            if mode == b'H' {
                if !from.hrange(x1, y1) {
                    return None;
                }
                ret = from.clone();
                ret.hedge[from.at(x1, y1)] ^= 1;
            } else {
                if !from.vrange(x1, y1) {
                    return None;
                }
                ret = from.clone();
                ret.vedge[from.at(x1, y1)] ^= 1;
            }
        } else {
            return None; // can't parse move string
        }

        ret.correct = get_correct(&ret);

        // We've made a real change to the grid. Check to see if the game
        // has been completed.
        if !ret.completed && ret.correct.iter().all(|&c| c != 0) {
            ret.completed = true;
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (params.w * tilesize + 2 * BORDER + 1, params.h * tilesize + 2 * BORDER + 1)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let background = fe.default_colour();
        let mut set = |c: i32, rgb: [f32; 3]| ret[c as usize * 3..c as usize * 3 + 3].copy_from_slice(&rgb);

        set(COL_BACKGROUND, background);
        set(COL_GRID, background.map(|v| 0.5 * v));
        set(COL_DRAG, [1.0, 0.0, 0.0]);
        set(COL_DRAGERASE, [0.2, 0.2, 1.0]);
        set(COL_CORRECT, background.map(|v| 0.75 * v));
        set(COL_LINE, [0.0, 0.0, 0.0]);
        set(COL_TEXT, [0.0, 0.0, 0.0]);
        set(COL_CURSOR, [1.0, 0.5, 0.5]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            started: false,
            w: state.w,
            h: state.h,
            tilesize: 0, // not decided yet
            visible: vec![0xFFFF; (state.w * state.h) as usize],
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
        let ts = ds.tilesize;

        // The edges with the rectangle being dragged drawn over them.
        let dragged;
        let (hedge, vedge): (&[u8], &[u8]) = if ui.dragged {
            let (mut hedge, mut vedge) = (state.hedge.clone(), state.vedge.clone());
            let c = if ui.erasing { 3 } else { 2 };
            grid_draw_rect(state, &mut hedge, &mut vedge, c, true, ui.x1, ui.y1, ui.x2, ui.y2);
            dragged = (hedge, vedge);
            (&dragged.0, &dragged.1)
        } else {
            (&state.hedge, &state.vedge)
        };

        // What is drawn where edges meet: the strongest of them.
        let mut corners = vec![0u8; (w * h) as usize];
        for x in 0..w {
            for y in 0..h {
                if x > 0 {
                    let e = vedge[state.at(x, y)];
                    corners[state.at(x, y)] = corners[state.at(x, y)].max(e);
                    if y + 1 < h {
                        corners[state.at(x, y + 1)] = corners[state.at(x, y + 1)].max(e);
                    }
                }
                if y > 0 {
                    let e = hedge[state.at(x, y)];
                    corners[state.at(x, y)] = corners[state.at(x, y)].max(e);
                    if x + 1 < w {
                        corners[state.at(x + 1, y)] = corners[state.at(x + 1, y)].max(e);
                    }
                }
            }
        }

        if !ds.started {
            dr.rect(ds.coord(0) - 1, ds.coord(0) - 1, ds.w * ts + 3, ds.h * ts + 3, COL_LINE);
            ds.started = true;
            dr.update(0, 0, w * ts + 2 * BORDER + 1, h * ts + 2 * BORDER + 1);
        }

        for x in 0..w {
            for y in 0..h {
                let mut c = 0u32;

                if state.hrange(x, y) {
                    c |= hedge[state.at(x, y)] as u32;
                }
                if state.hrange(x, y + 1) {
                    c |= (hedge[state.at(x, y + 1)] as u32) << 2;
                }
                if state.vrange(x, y) {
                    c |= (vedge[state.at(x, y)] as u32) << 4;
                }
                if state.vrange(x + 1, y) {
                    c |= (vedge[state.at(x + 1, y)] as u32) << 6;
                }
                c |= (corners[state.at(x, y)] as u32) << 8;
                if x + 1 < w {
                    c |= (corners[state.at(x + 1, y)] as u32) << 10;
                }
                if y + 1 < h {
                    c |= (corners[state.at(x, y + 1)] as u32) << 12;
                }
                if x + 1 < w && y + 1 < h {
                    c |= (corners[state.at(x + 1, y + 1)] as u32) << 14;
                }
                if state.correct[state.at(x, y)] != 0 && flash_time == 0.0 {
                    c |= CORRECT;
                }
                if ui.cur_visible && ui.cur_x == x && ui.cur_y == y {
                    c |= CURSOR;
                }

                if ds.visible[state.at(x, y)] != c {
                    draw_tile(dr, ds, state, x, y, hedge, vedge, &corners, c & (CORRECT | CURSOR));
                    ds.visible[state.at(x, y)] = c;
                }
            }
        }

        let mut buf = String::new();
        if ui.dragged && ui.x1 >= 0 && ui.y1 >= 0 && ui.x2 >= 0 && ui.y2 >= 0 {
            buf = format!("{}x{} ", ui.x2 - ui.x1, ui.y2 - ui.y1);
        }
        if state.cheated {
            buf.push_str("Auto-solved.");
        } else if state.completed {
            buf.push_str("COMPLETED!");
        }
        dr.status_bar(&buf);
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
        ui.cur_visible.then(|| (ds.coord(ui.cur_x), ds.coord(ui.cur_y), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

/// `sscanf(mv, "%d,%d,%d,%d")`, if all four numbers are there.
fn scan_rect(s: &[u8]) -> Option<(i32, i32, i32, i32)> {
    let (x, s) = scan_int(s)?;
    let (y, s) = scan_int(s.strip_prefix(b",")?)?;
    let (w, s) = scan_int(s.strip_prefix(b",")?)?;
    let (h, _) = scan_int(s.strip_prefix(b",")?)?;
    Some((x, y, w, h))
}

crate::export_game!(rect, Rectangles);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): every rectangle is
// a parcel. Each is tied up in turn with a ribbon and a bow.

use crate::celebrate as party;

/// Each rectangle of the finished game: its top left square and size.
fn scene_parcels(state: &State) -> Vec<(i32, i32, i32, i32)> {
    let mut parcels = Vec::new();
    for y in 0..state.h {
        for x in 0..state.w {
            let left = !state.vrange(x, y) || state.vedge[state.at(x, y)] != 0;
            let top = !state.hrange(x, y) || state.hedge[state.at(x, y)] != 0;
            if !(left && top) {
                continue;
            }
            let (mut rw, mut rh) = (1, 1);
            while x + rw < state.w && state.vedge[state.at(x + rw, y)] == 0 {
                rw += 1;
            }
            while y + rh < state.h && state.hedge[state.at(x, y + rh)] == 0 {
                rh += 1;
            }
            parcels.push((x, y, rw, rh));
        }
    }
    parcels
}

const SCENE_WRAPPING: f32 = 2.2;

fn scene_length(_state: &State) -> f32 {
    SCENE_WRAPPING + 1.0
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    if ts < 6.0 {
        return;
    }
    let parcels = scene_parcels(state);
    let count = parcels.len().max(1) as f32;
    const RIBBONS: [i32; 5] = [party::RED, party::BLUE, party::PURPLE, party::GREEN, party::ORANGE];
    let thick = (ts / 6.0).max(2.0);
    for (k, &(x, y, rw, rh)) in parcels.iter().enumerate() {
        let at = SCENE_WRAPPING * k as f32 / count;
        if t < at {
            continue;
        }
        let colour = RIBBONS[(x as usize * 3 + y as usize * 5 + k) % RIBBONS.len()];
        let (left, top) = (ds.coord(x) as f32, ds.coord(y) as f32);
        let (w, h) = (rw as f32 * ts, rh as f32 * ts);
        // The ribbons go round a third of the way in, clear of the
        // number where they can be, and cross under the bow.
        let (cx, cy) = (left + (w * 0.3).max(ts * 0.3), top + (h * 0.3).max(ts * 0.3));
        let pull = party::ease_out(party::phase(t, at, at + 0.3));
        dr.thick_line(thick, left + 1.0, cy, left + 1.0 + (w - 2.0) * pull, cy, colour);
        dr.thick_line(thick, cx, top + 1.0, cx, top + 1.0 + (h - 2.0) * pull, colour);
        // The bow pops out once the ribbons are tight.
        let tie = party::ease_out(party::phase(t, at + 0.25, at + 0.45));
        if tie > 0.0 {
            let big = ts * 0.42 * (tie + 0.25 * party::sin(party::TURN * 0.5 * tie));
            for side in [-1.0f32, 1.0] {
                let ear = [(0.0, 0.0), (side * 0.9, -0.5), (side * 1.0, 0.0), (side * 0.9, 0.5)];
                party::shape(dr, cx, cy, big, 0.0, &ear, colour, party::BLACK);
                let tail = [(0.0, 0.0), (side * 0.25, 1.0), (side * 0.6, 0.85)];
                party::shape(dr, cx, cy, big, 0.0, &tail, colour, party::BLACK);
            }
            dr.circle(cx as i32, cy as i32, (big * 0.28).max(1.0) as i32, party::GOLD, party::BLACK);
        }
    }
    // Done up: a sprinkle over the lot.
    let (bw, bh) = (state.w as f32 * ts, state.h as f32 * ts);
    party::confetti(dr, BORDER as f32, BORDER as f32, bw, bh, t - SCENE_WRAPPING, 0.4, 1.0, 60, 4);
    dr.update(0, 0, state.w * ds.tilesize + 2 * BORDER + 1, state.h * ds.tilesize + 2 * BORDER + 1);
}

pub static SCENE: party::Scene = crate::scene!(c"Rectangles", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_rect: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_rect) }
    }

    const KEYS: &str = "\u{8}\u{1b}";

    fn params(text: &str) -> Params {
        let mut p = Rectangles::default_params();
        Rectangles::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Rectangles::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Rectangles::new_desc(&p, &mut rs, false);
        assert_eq!(Rectangles::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
        let text = |state: &State| (Rectangles::text_format(state), Rectangles::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Rectangles::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(text(&state));
        }
        Ok(out)
    }

    /// What the C's Solve says of a description written by hand.
    fn c_solve(p: &str, desc: &str) -> String {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut err: *const c_char = core::ptr::null();
            let mv = g.solve.unwrap()(state, state, core::ptr::null(), &mut err);
            assert!(!mv.is_null());
            let out = CStr::from_ptr(mv).to_str().unwrap().into();
            free(mv as *mut c_void);
            g.free_game.unwrap()(state);
            out
        })
    }

    fn rust_solve(p: &str, desc: &str) -> String {
        let state = game(p, desc);
        Rectangles::solve(&state, &state, None).unwrap()
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Rectangles::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Rectangles::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Rectangles::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, size) in PRESETS.iter().enumerate() {
            let p = format!("{size}x{size}");
            for seed in 0..3 {
                compare(c(), &rect, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("1x2", 3),
            ("2x1", 3),
            ("2x2", 6),
            ("1x7", 4),
            ("7x1", 4),
            ("3x3", 6),
            ("2x5", 6),
            ("5x2a", 6),
            ("4x4", 6),
            ("5x5", 6),
            ("6x4", 6),
            ("3x9", 6),
            ("7x7", 6),
            ("7x7a", 4),
            ("7x7e0.5", 6),
            ("9x7e1", 6),
            ("8x10e2.5a", 4),
            ("10x10e9", 4),
            ("1x6e0.5", 4),
            ("6x1e3", 4),
            ("9x9", 4),
            ("12x8", 4),
            ("15x15", 3),
            ("19x19", 2),
            ("20x15e0.3", 2),
            ("25x25", 2),
            ("30x20e0.7", 1),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["1x2", "2x1", "2x2", "1x6", "5x1e1", "3x3", "4x6a", "6x4e0.5", "10x8", "8x12e1.5a", "17x17"]
        {
            for seed in 0..3 {
                compare(c(), &rect, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn params_match_c() {
        for text in
            ["7x7", "9", "5x8e0.25a", "5x8a", "3x4e1.5", "6x6e.5", "4e2x9", "7x7e1e2a", "12x3ae1", "0x0", ""]
        {
            let p = params(text);
            for full in [false, true] {
                let c_text: String = with_c_params(text, |cp| unsafe {
                    let t = c().0.encode_params.unwrap()(cp, full);
                    let out = CStr::from_ptr(t).to_str().unwrap().into();
                    free(t as *mut c_void);
                    out
                });
                assert_eq!(Rectangles::encode_params(&p, full), c_text, "{text} {full}");
            }
        }
        assert_eq!(params("5x8e0.25a"), Params { w: 5, h: 8, expandfactor: 0.25, unique: false });
        assert_eq!(Rectangles::fetch_preset(4).unwrap().0, "15x15");
        assert!(Rectangles::fetch_preset(5).is_none() && Rectangles::fetch_preset(-1).is_none());
        assert_eq!(Rectangles::configure(&params("5x8e0.25a")).len(), 4);
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "7x7",
            "0x5",
            "5x0",
            "-3x4",
            "1x1",
            "1x2",
            "2x1",
            "7x7e-1",
            "7x7e0",
            "7x7e100",
            "50000x50000",
            "46341x46341",
        ] {
            for full in [false, true] {
                let ours = Rectangles::validate_params(&params(p), full).map(|e| e.to_str().unwrap().into());
                assert_eq!(ours, c_validate_params(p, full), "{p}");
            }
        }
        // (Read from the text of a game, a factor cannot be negative: the
        // sign is not taken. From the dialog box it can.)
        let negative = Params { expandfactor: -0.5, ..params("7x7") };
        assert_eq!(
            Rectangles::validate_params(&negative, true),
            Some(c"Expansion factor may not be negative")
        );
    }

    #[test]
    fn validate_desc_matches_c() {
        let (good, _) = rust_desc("5x4", "v");
        let mut cases: Vec<(&str, String)> = vec![
            ("5x4", good.clone()),
            ("5x4", String::new()),
            ("5x4", "t".into()),
            ("5x4", "s".into()),
            ("5x4", "u".into()),
            ("5x4", "zz".into()),
            ("5x4", "20s".into()),
            ("5x4", "s20".into()),
            ("5x4", "j20_i".into()),
            ("5x4", "__t__".into()),
            ("5x4", "a_2_3b4c5_6_7_8d9_10_11".into()),
            ("5x4", "2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2".into()),
            ("5x4", "2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2_2".into()),
            ("5x4", "r0a".into()),
            ("5x4", "r05".into()),
            ("5x4", "sA".into()),
            ("5x4", "s-1".into()),
            ("5x4", "s 1".into()),
            ("5x4", "999999999s".into()),
            ("1x2", "2a".into()),
            ("1x2", "a2".into()),
            ("1x2", "1_1".into()),
            ("1x2", "11".into()),
        ];
        cases.push(("5x4", format!("{good}a")));
        cases.push(("4x5", good.clone()));
        cases.push(("5x5", good));
        for (p, desc) in cases {
            let ours =
                Rectangles::validate_desc(&params(p), desc.as_bytes()).map(|e| e.to_str().unwrap().into());
            assert_eq!(ours, c_validate_desc(p, desc.as_bytes()), "{p} {desc}");
        }
    }

    /// The solver as the C has it, going over everything on every pass.
    /// Returns the places left for each rectangle.
    fn slow_solver(
        w: i32,
        h: i32,
        numbers: &mut [NumberData],
        mut rs: Option<&mut RandomState>,
    ) -> Vec<Vec<Rect>> {
        let n = numbers.len();
        let at = |i: usize, x: i32, y: i32| ((i as i32 * h + y) * w + x) as usize;

        let mut places: Vec<Vec<Rect>> = Vec::new();
        for number in numbers.iter() {
            let (mut minx, mut miny, mut maxx, mut maxy) = (w, h, -1, -1);
            for p in &number.points {
                minx = minx.min(p.x);
                miny = miny.min(p.y);
                maxx = maxx.max(p.x);
                maxy = maxy.max(p.y);
            }
            let mut list = Vec::new();
            let mut rw = 1;
            while rw <= number.area && rw <= w {
                if number.area % rw == 0 && number.area / rw <= h {
                    let rh = number.area / rw;
                    for y in miny - rh + 1..=maxy {
                        if y < 0 || y + rh > h {
                            continue;
                        }
                        for x in minx - rw + 1..=maxx {
                            if x < 0 || x + rw > w {
                                continue;
                            }
                            let r = Rect { x, y, w: rw, h: rh };
                            if number.points.iter().any(|p| r.contains(p.x, p.y)) {
                                list.push(r);
                            }
                        }
                    }
                }
                rw += 1;
            }
            places.push(list);
        }

        let mut overlaps = vec![0i32; n * (w * h) as usize];
        for (i, list) in places.iter().enumerate() {
            for r in list {
                for y in r.y..r.y + r.h {
                    for x in r.x..r.x + r.w {
                        overlaps[at(i, x, y)] += 1;
                    }
                }
            }
        }

        let mut rectbyplace = vec![-1i32; (w * h) as usize];
        for (i, number) in numbers.iter().enumerate() {
            for p in &number.points {
                rectbyplace[(p.y * w + p.x) as usize] = i as i32;
            }
        }

        fn remove(
            places: &mut [Vec<Rect>],
            overlaps: &mut [i32],
            at: &dyn Fn(usize, i32, i32) -> usize,
            i: usize,
            j: usize,
        ) {
            let r = places[i][j];
            for y in r.y..r.y + r.h {
                for x in r.x..r.x + r.w {
                    assert!(overlaps[at(i, x, y)] != 0);
                    if overlaps[at(i, x, y)] > 0 {
                        overlaps[at(i, x, y)] -= 1;
                    }
                }
            }
            let last = places[i].len() - 1;
            places[i].swap(j, last);
            places[i].pop();
        }

        let mut workspace = vec![0usize; n];
        'deduction: loop {
            let mut done_something = false;

            for i in 0..n {
                if numbers[i].points.len() == 1 {
                    let p = numbers[i].points[0];
                    if overlaps[at(i, p.x, p.y)] >= -1 {
                        if overlaps[at(i, p.x, p.y)] <= 0 {
                            break 'deduction;
                        }
                        for j in 0..n {
                            overlaps[at(j, p.x, p.y)] = -1;
                        }
                        overlaps[at(i, p.x, p.y)] = -2;
                    }
                }
            }

            for i in 0..n {
                let (mut minx, mut miny, mut maxx, mut maxy) = (0, 0, w, h);
                for r in &places[i] {
                    minx = minx.max(r.x);
                    miny = miny.max(r.y);
                    maxx = maxx.min(r.x + r.w);
                    maxy = maxy.min(r.y + r.h);
                }
                for yy in miny..maxy {
                    for xx in minx..maxx {
                        if overlaps[at(i, xx, yy)] >= -1 {
                            if overlaps[at(i, xx, yy)] <= 0 {
                                break 'deduction;
                            }
                            for j in 0..n {
                                overlaps[at(j, xx, yy)] = -1;
                            }
                            overlaps[at(i, xx, yy)] = -2;
                        }
                    }
                }
            }

            for i in 0..n {
                let mut j = 0;
                while j < places[i].len() {
                    let r = places[i][j];
                    let mut del = false;
                    workspace.fill(0);
                    for y in r.y..r.y + r.h {
                        for x in r.x..r.x + r.w {
                            if overlaps[at(i, x, y)] == -1 {
                                del = true;
                            }
                            if rectbyplace[(y * w + x) as usize] != -1 {
                                workspace[rectbyplace[(y * w + x) as usize] as usize] += 1;
                            }
                        }
                    }
                    if !del {
                        del = (0..n).any(|k| k != i && workspace[k] == numbers[k].points.len());
                        if !del && workspace[i] == 0 {
                            del = true;
                        }
                    }
                    if del {
                        remove(&mut places, &mut overlaps, &at, i, j);
                        done_something = true;
                    } else {
                        j += 1;
                    }
                }
            }

            // (With no rectangles the C reads past the end of an empty
            // array here.)
            for y in 0..h {
                for x in 0..w {
                    if n == 0 || overlaps[at(0, x, y)] < 0 {
                        continue;
                    }
                    let having: Vec<usize> = (0..n).filter(|&i| overlaps[at(i, x, y)] > 0).collect();
                    if having.len() == 1 {
                        let index = having[0];
                        let mut j = 0;
                        while j < places[index].len() {
                            if places[index][j].contains(x, y) {
                                j += 1;
                            } else {
                                remove(&mut places, &mut overlaps, &at, index, j);
                                done_something = true;
                            }
                        }
                    }
                }
            }

            if done_something {
                continue;
            }

            if let Some(rs) = rs.as_deref_mut() {
                let mut rpns = Vec::new();
                for i in 0..n {
                    for (j, r) in places[i].iter().enumerate() {
                        for y in r.y..r.y + r.h {
                            for x in r.x..r.x + r.w {
                                let k = rectbyplace[(y * w + x) as usize];
                                if k >= 0 && k != i as i32 {
                                    rpns.push((i, j, k as usize));
                                }
                            }
                        }
                    }
                }
                if !rpns.is_empty() {
                    let (i, j, k) = rpns[rs.upto(rpns.len() as c_ulong) as usize];
                    let r = places[i][j];
                    let mut m = 0;
                    while m < numbers[k].points.len() {
                        let p = numbers[k].points[m];
                        if r.contains(p.x, p.y) {
                            m += 1;
                        } else {
                            rectbyplace[(p.y * w + p.x) as usize] = -1;
                            let last = numbers[k].points.len() - 1;
                            numbers[k].points.swap(m, last);
                            numbers[k].points.pop();
                            done_something = true;
                        }
                    }
                }
            }

            if !done_something {
                break;
            }
        }
        places
    }

    /// The same from the solver proper.
    fn quick_solver(
        w: i32,
        h: i32,
        numbers: &mut [NumberData],
        rs: Option<&mut RandomState>,
    ) -> Vec<Vec<Rect>> {
        let mut solver = Solver::new(w, h, numbers, rs.is_some());
        solver.run(rs);
        solver.places
    }

    #[test]
    fn the_solver_places_numbers_as_the_slow_one_does() {
        let mut stuck = 0;
        for (p, seeds) in [
            ("2x2", 10),
            ("1x9", 10),
            ("3x3", 20),
            ("4x4", 30),
            ("5x5", 30),
            ("7x7", 30),
            ("6x9e0.4", 20),
            ("11x11", 20),
            ("15x12", 10),
            ("20x20", 6),
            ("28x28", 3),
        ] {
            let p = params(p);
            for seed in 0..seeds {
                let mut rs = RandomState::new(format!("winnow{seed}").as_bytes());
                let grid = make_layout(&p, &mut rs);
                let mut slow_numbers = candidates(p.w, p.h, &grid);
                let mut quick_numbers = slow_numbers.clone();
                let mut slow_rs = rs.clone();

                let slow = slow_solver(p.w, p.h, &mut slow_numbers, Some(&mut slow_rs));
                let quick = quick_solver(p.w, p.h, &mut quick_numbers, Some(&mut rs));
                assert_eq!(quick, slow, "{p:?} {seed}");
                assert_eq!(quick_numbers, slow_numbers, "{p:?} {seed}");
                assert_eq!(rs.upto(1 << 20), slow_rs.upto(1 << 20), "{p:?} {seed}");
                stuck += (finish(p.w, p.h, &quick, None) != 1) as i32;
            }
        }
        // Both ways out are met: a layout the solver can place the
        // numbers for, and one it cannot.
        assert!(stuck > 0 && stuck < 100, "{stuck}");
    }

    /// The numbers of a description, a square at a time.
    fn numbers_of(p: &str, desc: &str) -> Vec<i32> {
        game(p, desc).grid.to_vec()
    }

    fn as_numbers(w: i32, grid: &[i32]) -> Vec<NumberData> {
        grid.iter()
            .enumerate()
            .filter(|(_, &n)| n != 0)
            .map(|(i, &n)| NumberData { area: n, points: vec![Point { x: i as i32 % w, y: i as i32 / w }] })
            .collect()
    }

    /// A puzzle with some of its numbers changed, moved or taken away, so
    /// that it may have no solution or several.
    fn spoilt(p: &str, seed: &str) -> Vec<i32> {
        let (desc, _) = rust_desc(p, seed);
        let mut grid = numbers_of(p, &desc);
        let mut rs = RandomState::new(seed.as_bytes());
        for _ in 0..rs.upto(4) {
            let at = rs.upto(grid.len() as c_ulong) as usize;
            match rs.upto(5) {
                0 => grid[at] = 0,
                1 => grid[at] = 1 + rs.upto(6) as i32,
                2 => grid[at] += 1,
                3 => {
                    let to = rs.upto(grid.len() as c_ulong) as usize;
                    grid.swap(at, to);
                }
                _ => grid[at] = (grid[at] - 1).max(0),
            }
        }
        grid
    }

    #[test]
    fn the_solver_solves_as_the_slow_one_does() {
        let mut outcomes = [0; 3];
        for (p, seeds) in
            [("1x5", 20), ("3x3", 40), ("4x5", 40), ("7x7", 40), ("10x8", 30), ("14x14", 20), ("25x20", 4)]
        {
            let pr = params(p);
            for seed in 0..seeds {
                let grid = spoilt(p, &format!("solve{seed}"));
                let mut slow_numbers = as_numbers(pr.w, &grid);
                let mut quick_numbers = slow_numbers.clone();
                let slow = slow_solver(pr.w, pr.h, &mut slow_numbers, None);
                let quick = quick_solver(pr.w, pr.h, &mut quick_numbers, None);
                assert_eq!(quick, slow, "{p} {seed}");
                outcomes[finish(pr.w, pr.h, &quick, None) as usize] += 1;
            }
        }
        // Impossible, solved, and left unsure.
        assert!(outcomes.iter().all(|&n| n > 10), "{outcomes:?}");
    }

    #[test]
    fn solve_matches_c() {
        for (p, seeds) in
            [("1x5", 6), ("2x2", 6), ("3x3", 12), ("4x5", 12), ("7x7", 12), ("10x8", 8), ("14x14", 4)]
        {
            for seed in 0..seeds {
                // As made, the solver finds the solution the generator
                // had in mind.
                let (desc, aux) = rust_desc(p, &format!("solve{seed}"));
                assert_eq!(rust_solve(p, &desc), aux, "{p} {desc}");
                assert_eq!(c_solve(p, &desc), aux, "{p} {desc}");

                // Spoilt, it does what the C does. (Not with no numbers at
                // all: the C then reads past the end of an empty array.)
                let grid = spoilt(p, &format!("solve{seed}"));
                if grid.iter().any(|&n| n != 0) {
                    let desc = encode_desc(&grid);
                    assert_eq!(rust_solve(p, &desc), c_solve(p, &desc), "{p} {desc}");
                }
            }
        }
    }

    #[test]
    fn solve_does_nothing_with_no_numbers() {
        assert_eq!(rust_solve("3x2", "f"), "S0000000");
        let state = game("3x2", "f");
        let solved = played(&state, "S0000000");
        assert!(solved.cheated && !solved.completed);
        assert!(solved.correct.iter().all(|&c| c == 0));
    }

    #[test]
    fn solve_uses_the_solution_it_is_given() {
        let state = game("3x2", "6e");
        assert_eq!(Rectangles::solve(&state, &state, Some(b"S1010101")).unwrap(), "S1010101");
        assert_eq!(Rectangles::solve(&state, &state, None).unwrap(), "S0000000");
    }

    /// `enum_rects` as the C has it, trying every position.
    fn enum_rects_slow(
        w: i32,
        h: i32,
        grid: &[i32],
        pick: Option<i32>,
        sx: i32,
        sy: i32,
    ) -> Result<Rect, i32> {
        let maxarea = (w * h / 6).max(2);
        let mut top = vec![0; w as usize];
        let mut bottom = vec![0; w as usize];
        region_limits(w, h, grid, sx, sy, &mut top, &mut bottom);

        let mut realmaxarea = 0;
        for x in 0..w {
            let rh = bottom[x as usize] - top[x as usize] + 1;
            if rh <= 0 {
                continue;
            }
            let dx = if x > sx { -1 } else { 1 };
            let mut x2 = x;
            while x2 >= 0
                && x2 < w
                && !(bottom[x2 as usize] < bottom[x as usize] || top[x2 as usize] > top[x as usize])
            {
                x2 += dx;
            }
            realmaxarea = realmaxarea.max((x2 - x).abs() * rh);
        }
        realmaxarea = realmaxarea.min(maxarea);

        let mw = if w - 1 < 3 { w } else { w - 1 };
        let mh = if h - 1 < 3 { h } else { h - 1 };
        let mut index = 0;
        for rw in 1..=mw {
            for rh in 1..=mh {
                if rw * rh > realmaxarea || rw * rh == 1 {
                    continue;
                }
                for x in (sx - rw + 1).max(0)..=sx.min(w - rw) {
                    for y in (sy - rh + 1).max(0)..=sy.min(h - rh) {
                        // Check this rectangle against the region: by the
                        // limits, and square by square.
                        let fits = top[x as usize] <= y
                            && top[(x + rw - 1) as usize] <= y
                            && bottom[x as usize] >= y + rh - 1
                            && bottom[(x + rw - 1) as usize] >= y + rh - 1;
                        let free =
                            (y..y + rh).all(|yy| (x..x + rw).all(|xx| grid[(yy * w + xx) as usize] == -1));
                        assert_eq!(fits, free);
                        if fits {
                            if pick == Some(index) {
                                return Ok(Rect { x, y, w: rw, h: rh });
                            }
                            index += 1;
                        }
                    }
                }
            }
        }
        Err(index)
    }

    #[test]
    fn rectangles_are_counted_as_the_c_counts_them() {
        for (w, h) in [(1, 4), (3, 1), (2, 2), (3, 3), (5, 5), (8, 6), (12, 12), (20, 13), (4, 30)] {
            for seed in 0..4 {
                let mut rs = RandomState::new(format!("enum{seed}").as_bytes());
                let mut grid = vec![-1; (w * h) as usize];
                let mut scratch = vec![0; 2 * w as usize];
                let mut free: Vec<usize> = (0..grid.len()).collect();
                while !free.is_empty() {
                    let at = free[rs.upto(free.len() as c_ulong) as usize] as i32;
                    let (x, y) = (at % w, at / w);
                    let n = enum_rects(w, h, &grid, None, x, y, &mut scratch).unwrap_err();
                    assert_eq!(Err(n), enum_rects_slow(w, h, &grid, None, x, y), "{w}x{h} {seed}");
                    for pick in (0..n).step_by((n as usize / 40).max(1)) {
                        assert_eq!(
                            enum_rects(w, h, &grid, Some(pick), x, y, &mut scratch),
                            enum_rects_slow(w, h, &grid, Some(pick), x, y),
                            "{w}x{h} {seed} {pick} of {n}"
                        );
                    }
                    if n == 0 {
                        grid[at as usize] = -2;
                    } else {
                        let pick = rs.upto(n as c_ulong) as i32;
                        let r = enum_rects(w, h, &grid, Some(pick), x, y, &mut scratch).unwrap();
                        place_rect(w, &mut grid, r);
                    }
                    free.retain(|&sq| grid[sq] == -1);
                }
            }
        }
    }

    #[test]
    fn layouts_cover_the_grid_with_rectangles() {
        for p in
            ["1x2", "2x1", "1x6e0.5", "6x1e3", "2x2", "3x3", "7x7", "9x6e0.8", "13x13e2", "40x25", "64x64"]
        {
            let p = params(p);
            for seed in 0..5 {
                let mut rs = RandomState::new(format!("layout{seed}").as_bytes());
                let grid = make_layout(&p, &mut rs);
                assert_eq!(grid.len(), (p.w * p.h) as usize);
                let mut covered = 0;
                for number in candidates(p.w, p.h, &grid) {
                    assert!(number.area >= 2, "{p:?} {seed}");
                    let first = number.points[0];
                    for q in &number.points {
                        assert_eq!(grid[(q.y * p.w + q.x) as usize], first.y * p.w + first.x);
                    }
                    covered += number.area;
                }
                assert_eq!(covered, p.w * p.h, "{p:?} {seed}");
            }
        }
    }

    #[test]
    fn large_boards_are_made_and_solved() {
        for (p, seed) in [("60x60", "big0"), ("100x40", "big1"), ("45x80e0.5", "big2")] {
            let (desc, aux) = rust_desc(p, seed);
            assert_eq!(rust_solve(p, &desc), aux, "{p}");
            let state = game(p, &desc);
            let solved = played(&state, &aux);
            assert!(solved.correct.iter().all(|&c| c == 1));
        }
    }

    /// Two rectangles of two squares over one of eight.
    const SMALL: (&str, &str) = ("4x3", "2b2e8b");

    #[test]
    fn moves_match_c() {
        let (p, desc) = SMALL;
        let moves = [
            "R0,0,2,1",
            "R2,0,2,1",
            "H1,1",
            "H1,1",
            "V2,0",
            "V2,0",
            "R0,1,4,2",
            "E0,0,4,3",
            "R0,0,4,3",
            "R0,0,2,1",
            "R2,0,2,1",
            "V1,2",
            "V1,2",
            "R1,1,2,2",
            "E1,0,3,3",
            "R0,0,0,0",
            "R4,3,0,0",
            "R0,0,4,0",
            "E0,0,1,1",
            "H3,2",
            "V3,2",
            "S",
            "S1",
            "S01000000000000000",
            "S010000000111100001111",
            "R0,0,2,1",
        ];
        let ours = rust_play(p, desc, &moves).unwrap();
        assert_eq!(ours, c_play(p, desc, &moves).unwrap());
        // The first two finish it, and finished it stays.
        assert_eq!(ours.iter().map(|(_, status)| *status).take(5).collect::<Vec<_>>(), [0, 0, 1, 1, 1]);
        assert_eq!(
            ours[2].0,
            "+-----+-----+\n\
             | 2   |    2|\n\
             +-----+-----+\n\
             |           |\n\
             |           |\n\
             |    8      |\n\
             +-----------+\n"
        );
    }

    #[test]
    fn bad_moves_match_c() {
        let (p, desc) = SMALL;
        for mv in [
            "",
            "X",
            "R",
            "R0,0,2",
            "R0,0,2,",
            "R-1,0,2,1",
            "R0,-1,2,1",
            "R0,0,-2,1",
            "R0,0,2,-1",
            "R0,0,5,1",
            "R3,0,2,1",
            "R0,0,1,4",
            "R0,2,1,2",
            "E0,0,5,1",
            "H",
            "H1",
            "H1,",
            "H0,0",
            "H4,1",
            "H1,3",
            "H-1,1",
            "V0,0",
            "V0,1",
            "V4,1",
            "V1,3",
            "V1,-1",
            "r0,0,1,1",
            "h1,1",
            "R 0,0,1,1x",
        ] {
            let ours = rust_play(p, desc, &[mv]).map(|v| v.len());
            assert_eq!(ours, c_play(p, desc, &[mv]).map(|v| v.len()), "{mv:?}");
        }
    }

    #[test]
    fn the_text_is_as_wide_as_the_numbers() {
        let mut grid = vec![0; 120];
        grid[17] = 120;
        let desc = encode_desc(&grid);
        assert_eq!(desc, "q120zzzx");
        let moves = ["R0,0,12,10", "H3,4"];
        let ours = rust_play("12x10", &desc, &moves).unwrap();
        assert_eq!(ours, c_play("12x10", &desc, &moves).unwrap());
        assert!(ours[0].0.lines().all(|line| line.len() == 12 * 4 + 1));
        assert!(ours[0].0.contains(&format!("|{}120 ", " ".repeat(20))));
        assert_eq!((ours[1].1, ours[2].1), (1, 1));
    }

    fn ui() -> Ui {
        Rectangles::new_ui(None)
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        DrawState {
            started: false,
            w: state.w,
            h: state.h,
            tilesize,
            visible: vec![0xFFFF; (state.w * state.h) as usize],
        }
    }

    #[test]
    fn clicks_go_to_corners_edges_and_centres() {
        assert_eq!(coord_round(0.5, 0.5), (1, 1));
        assert_eq!(coord_round(0.1, 0.1), (0, 0));
        assert_eq!(coord_round(0.9, 1.1), (2, 2));
        assert_eq!(coord_round(0.1, 0.5), (0, 1));
        assert_eq!(coord_round(0.5, 0.9), (1, 2));
        assert_eq!(coord_round(0.3, 0.6), (0, 1));
        assert_eq!(coord_round(2.6, 3.2), (5, 6));
        assert_eq!(coord_round(-0.1, 0.5), (0, 1));
        assert_eq!(coord_round(-0.5, -0.9), (-1, -2));
        // (As in the C, the middle of a square just off the left or top
        // of the grid is taken for the middle of the first square: the
        // half is lost in turning -0.5 into a whole number.)
        assert_eq!(coord_round(-0.4, 0.5), (1, 1));
        assert_eq!(coord_round(-1.5, 0.5), (-1, 1));
    }

    #[test]
    fn the_mouse_draws_toggles_and_erases() {
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 20);
        let mut ui = ui();
        // The middle of a square, and a point a way along from there.
        let at = |x: i32, tenths: i32| ds.coord(x) + 10 + 2 * tenths;
        let go = |s: &State, ui: &mut Ui, x: i32, y: i32, b: i32| {
            Rectangles::interpret_move(s, ui, Some(&ds), x, y, b)
        };

        // A drag over two squares draws a rectangle round them.
        assert_eq!(go(&s, &mut ui, at(0, 0), at(0, 0), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(!ui.dragged);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(0, 0), ffi::LEFT_DRAG), Move::UiUpdate);
        assert!(ui.dragged);
        assert_eq!((ui.x1, ui.y1, ui.x2, ui.y2), (0, 0, 2, 1));
        // The same place again changes nothing.
        assert_eq!(go(&s, &mut ui, at(1, 0), at(0, 0), ffi::LEFT_DRAG), Move::Unused);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(0, 0), ffi::LEFT_RELEASE), Move::Make("R0,0,2,1".into()));
        assert_eq!((ui.drag_start_x, ui.x1, ui.dragged), (-1, -1, false));
        let s = played(&s, "R0,0,2,1");

        // Drawn again it is no move, and nor is one let go off the grid
        // or with the other button.
        go(&s, &mut ui, at(0, 0), at(0, 0), ffi::LEFT_BUTTON);
        go(&s, &mut ui, at(1, 0), at(0, 0), ffi::LEFT_DRAG);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(0, 0), ffi::LEFT_RELEASE), Move::UiUpdate);
        go(&s, &mut ui, at(0, 0), at(0, 0), ffi::LEFT_BUTTON);
        go(&s, &mut ui, at(1, 0), at(1, 0), ffi::LEFT_DRAG);
        assert_eq!(go(&s, &mut ui, at(9, 0), at(1, 0), ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(ui.drag_start_x, -1);
        go(&s, &mut ui, at(0, 0), at(0, 0), ffi::LEFT_BUTTON);
        go(&s, &mut ui, at(1, 0), at(1, 0), ffi::LEFT_DRAG);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(1, 0), ffi::RIGHT_RELEASE), Move::UiUpdate);

        // A click on an edge turns it on or off; in a square or on a
        // corner it does nothing.
        go(&s, &mut ui, at(1, 5), at(0, 0), ffi::LEFT_BUTTON);
        assert_eq!(go(&s, &mut ui, at(1, 5), at(0, 0), ffi::LEFT_RELEASE), Move::Make("V2,0".into()));
        go(&s, &mut ui, at(1, 0), at(0, 5), ffi::LEFT_BUTTON);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(0, 5), ffi::LEFT_RELEASE), Move::Make("H1,1".into()));
        go(&s, &mut ui, at(0, -5), at(0, 0), ffi::LEFT_BUTTON);
        assert_eq!(go(&s, &mut ui, at(0, -5), at(0, 0), ffi::LEFT_RELEASE), Move::UiUpdate);
        go(&s, &mut ui, at(1, 0), at(1, 0), ffi::LEFT_BUTTON);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(1, 0), ffi::LEFT_RELEASE), Move::UiUpdate);
        go(&s, &mut ui, at(1, 5), at(1, 5), ffi::LEFT_BUTTON);
        assert_eq!(go(&s, &mut ui, at(1, 5), at(1, 5), ffi::LEFT_RELEASE), Move::UiUpdate);

        // The right button rubs out what is inside without drawing round
        // it.
        go(&s, &mut ui, at(0, 0), at(0, 0), ffi::RIGHT_BUTTON);
        assert_eq!(go(&s, &mut ui, at(2, 0), at(1, 0), ffi::RIGHT_DRAG), Move::UiUpdate);
        assert!(ui.erasing);
        assert_eq!(go(&s, &mut ui, at(2, 0), at(1, 0), ffi::RIGHT_RELEASE), Move::Make("E0,0,3,2".into()));
        let rubbed = played(&s, "E0,0,3,2");
        assert!(rubbed.vedge.iter().all(|&e| e == 0) && rubbed.hedge.iter().all(|&e| e == 0));

        // Other buttons are not for this game.
        assert_eq!(go(&s, &mut ui, at(0, 0), at(0, 0), ffi::LEFT_BUTTON + 1), Move::Unused);
        assert_eq!(go(&s, &mut ui, 0, 0, b'x' as i32), Move::Unused);
    }

    #[test]
    fn the_keyboard_draws_too() {
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 20);
        let mut ui = ui();
        let go = |s: &State, ui: &mut Ui, b: i32| Rectangles::interpret_move(s, ui, Some(&ds), 0, 0, b);
        let label = |ui: &Ui, b: i32| Rectangles::current_key_label(ui, &s, b).to_str().unwrap();

        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "");
        assert_eq!(go(&s, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible && !ui.cur_dragging);
        assert_eq!((label(&ui, ffi::CURSOR_SELECT), label(&ui, ffi::CURSOR_SELECT2)), ("Mark", "Erase"));
        assert_eq!(Rectangles::cursor_location(&ui, &ds, &s, &params("4x3")), Some((2, 2, 20, 20)));

        // Enter starts a rectangle at the cursor, the arrows stretch it,
        // and Enter finishes it.
        assert_eq!(go(&s, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_dragging && !ui.dragged);
        assert_eq!((label(&ui, ffi::CURSOR_SELECT), label(&ui, ffi::CURSOR_SELECT2)), ("Cancel", "Cancel"));
        assert_eq!(go(&s, &mut ui, ffi::CURSOR_LEFT), Move::NoEffect);
        assert_eq!(go(&s, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert!(ui.dragged);
        assert_eq!((ui.x1, ui.y1, ui.x2, ui.y2), (0, 0, 2, 1));
        assert_eq!((label(&ui, ffi::CURSOR_SELECT), label(&ui, ffi::CURSOR_SELECT2)), ("Done", "Cancel"));
        assert_eq!(go(&s, &mut ui, ffi::CURSOR_SELECT), Move::Make("R0,0,2,1".into()));
        assert!(!ui.cur_dragging && ui.drag_start_x == -1);

        // The other Enter rubs out, and the wrong one of the two to end
        // with only cancels.
        go(&s, &mut ui, ffi::CURSOR_SELECT2);
        go(&s, &mut ui, ffi::CURSOR_DOWN);
        assert_eq!((label(&ui, ffi::CURSOR_SELECT), label(&ui, ffi::CURSOR_SELECT2)), ("Cancel", "Done"));
        let drawn = played(&s, "R0,0,2,1");
        assert_eq!(go(&drawn, &mut ui, ffi::CURSOR_SELECT2), Move::Make("E1,0,1,2".into()));
        go(&s, &mut ui, ffi::CURSOR_SELECT2);
        go(&s, &mut ui, ffi::CURSOR_UP);
        assert_eq!(go(&drawn, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(!ui.cur_dragging && ui.drag_start_x == -1);

        // Backspace gives up a rectangle, then hides the cursor.
        go(&s, &mut ui, ffi::CURSOR_SELECT);
        go(&s, &mut ui, ffi::CURSOR_RIGHT);
        assert_eq!(go(&s, &mut ui, 8), Move::UiUpdate);
        assert!(ui.cur_visible && !ui.cur_dragging && ui.drag_start_x == -1 && !ui.dragged);
        assert_eq!(go(&s, &mut ui, 27), Move::UiUpdate);
        assert!(!ui.cur_visible);
        assert_eq!(Rectangles::cursor_location(&ui, &ds, &s, &params("4x3")), None);

        // The mouse takes over from the keyboard, and while it is
        // dragging Enter is not listened to.
        go(&s, &mut ui, ffi::CURSOR_SELECT);
        go(&s, &mut ui, ffi::CURSOR_SELECT);
        go(&s, &mut ui, ffi::CURSOR_DOWN);
        assert!(ui.cur_dragging && ui.dragged);
        let press = Rectangles::interpret_move(&s, &mut ui, Some(&ds), 12, 12, ffi::LEFT_BUTTON);
        assert_eq!(press, Move::UiUpdate);
        assert!(!ui.cur_visible && !ui.cur_dragging && !ui.dragged);
        assert_eq!((ui.drag_start_x, ui.drag_start_y), (1, 1));
        assert_eq!(go(&s, &mut ui, ffi::CURSOR_SELECT), Move::Unused);
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "");
    }

    #[test]
    fn hiding_the_cursor_ends_a_keyboard_drag() {
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 20);
        let mut ui = ui();
        let go = |ui: &mut Ui, b: i32| Rectangles::interpret_move(&s, ui, Some(&ds), 0, 0, b);

        Rectangles::set_cursor_visibility(&mut ui, true);
        assert!(ui.cur_visible);
        go(&mut ui, ffi::CURSOR_SELECT);
        go(&mut ui, ffi::CURSOR_RIGHT);
        assert!(ui.cur_dragging && ui.dragged);
        Rectangles::set_cursor_visibility(&mut ui, false);
        assert!(!ui.cur_visible && !ui.cur_dragging && !ui.dragged && ui.drag_start_x == -1);
        // (Either of these failed an assertion in the C as it came.)
        assert_eq!(go(&mut ui, 8), Move::UiUpdate);
        assert_eq!(go(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible && !ui.cur_dragging);
    }

    #[test]
    fn letting_go_of_the_mouse_ends_a_keyboard_drag() {
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 20);
        let mut ui = ui();
        let go = |ui: &mut Ui, x: i32, b: i32| Rectangles::interpret_move(&s, ui, Some(&ds), x, 10, b);

        // The mouse goes down off the grid, which starts nothing, and
        // while it is held a rectangle is begun with the keyboard. (The C
        // asserts, when the mouse is let go, that this has not happened.)
        assert_eq!(go(&mut ui, 500, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.drag_start_x, -1);
        go(&mut ui, 0, ffi::CURSOR_SELECT);
        go(&mut ui, 0, ffi::CURSOR_SELECT);
        assert!(ui.cur_dragging);
        assert_eq!(go(&mut ui, 500, ffi::LEFT_RELEASE), Move::UiUpdate);
        assert!(!ui.cur_visible && !ui.cur_dragging && ui.drag_start_x == -1);
    }

    #[test]
    fn keyboard_play_matches_c() {
        use ffi::{
            CURSOR_DOWN as D, CURSOR_LEFT as L, CURSOR_RIGHT as R, CURSOR_SELECT as A, CURSOR_SELECT2 as B,
            CURSOR_UP as U,
        };
        let keys = [
            A, A, R, D, A, R, R, B, U, L, B, A, 8, A, D, D, D, A, 8, 8, A, A, 27, A, R, B, B, L, L, L, A, U,
            U, A, A, R, 27, A, D, A,
        ];
        for p in ["4x3", "7x7", "1x6"] {
            let mut a = Session::new(c(), Some(p), "keys");
            let mut b = Session::new(&rect, Some(p), "keys");
            for (i, &key) in keys.iter().enumerate() {
                a.key(0, 0, key);
                b.key(0, 0, key);
                // And now and then the mouse.
                if i % 7 == 6 {
                    for button in [ffi::LEFT_BUTTON, ffi::LEFT_DRAG, ffi::LEFT_RELEASE] {
                        let (x, y) =
                            (10 + 9 * i as i32, 30 + (i as i32 % 5) * 11 + (button - ffi::LEFT_BUTTON) * 9);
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

    #[test]
    fn finishing_is_noticed_once() {
        let s = game(SMALL.0, SMALL.1);
        let mut ui = ui();
        let b = played(&s, "R0,0,2,1");
        assert!(!b.completed && b.correct == [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let done = played(&b, "R2,0,2,1");
        assert!(done.completed && !done.cheated);
        assert!(Rectangles::changed_state(&mut ui, Some(&b), &done));
        assert_eq!(Rectangles::flash_length(&b, &done, 1, &mut ui), FLASH_TIME);
        let more = played(&done, "H1,2");
        assert_eq!(Rectangles::status(&more), 1);
        assert!(more.completed && more.correct.contains(&0));
        assert!(!Rectangles::changed_state(&mut ui, Some(&done), &more));
        assert_eq!(Rectangles::flash_length(&done, &more, 1, &mut ui), 0.0);
        assert!(!Rectangles::changed_state(&mut ui, None, &done));

        // Solve is not a finish to be proud of.
        let solved = played(&s, &rust_solve(SMALL.0, SMALL.1));
        assert!(solved.cheated && !solved.completed && solved.correct.iter().all(|&c| c == 1));
        assert!(!Rectangles::changed_state(&mut ui, Some(&s), &solved));
        assert_eq!(Rectangles::flash_length(&s, &solved, 1, &mut ui), 0.0);
    }
}
