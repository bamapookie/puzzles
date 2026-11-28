//! Latin squares: grids in which every row and column has each digit
//! once.
//!
//! Ported from `latin.c` in Simon Tatham's Portable Puzzle Collection.
//! The generator, and the solver that Towers, Unequal and Keen share:
//! each of those adds deductions of its own to the ones here that any
//! Latin square allows.

use crate::matching::matching;
use crate::random::RandomState;
use alloc::vec;
use alloc::vec::Vec;

/// A random Latin square of the given order, digits 1 to `o`, row by row.
///
/// The rows are filled in a random order. Each is a random matching of
/// columns with the digits those columns have not had yet; that there
/// always is one is Hall's theorem.
pub fn latin_generate(o: usize, rs: &mut RandomState) -> Vec<u8> {
    let mut sq = vec![0u8; o * o];

    let mut row: Vec<u8> = (0..o as u8).collect();
    rs.shuffle(&mut row);

    let mut adj: Vec<Vec<i32>> = vec![Vec::with_capacity(o); o];
    let mut free = vec![true; o];

    for i in 0..o {
        // For each column, the digits not yet in it, in order.
        for (j, list) in adj.iter_mut().enumerate() {
            free.fill(true);
            for &done in &row[..i] {
                free[sq[done as usize * o + j] as usize - 1] = false;
            }
            list.clear();
            list.extend((0..o as i32).filter(|&k| free[k as usize]));
        }

        let m = matching(o, o, &mut adj, Some(rs));
        assert!(m.count() == o);

        for j in 0..o {
            sq[row[i] as usize * o + j] = m.ltor[j] as u8 + 1;
        }
    }

    sq
}

/// A random `w` by `h` grid in which no digit comes twice in a row or
/// column: the corner of a Latin square of the larger of the two.
pub fn latin_generate_rect(w: usize, h: usize, rs: &mut RandomState) -> Vec<u8> {
    let o = w.max(h);
    let latin = latin_generate(o, rs);

    let mut rect = vec![0u8; w * h];
    for y in 0..h {
        rect[y * w..(y + 1) * w].copy_from_slice(&latin[y * o..y * o + w]);
    }
    rect
}

/// Whether a square of the given order has `order` different values,
/// each of them `order` times. (This is all the C's `latin_check` looks
/// at, with the answer the other way up; it does not look at where they
/// are.)
pub fn latin_counts_ok(sq: &[u8], order: usize) -> bool {
    let mut counts = [0usize; 256];
    for &d in &sq[..order * order] {
        counts[d as usize] += 1;
    }
    counts.iter().filter(|&&c| c != 0).count() == order && counts.iter().all(|&c| c == 0 || c == order)
}

// ---- Solver ----

/// What the solver says of a grid that it cannot grade: there is no
/// solution, there are several, or it could not finish with the methods
/// it was allowed.
pub const DIFF_IMPOSSIBLE: i32 = 10;
pub const DIFF_AMBIGUOUS: i32 = 11;
pub const DIFF_UNFINISHED: i32 = 12;

/// Which of the caller's difficulty levels each of the general methods
/// belongs to. (Two can share a level; a level past the caller's maximum
/// turns a method off.)
#[derive(Clone, Copy)]
pub struct Levels {
    /// Only one place for a digit in a line, or one digit for a square.
    pub simple: i32,
    /// Sets of squares in a line that can only hold as many digits.
    pub set_0: i32,
    /// The same across lines, for the places of one digit.
    pub set_1: i32,
    /// Chains of squares with two candidates each.
    pub forcing: i32,
    /// Guessing, and seeing what follows.
    pub recursive: i32,
}

/// What a puzzle adds to the solver.
pub trait LatinUser: Sized {
    /// The puzzle's own deductions at a difficulty level: a positive
    /// number if they got anywhere, negative if they found the grid
    /// impossible, and 0 if not (or if there are none at that level).
    fn solve(&mut self, solver: &mut LatinSolver, level: i32) -> i32;

    /// Whether a finished grid satisfies the puzzle's own rules.
    fn valid(&mut self, _solver: &LatinSolver) -> bool {
        true
    }

    /// A context of its own for a guess to be followed up in, if the
    /// puzzle wants one; otherwise this one is shared.
    fn fork(&self) -> Option<Self> {
        None
    }
}

/// A puzzle with nothing to add: a plain Latin square.
pub struct NoUser;

impl LatinUser for NoUser {
    fn solve(&mut self, _solver: &mut LatinSolver, _level: i32) -> i32 {
        0
    }
}

/// A Latin square being solved.
pub struct LatinSolver {
    pub o: usize,
    /// Whether digit `n` can still go at `(x, y)`: see `cubepos`. (Read
    /// with `possible` and cleared with `rule_out`, which keeps the
    /// counts below.)
    cube: Vec<bool>,
    /// How many digits can still go at `(x, y)`: at `x * o + y`.
    cellcount: Vec<u8>,
    /// How many squares of row `y` digit `n` can still go in: at
    /// `y * o + n - 1`.
    rowcount: Vec<u8>,
    /// The same for column `x`, at `x * o + n - 1`.
    colcount: Vec<u8>,
    /// Bit sets of the counts that have come down to 1 or 0, which are
    /// the only ones `diff_simple` has to look at.
    celllow: Vec<u64>,
    rowlow: Vec<u64>,
    collow: Vec<u64>,
    /// Set elimination on this many lines or more is done by matching
    /// rather than by going through every set: see `set_by_matching`.
    pub fast_set_from: usize,
    /// The digits placed so far, row by row; 0 for none.
    pub grid: Vec<u8>,
    /// Whether row `y` has digit `n` placed: at `y * o + n - 1`.
    pub row: Vec<bool>,
    /// The same for column `x`, at `x * o + n - 1`.
    pub col: Vec<bool>,
}

/// From this many unsettled lines, set elimination is done by matching.
/// Below it the C's own way is cheap, and is kept so that the puzzles
/// with small grids go through exactly the steps the C does.
pub const FAST_SET_FROM: usize = 10;

#[derive(Clone, Copy)]
enum Unit {
    Row,
    Col,
    Cell,
}

struct Scratch {
    rowmask: Vec<u64>,
    rowidx: Vec<u8>,
    colidx: Vec<u8>,
    number: Vec<u8>,
    bfsqueue: Vec<usize>,
}

impl LatinSolver {
    /// A solver for a grid, with the digits already in it placed.
    /// Returns `None` if they contradict each other.
    pub fn new(grid: &[u8], o: usize) -> Option<LatinSolver> {
        let (solver, ok) = LatinSolver::new_partial(grid, o);
        ok.then_some(solver)
    }

    /// As `new`, but when the digits contradict each other, returns the
    /// solver as far as it was set up (the digits placed up to the first
    /// one that could not be) and `false`. Unequal shows the candidates
    /// of such a solver as pencil marks, as the C does.
    pub fn new_partial(grid: &[u8], o: usize) -> (LatinSolver, bool) {
        // (The masks in `set` have a bit for each square of a line.)
        assert!(o <= 64);
        let mut solver = LatinSolver {
            o,
            cube: vec![true; o * o * o],
            cellcount: vec![o as u8; o * o],
            rowcount: vec![o as u8; o * o],
            colcount: vec![o as u8; o * o],
            // (Only a square of order 1 starts with its counts at 1.)
            celllow: vec![if o <= 1 { !0 } else { 0 }; (o * o).div_ceil(64)],
            rowlow: vec![if o <= 1 { !0 } else { 0 }; (o * o).div_ceil(64)],
            collow: vec![if o <= 1 { !0 } else { 0 }; (o * o).div_ceil(64)],
            fast_set_from: FAST_SET_FROM,
            grid: grid[..o * o].to_vec(),
            row: vec![false; o * o],
            col: vec![false; o * o],
        };
        for x in 0..o {
            for y in 0..o {
                let n = grid[y * o + x] as usize;
                if n != 0 {
                    if !solver.cube[solver.cubepos(x, y, n)] {
                        return (solver, false);
                    }
                    solver.place(x, y, n);
                }
            }
        }
        (solver, true)
    }

    /// Where in `cube` digit `n` (from 1) at `(x, y)` is. Note that this
    /// goes column by column, where `grid` goes row by row.
    pub fn cubepos(&self, x: usize, y: usize, n: usize) -> usize {
        (x * self.o + y) * self.o + n - 1
    }

    /// Whether the candidate at a place in the cube is still possible.
    pub fn possible(&self, pos: usize) -> bool {
        self.cube[pos]
    }

    /// Every candidate, in `cubepos` order.
    pub fn candidates(&self) -> &[bool] {
        &self.cube
    }

    /// Rules a candidate out, if it was not already.
    pub fn rule_out(&mut self, pos: usize) {
        if self.cube[pos] {
            self.cube[pos] = false;
            let o = self.o;
            let (cell, n) = (pos / o, pos % o);
            let (x, y) = (cell / o, cell % o);
            let (row, col) = (y * o + n, x * o + n);
            self.cellcount[cell] -= 1;
            self.rowcount[row] -= 1;
            self.colcount[col] -= 1;
            if self.cellcount[cell] <= 1 {
                self.celllow[cell / 64] |= 1 << (cell % 64);
            }
            if self.rowcount[row] <= 1 {
                self.rowlow[row / 64] |= 1 << (row % 64);
            }
            if self.colcount[col] <= 1 {
                self.collow[col / 64] |= 1 << (col % 64);
            }
        }
    }

    pub fn cube(&self, x: usize, y: usize, n: usize) -> bool {
        self.cube[self.cubepos(x, y, n)]
    }

    /// Puts a digit in a square, and rules it out of the rest of the
    /// row and column and everything else out of the square.
    pub fn place(&mut self, x: usize, y: usize, n: usize) {
        let o = self.o;
        assert!(n <= o);
        assert!(self.cube(x, y, n));

        for i in 1..=o {
            if i != n {
                let at = self.cubepos(x, y, i);
                self.rule_out(at);
            }
        }
        for i in 0..o {
            if i != y {
                let at = self.cubepos(x, i, n);
                self.rule_out(at);
            }
        }
        for i in 0..o {
            if i != x {
                let at = self.cubepos(i, y, n);
                self.rule_out(at);
            }
        }

        self.grid[y * o + x] = n as u8;
        self.row[y * o + n - 1] = true;
        self.col[x * o + n - 1] = true;
    }

    /// Looks along a line of `o` entries of the cube for the only one
    /// left, and places it. Returns 1 if it did, -1 if there are none
    /// left at all, and 0 otherwise.
    pub fn elim(&mut self, start: usize, step: usize) -> i32 {
        let o = self.o;
        let mut m = 0;
        let mut fpos = 0;
        for i in 0..o {
            if self.cube[start + i * step] {
                fpos = start + i * step;
                m += 1;
            }
        }

        if m == 1 {
            let n = 1 + fpos % o;
            let y = fpos / o;
            let (x, y) = (y / o, y % o);
            if self.grid[y * o + x] == 0 {
                self.place(x, y, n);
                return 1;
            }
        } else if m == 0 {
            return -1;
        }
        0
    }

    /// Set elimination on an `o` by `o` slice of the cube, which starts
    /// at `start` and has rows `step1` apart and columns `step2`. If
    /// some set of columns leaves just enough rows untouched to hold the
    /// rest, every other row is confined to that set. Returns as `elim`
    /// does.
    fn set(&mut self, scratch: &mut Scratch, start: usize, step1: usize, step2: usize) -> i32 {
        let o = self.o;
        let (rowidx, colidx, rowmask) = (&mut scratch.rowidx, &mut scratch.colidx, &mut scratch.rowmask);

        // Leave out the rows and columns that are settled already.
        let mut rowin = vec![true; o];
        let mut colin = vec![true; o];
        for i in 0..o {
            let mut count = 0;
            let mut first = 0;
            for j in 0..o {
                if self.cube[start + i * step1 + j * step2] {
                    first = j;
                    count += 1;
                }
            }
            if count == 0 {
                return -1;
            }
            if count == 1 {
                rowin[i] = false;
                colin[first] = false;
            }
        }
        rowidx.clear();
        rowidx.extend((0..o).filter(|&i| rowin[i]).map(|i| i as u8));
        colidx.clear();
        colidx.extend((0..o).filter(|&i| colin[i]).map(|i| i as u8));
        let n = rowidx.len();
        assert!(n == colidx.len());

        // What is left, a row to a word.
        rowmask.clear();
        for &r in rowidx.iter() {
            let mut mask = 0u64;
            for (j, &c) in colidx.iter().enumerate() {
                if self.cube[start + r as usize * step1 + c as usize * step2] {
                    mask |= 1 << j;
                }
            }
            rowmask.push(mask);
        }

        if n >= self.fast_set_from {
            return self.set_by_matching(scratch, start, step1, step2);
        }

        // Every set of columns in turn, counting upwards in binary with
        // the last column the units. (The order matters: the first set
        // that gets anywhere is the one used.)
        let mut set = 0u64;
        let mut count = 0usize;
        loop {
            // Sets of one are simple elimination, and of all or all but
            // one can show nothing.
            if count > 1 && count + 1 < n {
                let rows = rowmask.iter().filter(|&&mask| mask & set == 0).count();

                if rows > n - count {
                    // More rows than the columns outside the set can
                    // fill.
                    return -1;
                }

                if rows >= n - count {
                    let mut progress = false;
                    for (i, &mask) in rowmask.iter().enumerate() {
                        if mask & set == 0 {
                            continue;
                        }
                        let mut out = mask & !set;
                        while out != 0 {
                            let j = out.trailing_zeros() as usize;
                            out &= out - 1;
                            self.rule_out(start + rowidx[i] as usize * step1 + colidx[j] as usize * step2);
                            progress = true;
                        }
                    }
                    if progress {
                        return 1;
                    }
                }
            }

            let mut i = n;
            while i > 0 && set & (1 << (i - 1)) != 0 {
                i -= 1;
                set &= !(1 << i);
                count -= 1;
            }
            if i > 0 {
                set |= 1 << (i - 1);
                count += 1;
            } else {
                break;
            }
        }
        0
    }

    /// Set elimination on many lines at once. Going through every set of
    /// columns, as above, takes twice as long for each line more, and is
    /// hopeless from about twenty. But what all those sets can rule out
    /// between them is known another way: a candidate survives exactly
    /// when some way of giving every row its own column uses it. So one
    /// such matching is found, and then each other candidate is kept
    /// only if the matching can be changed round to use it (the row it
    /// is in, and the row that has its column, can each be reached from
    /// the other by such changes).
    ///
    /// This rules out at one go everything the sets would have ruled
    /// out one set at a time, with ordinary elimination in between, so
    /// where the solver ends up is the same; it only gets there by
    /// other steps. The masks in `scratch` are as `set` left them.
    fn set_by_matching(&mut self, scratch: &mut Scratch, start: usize, step1: usize, step2: usize) -> i32 {
        const NONE: u8 = u8::MAX;
        let (rowidx, colidx, rowmask) = (&scratch.rowidx, &scratch.colidx, &scratch.rowmask);
        let n = rowmask.len();
        if n < 4 {
            // (No set of more than one column leaves more than one out.)
            return 0;
        }

        // A column for every row, or there is no solution.
        fn augment(r: usize, rowmask: &[u64], colrow: &mut [u8; 64], visited: &mut u64) -> bool {
            loop {
                let free = rowmask[r] & !*visited;
                if free == 0 {
                    return false;
                }
                let j = free.trailing_zeros() as usize;
                *visited |= 1 << j;
                if colrow[j] == NONE || augment(colrow[j] as usize, rowmask, colrow, visited) {
                    colrow[j] = r as u8;
                    return true;
                }
            }
        }
        let mut colrow = [NONE; 64];
        for r in 0..n {
            let mut visited = 0;
            if !augment(r, rowmask, &mut colrow, &mut visited) {
                return -1;
            }
        }
        let mut rowcol = [0u8; 64];
        for j in 0..n {
            rowcol[colrow[j] as usize] = j as u8;
        }

        // The rows that each row could take the column of, and then
        // every row that can be reached by a run of such steps.
        let mut reach = [0u64; 64];
        for r in 0..n {
            let mut others = rowmask[r] & !(1 << rowcol[r]);
            while others != 0 {
                let j = others.trailing_zeros() as usize;
                others &= others - 1;
                reach[r] |= 1 << colrow[j];
            }
        }
        for k in 0..n {
            let via = reach[k];
            for row in reach[..n].iter_mut() {
                if *row & (1 << k) != 0 {
                    *row |= via;
                }
            }
        }

        let mut progress = false;
        for r in 0..n {
            let mut others = rowmask[r] & !(1 << rowcol[r]);
            while others != 0 {
                let j = others.trailing_zeros() as usize;
                others &= others - 1;
                if reach[colrow[j] as usize] & (1 << r) == 0 {
                    self.rule_out(start + rowidx[r] as usize * step1 + colidx[j] as usize * step2);
                    progress = true;
                }
            }
        }
        progress as i32
    }

    /// Forcing chains: from a square with two candidates, suppose one of
    /// them and follow what that forces through other such squares. If
    /// the chain comes round to forcing the other candidate into a
    /// square in line with the first, that square cannot hold it either
    /// way. Returns 1 if that ruled something out.
    fn forcing(&mut self, scratch: &mut Scratch) -> i32 {
        let o = self.o;
        let number = &mut scratch.number;
        let bfsqueue = &mut scratch.bfsqueue;

        for y in 0..o {
            for x in 0..o {
                let (mut count, mut t) = (0, 0);
                for n in 1..=o {
                    if self.cube(x, y, n) {
                        count += 1;
                        t += n;
                    }
                }
                if count != 2 {
                    continue;
                }

                for orign in 1..=o {
                    if !self.cube(x, y, orign) {
                        continue;
                    }

                    // `number` is what each square on the chain would
                    // have to be; more than `o` for squares not on it.
                    number.fill(o as u8 + 1);
                    bfsqueue.clear();
                    bfsqueue.push(y * o + x);
                    number[y * o + x] = (t - orign) as u8;
                    let mut head = 0;

                    while head < bfsqueue.len() {
                        let at = bfsqueue[head];
                        head += 1;
                        let (xx, yy) = (at % o, at / o);
                        let currn = number[at] as usize;

                        // Down the column, then along the row.
                        for i in 0..2 * o {
                            let (xt, yt) = if i < o { (xx, i) } else { (i - o, yy) };

                            if number[yt * o + xt] as usize <= o
                                || !self.cube(xt, yt, currn)
                                || (xt == xx && yt == yy)
                            {
                                continue;
                            }

                            let (mut cc, mut tt) = (0, 0);
                            for nn in 1..=o {
                                if self.cube(xt, yt, nn) {
                                    cc += 1;
                                    tt += nn;
                                }
                            }
                            if cc == 2 {
                                bfsqueue.push(yt * o + xt);
                                number[yt * o + xt] = (tt - currn) as u8;
                            }

                            if currn == orign && (xt == x || yt == y) {
                                let pos = self.cubepos(xt, yt, orign);
                                self.rule_out(pos);
                                return 1;
                            }
                        }
                    }
                }
            }
        }
        0
    }

    /// The simple methods: a digit with one place left in a row or a
    /// column, and a square with one digit left.
    pub fn diff_simple(&mut self) -> i32 {
        // (The C counts along every line of the cube, in this order,
        // each time. Here the counts are kept as candidates go, with a
        // note of the ones down to 1 or 0, and only those are looked
        // at: the same lines are found, in the same order.)
        for unit in [Unit::Row, Unit::Col, Unit::Cell] {
            let ret = self.simple_units(unit);
            if ret != 0 {
                return ret;
            }
        }
        0
    }

    fn simple_units(&mut self, unit: Unit) -> i32 {
        let o = self.o;
        let words = self.celllow.len();
        for w in 0..words {
            let mut bits = match unit {
                Unit::Row => self.rowlow[w],
                Unit::Col => self.collow[w],
                Unit::Cell => self.celllow[w],
            };
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let i = w * 64 + b;
                if i >= o * o {
                    break;
                }

                // The line of the cube for this count, and whether it
                // is settled already (and need not be looked at again).
                let (a, n) = (i / o, i % o);
                let (settled, count, start, step) = match unit {
                    Unit::Row => (self.row[i], self.rowcount[i], self.cubepos(0, a, n + 1), o * o),
                    Unit::Col => (self.col[i], self.colcount[i], self.cubepos(a, 0, n + 1), o),
                    Unit::Cell => (self.grid[n * o + a] != 0, self.cellcount[i], self.cubepos(a, n, 1), 1),
                };
                if settled {
                    match unit {
                        Unit::Row => self.rowlow[w] &= !(1 << b),
                        Unit::Col => self.collow[w] &= !(1 << b),
                        Unit::Cell => self.celllow[w] &= !(1 << b),
                    }
                    continue;
                }
                if count == 0 {
                    return -1;
                }
                let ret = self.elim(start, step);
                if ret != 0 {
                    return ret;
                }
            }
        }
        0
    }

    /// Set elimination: on each row and column, or with `extreme` on the
    /// places of each digit.
    fn diff_set(&mut self, scratch: &mut Scratch, extreme: bool) -> i32 {
        let o = self.o;

        if !extreme {
            for y in 0..o {
                let ret = self.set(scratch, self.cubepos(0, y, 1), o * o, 1);
                if ret != 0 {
                    return ret;
                }
            }
            for x in 0..o {
                let ret = self.set(scratch, self.cubepos(x, 0, 1), o, 1);
                if ret != 0 {
                    return ret;
                }
            }
        } else {
            for n in 1..=o {
                let ret = self.set(scratch, self.cubepos(0, 0, n), o * o, o);
                if ret != 0 {
                    return ret;
                }
            }
        }
        0
    }

    /// Guesses each digit that the most constrained square could be,
    /// and solves on from there. Returns 0 if the grid is full, -1 if no
    /// guess works, 1 if one does and 2 if more than one.
    fn recurse<U: LatinUser>(&mut self, levels: &Levels, user: &mut U) -> i32 {
        let o = self.o;

        let mut best = None;
        let mut bestcount = o + 1;
        for y in 0..o {
            for x in 0..o {
                if self.grid[y * o + x] == 0 {
                    let count = (1..=o).filter(|&n| self.cube(x, y, n)).count();
                    assert!(count > 1);
                    if count < bestcount {
                        bestcount = count;
                        best = Some((x, y));
                    }
                }
            }
        }
        let Some((x, y)) = best else {
            // Nothing left to guess.
            return 0;
        };

        let ingrid = self.grid.clone();
        let list: Vec<usize> = (1..=o).filter(|&n| self.cube(x, y, n)).collect();
        let mut diff = DIFF_IMPOSSIBLE;

        for n in list {
            let mut outgrid = ingrid.clone();
            outgrid[y * o + x] = n as u8;

            let mut forked = user.fork();
            let ret = match LatinSolver::new(&outgrid, o) {
                Some(mut sub) => {
                    sub.fast_set_from = self.fast_set_from;
                    let ret = match &mut forked {
                        Some(own) => sub.top(levels.recursive, levels, own),
                        None => sub.top(levels.recursive, levels, user),
                    };
                    outgrid = sub.grid;
                    ret
                }
                None => DIFF_IMPOSSIBLE,
            };
            assert!(ret != DIFF_UNFINISHED);

            // The first answer found is the one kept.
            if diff == DIFF_IMPOSSIBLE && ret != DIFF_IMPOSSIBLE {
                self.grid.copy_from_slice(&outgrid);
            }

            if ret == DIFF_AMBIGUOUS {
                diff = DIFF_AMBIGUOUS;
            } else if ret != DIFF_IMPOSSIBLE {
                // A second answer makes two.
                diff = if diff == DIFF_IMPOSSIBLE { levels.recursive } else { DIFF_AMBIGUOUS };
            }

            if diff == DIFF_AMBIGUOUS {
                break;
            }
        }

        if diff == DIFF_IMPOSSIBLE {
            -1
        } else if diff == DIFF_AMBIGUOUS {
            2
        } else {
            1
        }
    }

    fn top<U: LatinUser>(&mut self, maxdiff: i32, levels: &Levels, user: &mut U) -> i32 {
        let o = self.o;
        let mut scratch = Scratch {
            rowmask: Vec::with_capacity(o),
            rowidx: Vec::with_capacity(o),
            colidx: Vec::with_capacity(o),
            number: vec![0; o * o],
            bfsqueue: Vec::with_capacity(o * o),
        };
        let mut diff = levels.simple;
        assert!(maxdiff <= levels.recursive);

        // Each method in turn, easiest first, going back to the start
        // whenever one of them gets anywhere.
        let mut impossible = false;
        'again: loop {
            for i in 0..=maxdiff {
                let mut ret = user.solve(self, i);
                if ret == 0 && i == levels.simple {
                    ret = self.diff_simple();
                }
                if ret == 0 && i == levels.set_0 {
                    ret = self.diff_set(&mut scratch, false);
                }
                if ret == 0 && i == levels.set_1 {
                    ret = self.diff_set(&mut scratch, true);
                }
                if ret == 0 && i == levels.forcing {
                    ret = self.forcing(&mut scratch);
                }

                if ret < 0 {
                    impossible = true;
                    break 'again;
                } else if ret > 0 {
                    diff = diff.max(i);
                    continue 'again;
                }
            }
            break;
        }

        if impossible {
            diff = DIFF_IMPOSSIBLE;
        } else if maxdiff == levels.recursive {
            let nsol = self.recurse(levels, user);
            if nsol < 0 {
                diff = DIFF_IMPOSSIBLE;
            } else if nsol == 1 {
                diff = levels.recursive;
            } else if nsol > 1 {
                diff = DIFF_AMBIGUOUS;
            }
        } else if self.grid.contains(&0) {
            diff = DIFF_UNFINISHED;
        }

        if diff != DIFF_IMPOSSIBLE && diff != DIFF_UNFINISHED && diff != DIFF_AMBIGUOUS && !user.valid(self) {
            diff = DIFF_IMPOSSIBLE;
        }
        diff
    }

    /// Solves as far as methods up to `maxdiff` go. Returns the hardest
    /// level that was needed, or one of `DIFF_IMPOSSIBLE`,
    /// `DIFF_AMBIGUOUS` and `DIFF_UNFINISHED`.
    pub fn solve<U: LatinUser>(&mut self, maxdiff: i32, levels: &Levels, user: &mut U) -> i32 {
        self.top(maxdiff, levels, user)
    }
}

/// Solves a grid in place: see `LatinSolver::solve`.
pub fn latin_solver<U: LatinUser>(
    grid: &mut [u8],
    o: usize,
    maxdiff: i32,
    levels: &Levels,
    user: &mut U,
) -> i32 {
    match LatinSolver::new(grid, o) {
        Some(mut solver) => {
            let diff = solver.solve(maxdiff, levels, user);
            grid[..o * o].copy_from_slice(&solver.grid);
            diff
        }
        None => DIFF_IMPOSSIBLE,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(state: *mut RandomState);
        fn cref_random_upto(state: *mut RandomState, limit: core::ffi::c_ulong) -> core::ffi::c_ulong;
        fn latin_generate(o: c_int, rs: *mut RandomState) -> *mut u8;
        fn latin_generate_rect(w: c_int, h: c_int, rs: *mut RandomState) -> *mut u8;
        fn latin_check(sq: *mut u8, order: c_int) -> bool;
        #[link_name = "latin_solver"]
        fn c_latin_solver(
            grid: *mut u8,
            o: c_int,
            maxdiff: c_int,
            diff_simple: c_int,
            diff_set_0: c_int,
            diff_set_1: c_int,
            diff_forcing: c_int,
            diff_recursive: c_int,
            usersolvers: *const *const c_void,
            valid: *const c_void,
            ctx: *mut c_void,
            ctxnew: *const c_void,
            ctxfree: *const c_void,
        ) -> c_int;
        fn free(p: *mut c_void);
    }

    /// The C's grid and the next random number after it.
    fn c_rect(w: usize, h: usize, square: bool, seed: &[u8]) -> (Vec<u8>, u64) {
        unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let p = if square {
                latin_generate(w as c_int, rs)
            } else {
                latin_generate_rect(w as c_int, h as c_int, rs)
            };
            let out = core::slice::from_raw_parts(p, w * h).to_vec();
            free(p as *mut c_void);
            let next = cref_random_upto(rs, 1 << 20) as u64;
            cref_random_free(rs);
            (out, next)
        }
    }

    #[test]
    fn squares_match_c() {
        for o in [1, 2, 3, 4, 5, 6, 9, 12, 20, 31] {
            for seed in 0..6 {
                let seed = format!("latin{o}s{seed}");
                let mut rs = RandomState::new(seed.as_bytes());
                let ours = super::latin_generate(o, &mut rs);
                assert_eq!((ours, rs.upto(1 << 20)), c_rect(o, o, true, seed.as_bytes()), "{seed}");
            }
        }
    }

    #[test]
    fn rectangles_match_c() {
        for (w, h) in [(2, 5), (5, 2), (6, 6), (9, 4), (4, 9), (1, 7), (12, 10)] {
            for seed in 0..5 {
                let seed = format!("rect{w}x{h}s{seed}");
                let mut rs = RandomState::new(seed.as_bytes());
                let ours = super::latin_generate_rect(w, h, &mut rs);
                assert_eq!((ours, rs.upto(1 << 20)), c_rect(w, h, false, seed.as_bytes()), "{seed}");
            }
        }
    }

    #[test]
    fn squares_are_latin() {
        for o in [1, 2, 5, 8, 13] {
            for seed in 0..5 {
                let mut rs = RandomState::new(format!("check{o}s{seed}").as_bytes());
                let sq = super::latin_generate(o, &mut rs);
                for line in 0..o {
                    let mut row: Vec<u8> = (0..o).map(|x| sq[line * o + x]).collect();
                    let mut col: Vec<u8> = (0..o).map(|y| sq[y * o + line]).collect();
                    row.sort_unstable();
                    col.sort_unstable();
                    let all: Vec<u8> = (1..=o as u8).collect();
                    assert_eq!(row, all);
                    assert_eq!(col, all);
                }
                assert!(latin_counts_ok(&sq, o));
            }
        }
    }

    #[test]
    fn rectangles_repeat_nothing_in_a_line() {
        for (w, h) in [(3, 7), (7, 3), (10, 6)] {
            let mut rs = RandomState::new(format!("rect{w}{h}").as_bytes());
            let rect = super::latin_generate_rect(w, h, &mut rs);
            assert_eq!(rect.len(), w * h);
            for y in 0..h {
                let mut row = rect[y * w..(y + 1) * w].to_vec();
                row.sort_unstable();
                row.dedup();
                assert_eq!(row.len(), w);
            }
            for x in 0..w {
                let mut col: Vec<u8> = (0..h).map(|y| rect[y * w + x]).collect();
                col.sort_unstable();
                col.dedup();
                assert_eq!(col.len(), h);
            }
            assert!(rect.iter().all(|&d| d >= 1 && d as usize <= w.max(h)));
        }
    }

    #[test]
    fn counting_agrees_with_c() {
        let mut rs = RandomState::new(b"counts");
        for _ in 0..200 {
            let o = 1 + rs.upto(5) as usize;
            let mut sq = super::latin_generate(o, &mut rs);
            // Spoil some of them.
            for _ in 0..rs.upto(3) {
                let at = rs.upto((o * o) as _) as usize;
                sq[at] = 1 + rs.upto(o as u64 + 1) as u8;
            }
            let theirs = unsafe { latin_check(sq.as_mut_ptr(), o as c_int) };
            assert_eq!(latin_counts_ok(&sq, o), !theirs, "{sq:?}");
        }
    }

    // ---- Solver ----

    const LEVELS: Levels = Levels { simple: 0, set_0: 1, set_1: 2, forcing: 3, recursive: 4 };

    /// The C's answer for a grid: the difficulty and what it filled in.
    fn c_solve(grid: &[u8], o: usize, maxdiff: i32, levels: &Levels) -> (i32, Vec<u8>) {
        let mut grid = grid.to_vec();
        let none = [core::ptr::null::<c_void>(); 8];
        let diff = unsafe {
            c_latin_solver(
                grid.as_mut_ptr(),
                o as c_int,
                maxdiff,
                levels.simple,
                levels.set_0,
                levels.set_1,
                levels.forcing,
                levels.recursive,
                none.as_ptr(),
                core::ptr::null(),
                core::ptr::null_mut(),
                core::ptr::null(),
                core::ptr::null(),
            )
        };
        (diff, grid)
    }

    fn rust_solve(grid: &[u8], o: usize, maxdiff: i32, levels: &Levels) -> (i32, Vec<u8>) {
        let mut grid = grid.to_vec();
        let diff = latin_solver(&mut grid, o, maxdiff, levels, &mut NoUser);
        (diff, grid)
    }

    /// A Latin square with some of its squares blanked.
    fn holed(o: usize, rs: &mut RandomState, keep_one_in: u64) -> Vec<u8> {
        let mut sq = super::latin_generate(o, rs);
        for d in sq.iter_mut() {
            if rs.upto(keep_one_in as _) != 0 {
                *d = 0;
            }
        }
        sq
    }

    /// A Latin square with squares blanked for as long as there is
    /// still only one way to fill it in.
    fn minimal(o: usize, rs: &mut RandomState) -> Vec<u8> {
        let mut sq = super::latin_generate(o, rs);
        let mut order: Vec<usize> = (0..o * o).collect();
        rs.shuffle(&mut order);
        for i in order {
            let was = sq[i];
            sq[i] = 0;
            if rust_solve(&sq, o, LEVELS.recursive, &LEVELS).0 > LEVELS.recursive {
                sq[i] = was;
            }
        }
        sq
    }

    #[test]
    fn solver_matches_c_on_holed_squares() {
        let mut rs = RandomState::new(b"holes");
        for o in [1, 2, 3, 4, 5, 6, 7, 9] {
            for round in 0..40 {
                let grid = holed(o, &mut rs, 2 + round % 4);
                for maxdiff in 0..=4 {
                    let ours = rust_solve(&grid, o, maxdiff, &LEVELS);
                    assert_eq!(ours, c_solve(&grid, o, maxdiff, &LEVELS), "{o} {grid:?} at {maxdiff}");
                }
            }
        }
    }

    #[test]
    fn solver_matches_c_on_squares_with_one_answer() {
        let mut rs = RandomState::new(b"minimal");
        let mut seen = [0; 13];
        for o in [3, 4, 5, 6, 7, 8] {
            for _ in 0..25 {
                let grid = minimal(o, &mut rs);
                let full = rust_solve(&grid, o, 4, &LEVELS);
                assert!(full.0 <= 4 && latin_counts_ok(&full.1, o));
                for maxdiff in 0..=4 {
                    let ours = rust_solve(&grid, o, maxdiff, &LEVELS);
                    assert_eq!(ours, c_solve(&grid, o, maxdiff, &LEVELS), "{o} {grid:?} at {maxdiff}");
                    seen[ours.0 as usize] += 1;
                    // What gets finished is the one answer.
                    if ours.0 <= 4 {
                        assert_eq!(ours.1, full.1);
                    }
                }
                // One square fewer has more than one answer.
                let mut fewer = grid.clone();
                let at = fewer.iter().position(|&d| d != 0).unwrap();
                fewer[at] = 0;
                let ours = rust_solve(&fewer, o, 4, &LEVELS);
                assert_eq!(ours.0, DIFF_AMBIGUOUS);
                assert_eq!(ours, c_solve(&fewer, o, 4, &LEVELS));
            }
        }
        // Each of these methods was needed for something. (Set
        // elimination on the places of a digit hardly ever is: it has
        // a test of its own below.)
        for diff in [0, 1, 3, 4, DIFF_UNFINISHED] {
            assert!(seen[diff as usize] > 0, "{diff}: {seen:?}");
        }
    }

    #[test]
    fn solver_matches_c_on_grids_with_mistakes() {
        // Change one digit of a holed square: mostly impossible, found
        // out at once or only later.
        let mut rs = RandomState::new(b"mistakes");
        let mut impossible = 0;
        for o in [2, 3, 4, 5, 6, 8] {
            for round in 0..40 {
                let mut grid = holed(o, &mut rs, 2 + round % 3);
                let at = rs.upto((o * o) as _) as usize;
                grid[at] = 1 + rs.upto(o as _) as u8;
                for maxdiff in 0..=4 {
                    let ours = rust_solve(&grid, o, maxdiff, &LEVELS);
                    assert_eq!(ours, c_solve(&grid, o, maxdiff, &LEVELS), "{o} {grid:?} at {maxdiff}");
                    impossible += (ours.0 == DIFF_IMPOSSIBLE) as i32;
                }
            }
        }
        assert!(impossible > 100);
    }

    #[test]
    fn solver_matches_c_with_levels_shared_and_left_out() {
        // As the puzzles use it: Towers has set elimination on digits
        // and forcing at one level, Keen leaves forcing out.
        let towers = Levels { simple: 0, set_0: 1, set_1: 2, forcing: 2, recursive: 3 };
        let keen = Levels { simple: 0, set_0: 1, set_1: 2, forcing: 99, recursive: 3 };
        let late = Levels { simple: 1, set_0: 1, set_1: 3, forcing: 2, recursive: 4 };
        // And with the places of a digit looked at before rows and
        // columns.
        let swapped = Levels { simple: 0, set_0: 2, set_1: 1, forcing: 3, recursive: 4 };
        let mut rs = RandomState::new(b"levels");
        for o in [4, 5, 6, 7] {
            for round in 0..30 {
                let grid =
                    if round % 2 == 0 { holed(o, &mut rs, 3 + round % 3) } else { minimal(o, &mut rs) };
                for levels in [&towers, &keen, &late, &swapped] {
                    for maxdiff in 0..=levels.recursive {
                        let ours = rust_solve(&grid, o, maxdiff, levels);
                        assert_eq!(ours, c_solve(&grid, o, maxdiff, levels), "{o} {grid:?} at {maxdiff}");
                    }
                }
            }
        }
    }

    #[test]
    fn simple_methods_finish_a_square_with_one_gap_a_line() {
        let mut grid = vec![1, 2, 3, 2, 3, 1, 3, 1, 2];
        grid[0] = 0;
        grid[4] = 0;
        grid[8] = 0;
        assert_eq!(rust_solve(&grid, 3, 0, &LEVELS), (0, vec![1, 2, 3, 2, 3, 1, 3, 1, 2]));
    }

    #[test]
    fn an_empty_square_is_ambiguous_or_unfinished() {
        let grid = vec![0; 16];
        assert_eq!(rust_solve(&grid, 4, 3, &LEVELS), (DIFF_UNFINISHED, grid.clone()));
        let (diff, filled) = rust_solve(&grid, 4, 4, &LEVELS);
        assert_eq!(diff, DIFF_AMBIGUOUS);
        // The first answer found is left in the grid.
        assert!(!filled.contains(&0));
        assert!(latin_counts_ok(&filled, 4));
    }

    #[test]
    fn clashing_digits_are_impossible() {
        // In a row: found when the grid is read, and nothing is filled.
        let grid = vec![1, 1, 0, 0, 0, 0, 0, 0, 0];
        assert_eq!(rust_solve(&grid, 3, 4, &LEVELS), (DIFF_IMPOSSIBLE, grid.clone()));
        assert!(LatinSolver::new(&grid, 3).is_none());
        // Not in line, but leaving nothing for a square: found by the
        // solver.
        let grid = vec![1, 2, 0, 0, 0, 3, 0, 0, 0];
        assert_eq!(rust_solve(&grid, 3, 0, &LEVELS).0, DIFF_IMPOSSIBLE);
    }

    fn scratch(o: usize) -> Scratch {
        Scratch {
            rowmask: Vec::new(),
            rowidx: Vec::new(),
            colidx: Vec::new(),
            number: vec![0; o * o],
            bfsqueue: Vec::new(),
        }
    }

    #[test]
    fn sets_confine_the_other_lines() {
        // The 1s of columns 0 and 1 can only go in rows 0 and 1; so the
        // 1s of the other columns cannot.
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        for (x, y) in [(0, 2), (0, 3), (1, 2), (1, 3)] {
            let at = s.cubepos(x, y, 1);
            s.rule_out(at);
        }
        let before = s.cube.clone();
        let mut sc = scratch(4);
        // Nothing to see along rows and columns.
        assert_eq!(s.diff_set(&mut sc, false), 0);
        assert_eq!(s.cube, before);
        assert_eq!(s.diff_set(&mut sc, true), 1);
        for x in 0..4 {
            for y in 0..4 {
                assert_eq!(s.cube(x, y, 1), (x < 2) == (y < 2), "{x},{y}");
                assert!(s.cube(x, y, 2));
            }
        }
        // And nothing more the second time.
        assert_eq!(s.diff_set(&mut sc, true), 0);

        // A column with nowhere left for a digit cannot be.
        let mut s = LatinSolver::new(&[0; 25], 5).unwrap();
        for y in 0..5 {
            let at = s.cubepos(2, y, 4);
            s.rule_out(at);
        }
        assert_eq!(s.diff_set(&mut scratch(5), true), -1);
        // (Its squares still have other digits, so rows and columns
        // show nothing.)
        assert_eq!(s.diff_set(&mut scratch(5), false), 0);

        // The same in one square's digits: two squares of a row that
        // can only be 1 or 2 keep those from the rest of the row.
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        for x in [1, 3] {
            for n in [3, 4] {
                let at = s.cubepos(x, 2, n);
                s.rule_out(at);
            }
        }
        assert_eq!(s.diff_set(&mut scratch(4), false), 1);
        for x in 0..4 {
            for n in 1..=4 {
                assert_eq!(s.cube(x, 2, n), (x % 2 == 1) == (n < 3), "{x} {n}");
                assert!(s.cube(x, 1, n));
            }
        }
    }

    #[test]
    fn a_forcing_chain_rules_out_its_ends() {
        // (0,0) is 1 or 2, (1,0) is 2 or 3, (1,1) is 1 or 3... if (0,0)
        // is 2, then (1,0) is 3 and (1,1) is 1; so either way one of
        // (0,0) and (1,1) is 1, and (0,1), in line with both, is not.
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        let keep = |s: &mut LatinSolver, x: usize, y: usize, a: usize, b: usize| {
            for n in 1..=4 {
                let at = s.cubepos(x, y, n);
                if n != a && n != b {
                    s.rule_out(at);
                }
            }
        };
        keep(&mut s, 0, 0, 1, 2);
        keep(&mut s, 1, 0, 2, 3);
        keep(&mut s, 1, 1, 1, 3);
        let before = s.cube.clone();
        assert_eq!(s.forcing(&mut scratch(4)), 1);
        let changed: Vec<usize> = (0..64).filter(|&i| s.cube[i] != before[i]).collect();
        assert_eq!(changed, [s.cubepos(0, 1, 1)]);
    }

    #[test]
    fn placing_rules_out_the_row_and_column() {
        let mut s = LatinSolver::new(&[0; 9], 3).unwrap();
        s.place(1, 2, 3);
        assert_eq!(s.grid[2 * 3 + 1], 3);
        assert!(s.row[2 * 3 + 2] && s.col[3 + 2]);
        for i in 0..3 {
            assert_eq!(s.cube(1, i, 3), i == 2);
            assert_eq!(s.cube(i, 2, 3), i == 1);
            assert_eq!(s.cube(1, 2, i + 1), i == 2);
        }
        assert!(s.cube(0, 0, 3) && s.cube(2, 1, 1));
    }

    /// A puzzle whose rule is that the top left square is a 2, known
    /// only to its validator; or, with `solves`, to its solver too.
    struct TopLeftTwo {
        solves: bool,
        forks: bool,
        calls: usize,
    }

    impl LatinUser for TopLeftTwo {
        fn solve(&mut self, solver: &mut LatinSolver, level: i32) -> i32 {
            self.calls += 1;
            if !self.solves || level != 1 || solver.grid[0] != 0 {
                return 0;
            }
            if !solver.cube(0, 0, 2) {
                return -1;
            }
            solver.place(0, 0, 2);
            1
        }

        fn valid(&mut self, solver: &LatinSolver) -> bool {
            solver.grid[0] == 2
        }

        fn fork(&self) -> Option<Self> {
            self.forks.then_some(TopLeftTwo { solves: self.solves, forks: true, calls: 0 })
        }
    }

    #[test]
    fn a_puzzle_adds_its_own_rules() {
        // 1 . .    The top left can be 2 or 3 as a Latin square goes.
        // . 1 .
        // . . 1
        let grid = vec![0, 0, 1, 0, 1, 0, 1, 0, 0];
        assert_eq!(rust_solve(&grid, 3, 4, &LEVELS).0, DIFF_AMBIGUOUS);

        // The validator picks one of the two, by guessing.
        for forks in [false, true] {
            let mut user = TopLeftTwo { solves: false, forks, calls: 0 };
            let mut g = grid.clone();
            assert_eq!(latin_solver(&mut g, 3, 4, &LEVELS, &mut user), 4);
            assert_eq!(g, [2, 3, 1, 3, 1, 2, 1, 2, 3]);
            // Without a context of their own, the guesses are followed
            // up in this one.
            assert_eq!(user.calls > 5, !forks);
        }
        // Without guessing it is left unfinished.
        let mut user = TopLeftTwo { solves: false, forks: false, calls: 0 };
        let mut g = grid.clone();
        assert_eq!(latin_solver(&mut g, 3, 3, &LEVELS, &mut user), DIFF_UNFINISHED);
        assert_eq!(g, grid);

        // The puzzle's solver gets there at its own level, and not below.
        let mut user = TopLeftTwo { solves: true, forks: false, calls: 0 };
        let mut g = grid.clone();
        assert_eq!(latin_solver(&mut g, 3, 1, &LEVELS, &mut user), 1);
        assert_eq!(g, [2, 3, 1, 3, 1, 2, 1, 2, 3]);
        let mut g = grid.clone();
        assert_eq!(latin_solver(&mut g, 3, 0, &LEVELS, &mut user), DIFF_UNFINISHED);

        // And says so when its rule cannot be kept.
        let mut g = vec![0, 2, 1, 0, 1, 0, 1, 0, 0];
        assert_eq!(latin_solver(&mut g, 3, 4, &LEVELS, &mut user), DIFF_IMPOSSIBLE);
        // A full grid that breaks the rule is impossible too.
        let mut g = vec![3, 2, 1, 2, 1, 3, 1, 3, 2];
        let mut user = TopLeftTwo { solves: false, forks: false, calls: 0 };
        assert_eq!(latin_solver(&mut g, 3, 0, &LEVELS, &mut user), DIFF_IMPOSSIBLE);
    }

    // ---- Set elimination by matching ----

    /// As `rust_solve`, with set elimination done by matching from
    /// `from` lines up (0 for always).
    fn matching_solve(grid: &[u8], o: usize, maxdiff: i32, levels: &Levels, from: usize) -> (i32, Vec<u8>) {
        let (mut solver, ok) = LatinSolver::new_partial(grid, o);
        if !ok {
            return (DIFF_IMPOSSIBLE, grid.to_vec());
        }
        solver.fast_set_from = from;
        let diff = solver.solve(maxdiff, levels, &mut NoUser);
        (diff, solver.grid)
    }

    /// The same verdict as the C, and the same grid: how far it got, the
    /// answer, or the first of several answers. (Where there is no
    /// answer the grid is whatever was filled in before that was found
    /// out, which nothing uses, and which depends on the steps taken.)
    #[track_caller]
    fn assert_matching_agrees(grid: &[u8], o: usize, maxdiff: i32, levels: &Levels, from: usize) -> i32 {
        let ours = matching_solve(grid, o, maxdiff, levels, from);
        let theirs = c_solve(grid, o, maxdiff, levels);
        assert_eq!(ours.0, theirs.0, "{o} {grid:?} at {maxdiff}");
        if ours.0 != DIFF_IMPOSSIBLE {
            assert_eq!(ours.1, theirs.1, "{o} {grid:?} at {maxdiff}");
        }
        ours.0
    }

    #[test]
    fn matching_reaches_what_the_c_does_on_holed_squares() {
        let mut rs = RandomState::new(b"matching holes");
        for o in [4, 5, 6, 7, 8, 9] {
            for round in 0..60 {
                let grid = holed(o, &mut rs, 2 + round % 4);
                for maxdiff in 0..=4 {
                    assert_matching_agrees(&grid, o, maxdiff, &LEVELS, 0);
                }
            }
        }
    }

    #[test]
    fn matching_reaches_what_the_c_does_on_squares_with_one_answer() {
        let mut rs = RandomState::new(b"matching minimal");
        let mut seen = [0; 13];
        for o in [4, 5, 6, 7, 8, 9] {
            for _ in 0..30 {
                let grid = minimal(o, &mut rs);
                for maxdiff in 0..=4 {
                    seen[assert_matching_agrees(&grid, o, maxdiff, &LEVELS, 0) as usize] += 1;
                }
                // And with a square fewer, the same first answer of several.
                let mut fewer = grid.clone();
                let at = fewer.iter().position(|&d| d != 0).unwrap();
                fewer[at] = 0;
                assert_eq!(assert_matching_agrees(&fewer, o, 4, &LEVELS, 0), DIFF_AMBIGUOUS);
            }
        }
        // Set elimination was what finished some of them, and was not
        // enough for others.
        for diff in [0, 1, 3, 4, DIFF_UNFINISHED] {
            assert!(seen[diff as usize] > 0, "{diff}: {seen:?}");
        }
    }

    #[test]
    fn matching_finds_the_same_grids_impossible() {
        let mut rs = RandomState::new(b"matching mistakes");
        let mut impossible = 0;
        for o in [4, 5, 6, 7, 8, 9] {
            for round in 0..50 {
                let mut grid = holed(o, &mut rs, 2 + round % 3);
                let at = rs.upto((o * o) as _) as usize;
                grid[at] = 1 + rs.upto(o as _) as u8;
                for maxdiff in 0..=4 {
                    impossible +=
                        (assert_matching_agrees(&grid, o, maxdiff, &LEVELS, 0) == DIFF_IMPOSSIBLE) as i32;
                }
            }
        }
        assert!(impossible > 100);
    }

    #[test]
    fn matching_agrees_however_the_levels_are_laid_out() {
        // Sets on lines only, on digits only, both at once.
        let layouts = [
            Levels { simple: 0, set_0: 1, set_1: 9, forcing: 9, recursive: 2 },
            Levels { simple: 0, set_0: 9, set_1: 1, forcing: 9, recursive: 2 },
            Levels { simple: 0, set_0: 1, set_1: 1, forcing: 2, recursive: 3 },
            Levels { simple: 0, set_0: 2, set_1: 1, forcing: 1, recursive: 3 },
        ];
        let mut rs = RandomState::new(b"matching levels");
        for o in [5, 6, 7, 8] {
            for round in 0..20 {
                let grid = if round % 2 == 0 { minimal(o, &mut rs) } else { holed(o, &mut rs, 3) };
                for levels in &layouts {
                    for maxdiff in 0..=levels.recursive {
                        assert_matching_agrees(&grid, o, maxdiff, levels, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn large_squares_match_c_with_matching_as_it_ships() {
        // Orders where the solver goes over to matching by itself. (No
        // guessing here: the C takes too long over it at this size.)
        let mut rs = RandomState::new(b"large");
        let mut used = 0;
        for o in [10, 11, 12, 13] {
            for round in 0..6 {
                let grid = holed(o, &mut rs, 2 + round % 3);
                for maxdiff in 0..=3 {
                    assert_eq!(
                        rust_solve(&grid, o, maxdiff, &LEVELS),
                        c_solve(&grid, o, maxdiff, &LEVELS),
                        "{o} {grid:?} at {maxdiff}"
                    );
                }
                // Was matching what did it? Without it (the threshold
                // out of reach) the answer is the same, so only the
                // count of lines can tell: at least ten unsettled ones.
                let (solver, _) = LatinSolver::new_partial(&grid, o);
                used += (0..o).any(|y| (0..o).filter(|&x| solver.grid[y * o + x] == 0).count() >= 10) as i32;
            }
        }
        assert!(used > 10);
    }

    #[test]
    fn matching_confines_the_other_lines_at_one_go() {
        // As `sets_confine_the_other_lines`: the 1s of columns 0 and 1
        // can only go in rows 0 and 1.
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        s.fast_set_from = 0;
        for (x, y) in [(0, 2), (0, 3), (1, 2), (1, 3)] {
            let at = s.cubepos(x, y, 1);
            s.rule_out(at);
        }
        let mut sc = scratch(4);
        assert_eq!(s.diff_set(&mut sc, false), 0);
        assert_eq!(s.diff_set(&mut sc, true), 1);
        for x in 0..4 {
            for y in 0..4 {
                assert_eq!(s.cube(x, y, 1), (x < 2) == (y < 2), "{x},{y}");
                assert!(s.cube(x, y, 2));
            }
        }
        assert_eq!(s.diff_set(&mut sc, true), 0);

        // Three squares of a row of six that can only be 1, 2 or 3 (two
        // of the three each): the other three squares cannot be any of
        // those. Going through the sets finds this as one set of three;
        // so does matching.
        for from in [0, 99] {
            let mut s = LatinSolver::new(&[0; 36], 6).unwrap();
            s.fast_set_from = from;
            for (x, keep) in [(0, [1, 2]), (2, [2, 3]), (5, [1, 3])] {
                for n in 1..=6 {
                    if !keep.contains(&n) {
                        let at = s.cubepos(x, 4, n);
                        s.rule_out(at);
                    }
                }
            }
            assert_eq!(s.diff_set(&mut scratch(6), false), 1, "from {from}");
            for x in [1, 3, 4] {
                for n in 1..=6 {
                    assert_eq!(s.cube(x, 4, n), n > 3, "from {from}: {x} {n}");
                }
            }
            for x in [0, 2, 5] {
                assert_eq!((1..=6).filter(|&n| s.cube(x, 4, n)).count(), 2);
            }
            assert_eq!(s.diff_set(&mut scratch(6), false), 0);
        }

        // Three squares with two digits between them: no solution.
        let mut s = LatinSolver::new(&[0; 36], 6).unwrap();
        s.fast_set_from = 0;
        for x in [0, 2, 5] {
            for n in 3..=6 {
                let at = s.cubepos(x, 4, n);
                s.rule_out(at);
            }
        }
        assert_eq!(s.diff_set(&mut scratch(6), false), -1);
    }

    #[test]
    fn simple_elimination_takes_lines_in_the_c_order() {
        // Two things to find: the only place for 3 in row 2, and a
        // square with one digit left. The row comes first.
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        for x in 1..4 {
            let at = s.cubepos(x, 2, 3);
            s.rule_out(at);
        }
        for n in 2..=4 {
            let at = s.cubepos(3, 0, n);
            s.rule_out(at);
        }
        assert_eq!(s.diff_simple(), 1);
        assert_eq!(s.grid[2 * 4], 3);
        assert_eq!(s.grid[3], 0);
        assert_eq!(s.diff_simple(), 1);
        assert_eq!(s.grid[3], 1);

        // A digit with no place left in a column cannot be.
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        for y in 0..4 {
            let at = s.cubepos(1, y, 2);
            s.rule_out(at);
        }
        assert_eq!(s.diff_simple(), -1);
        // Ruling out twice counts once.
        let mut s = LatinSolver::new(&[0; 16], 4).unwrap();
        for _ in 0..3 {
            let at = s.cubepos(0, 0, 1);
            s.rule_out(at);
        }
        assert_eq!(s.diff_simple(), 0);
        assert_eq!((1..=4).filter(|&n| s.cube(0, 0, n)).count(), 3);
    }
}
