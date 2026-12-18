//! Port of `solo.c`: Sudoku, with jigsaw blocks, the two diagonals
//! ("X") and Killer cages as options.
//!
//! The grid is `cr` squares each way, where `c` and `r` are the numbers
//! of columns and rows of blocks (so that a block is `r` squares wide
//! and `c` high), or `r` is 1 for a jigsaw of `c` blocks.

use crate::divvy::divvy_rectangle;
use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{self, atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const PREFERRED_TILE_SIZE: i32 = 48;
const FLASH_TIME: f32 = 0.4;

const SYMM_NONE: i32 = 0;
const SYMM_ROT2: i32 = 1;
const SYMM_ROT4: i32 = 2;
const SYMM_REF2: i32 = 3;
const SYMM_REF2D: i32 = 4;
const SYMM_REF4: i32 = 5;
const SYMM_REF4D: i32 = 6;
const SYMM_REF8: i32 = 7;

const DIFF_BLOCK: i32 = 0;
const DIFF_SIMPLE: i32 = 1;
const DIFF_INTERSECT: i32 = 2;
const DIFF_SET: i32 = 3;
const DIFF_EXTREME: i32 = 4;
const DIFF_RECURSIVE: i32 = 5;
const DIFF_AMBIGUOUS: i32 = 6;
const DIFF_IMPOSSIBLE: i32 = 7;

const DIFF_KSINGLE: i32 = 0;
const DIFF_KMINMAX: i32 = 1;
const DIFF_KSUMS: i32 = 2;
const DIFF_KINTERSECT: i32 = 3;

const COL_BACKGROUND: i32 = 0;
const COL_XDIAGONALS: i32 = 1;
const COL_GRID: i32 = 2;
const COL_GRID_BLOCK: i32 = 3;
const COL_CLUE: i32 = 4;
const COL_USER: i32 = 5;
const COL_HIGHLIGHT: i32 = 6;
const COL_ERROR: i32 = 7;
const COL_PENCIL: i32 = 8;
const COL_KILLER: i32 = 9;
const NCOLOURS: usize = 10;

const PREF_PENCIL_KEEP_HIGHLIGHT: usize = 0;

// ----------------------------------------------------------------------
// The ways of making a sum from two, three or four different digits of
// 1 to 9: for each sum, a list of sets of digits, bit `n` for digit `n`.

const MAX_2SUMS: usize = 5;
const MAX_3SUMS: usize = 8;
const MAX_4SUMS: usize = 12;

struct SumBits {
    two: [[u32; MAX_2SUMS]; 18],
    three: [[u32; MAX_3SUMS]; 25],
    four: [[u32; MAX_4SUMS]; 31],
}

const fn find_sum_bits(
    array: &mut [u32],
    mut idx: usize,
    value_left: i32,
    addends_left: i32,
    min_addend: i32,
    bitmask_so_far: u32,
) -> usize {
    let mut i = min_addend;
    while i < value_left {
        let new_bitmask = bitmask_so_far | (1 << i);
        if addends_left == 2 {
            let j = value_left - i;
            if j <= i {
                break;
            }
            if j <= 9 {
                array[idx] = new_bitmask | (1 << j);
                idx += 1;
            }
        } else {
            idx = find_sum_bits(array, idx, value_left - i, addends_left - 1, i + 1, new_bitmask);
        }
        i += 1;
    }
    idx
}

const fn precompute_sum_bits() -> SumBits {
    let mut s =
        SumBits { two: [[0; MAX_2SUMS]; 18], three: [[0; MAX_3SUMS]; 25], four: [[0; MAX_4SUMS]; 31] };
    let mut i = 3;
    while i < 31 {
        if i < 18 {
            find_sum_bits(&mut s.two[i], 0, i as i32, 2, 1, 0);
        }
        if i < 25 {
            find_sum_bits(&mut s.three[i], 0, i as i32, 3, 1, 0);
        }
        find_sum_bits(&mut s.four[i], 0, i as i32, 4, 1, 0);
        i += 1;
    }
    s
}

static SUM_BITS: SumBits = precompute_sum_bits();

// ----------------------------------------------------------------------
// Parameters.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Params {
    /// Columns and rows of blocks, or for a jigsaw `r` is 1 and `c` the
    /// size of the grid (which need not then be composite).
    c: i32,
    r: i32,
    symm: i32,
    diff: i32,
    /// The level of the Killer deductions, which nothing but a preset
    /// sets.
    kdiff: i32,
    /// Every digit in each of the two main diagonals.
    xtype: bool,
    killer: bool,
}

const fn preset(c: i32, r: i32, symm: i32, diff: i32, kdiff: i32, xtype: bool, killer: bool) -> Params {
    Params { c, r, symm, diff, kdiff, xtype, killer }
}

const PRESETS: [(&str, Params); 16] = [
    ("2x2 Trivial", preset(2, 2, SYMM_ROT2, DIFF_BLOCK, DIFF_KMINMAX, false, false)),
    ("2x3 Basic", preset(2, 3, SYMM_ROT2, DIFF_SIMPLE, DIFF_KMINMAX, false, false)),
    ("3x3 Trivial", preset(3, 3, SYMM_ROT2, DIFF_BLOCK, DIFF_KMINMAX, false, false)),
    ("3x3 Basic", preset(3, 3, SYMM_ROT2, DIFF_SIMPLE, DIFF_KMINMAX, false, false)),
    ("3x3 Basic X", preset(3, 3, SYMM_ROT2, DIFF_SIMPLE, DIFF_KMINMAX, true, false)),
    ("3x3 Intermediate", preset(3, 3, SYMM_ROT2, DIFF_INTERSECT, DIFF_KMINMAX, false, false)),
    ("3x3 Advanced", preset(3, 3, SYMM_ROT2, DIFF_SET, DIFF_KMINMAX, false, false)),
    ("3x3 Advanced X", preset(3, 3, SYMM_ROT2, DIFF_SET, DIFF_KMINMAX, true, false)),
    ("3x3 Extreme", preset(3, 3, SYMM_ROT2, DIFF_EXTREME, DIFF_KMINMAX, false, false)),
    ("3x3 Unreasonable", preset(3, 3, SYMM_ROT2, DIFF_RECURSIVE, DIFF_KMINMAX, false, false)),
    ("3x3 Killer", preset(3, 3, SYMM_NONE, DIFF_BLOCK, DIFF_KINTERSECT, false, true)),
    ("9 Jigsaw Basic", preset(9, 1, SYMM_ROT2, DIFF_SIMPLE, DIFF_KMINMAX, false, false)),
    ("9 Jigsaw Basic X", preset(9, 1, SYMM_ROT2, DIFF_SIMPLE, DIFF_KMINMAX, true, false)),
    ("9 Jigsaw Advanced", preset(9, 1, SYMM_ROT2, DIFF_SET, DIFF_KMINMAX, false, false)),
    ("3x4 Basic", preset(3, 4, SYMM_ROT2, DIFF_SIMPLE, DIFF_KMINMAX, false, false)),
    ("4x4 Basic", preset(4, 4, SYMM_ROT2, DIFF_SIMPLE, DIFF_KMINMAX, false, false)),
];

// ----------------------------------------------------------------------
// Blocks: the squares of a grid divided into the blocks of the puzzle,
// or into Killer cages.

#[derive(Clone, Debug)]
struct Blocks {
    /// As in the parameters, for the text format.
    c: i32,
    r: i32,
    /// The block each square is in, or -1.
    whichblock: Vec<i32>,
    /// The squares of each block, in order.
    blocks: Vec<Vec<usize>>,
    /// The most squares a block may have.
    max_nr_squares: usize,
}

impl Blocks {
    fn new(c: i32, r: i32, area: usize, max_nr_squares: usize) -> Blocks {
        Blocks { c, r, whichblock: vec![-1; area], blocks: Vec::new(), max_nr_squares }
    }

    fn nr_blocks(&self) -> usize {
        self.blocks.len()
    }

    /// Numbers the classes of a dsf in the order they are met, as the
    /// blocks.
    fn set_from_dsf(&mut self, dsf: &mut Dsf) {
        let area = self.whichblock.len();
        self.whichblock.fill(-1);
        let mut nb = 0;
        for i in 0..area {
            let j = dsf.canonify(i);
            if self.whichblock[j] < 0 {
                self.whichblock[j] = nb;
                nb += 1;
            }
            self.whichblock[i] = self.whichblock[j];
        }
        self.make_blocks(nb as usize);
    }

    /// Lists the squares of each block from `whichblock`.
    fn make_blocks(&mut self, nr_blocks: usize) {
        self.blocks = vec![Vec::new(); nr_blocks];
        for i in 0..self.whichblock.len() {
            let b = self.whichblock[i] as usize;
            debug_assert!(self.blocks[b].len() < self.max_nr_squares);
            self.blocks[b].push(i);
        }
    }

    /// Makes a new block, the last, of some of the squares of one.
    fn split(&mut self, squares: &[usize]) {
        let previous_block = self.whichblock[squares[0]] as usize;
        let newblock = self.blocks.len();
        debug_assert!(self.blocks[previous_block].len() > squares.len());
        for &sq in squares {
            debug_assert!(self.whichblock[sq] as usize == previous_block);
            self.whichblock[sq] = newblock as i32;
        }
        self.blocks[previous_block].retain(|sq| !squares.contains(sq));
        self.blocks.push(squares.to_vec());
    }

    fn remove(&mut self, b: usize, n: usize) {
        self.whichblock[n] = -1;
        self.blocks[b].retain(|&sq| sq != n);
    }

    /// Joins two blocks as the lower-numbered of them, and moves the
    /// last block into the place of the other.
    fn merge(&mut self, n1: usize, n2: usize) {
        let (n1, n2) = (n1.min(n2), n1.max(n2));
        let moved = core::mem::take(&mut self.blocks[n2]);
        for &sq in &moved {
            self.whichblock[sq] = n1 as i32;
        }
        self.blocks[n1].extend(moved);
        let last = self.blocks.len() - 1;
        if n2 != last {
            let squares = core::mem::take(&mut self.blocks[last]);
            for &sq in &squares {
                self.whichblock[sq] = n2 as i32;
            }
            self.blocks[n2] = squares;
        }
        self.blocks.pop();
    }
}

fn ondiag0(cr: usize, xy: usize) -> bool {
    xy.is_multiple_of(cr + 1)
}

fn ondiag1(cr: usize, xy: usize) -> bool {
    xy.is_multiple_of(cr - 1) && xy > 0 && xy < cr * cr - 1
}

fn diag0(cr: usize, i: usize) -> usize {
    i * (cr + 1)
}

fn diag1(cr: usize, i: usize) -> usize {
    (i + 1) * (cr - 1)
}

// ----------------------------------------------------------------------
// The solver.
//
// It is used to see whether a grid can still be solved as numbers are
// taken from it, and for Solve. The deductions are, in order: a digit
// has one place left in a block; the Killer ones; a digit has one place
// left in a row, a column or a diagonal, or a square has one digit
// left; a digit's places in one region all lie in another, so it goes
// nowhere else in that one; sets of squares in a region with as many
// digits between them; the same with rows against columns for one
// digit, and forcing chains; and, last, guessing.

/// What a caller asks of the solver and what it answers.
#[derive(Clone, Copy, Debug)]
struct Difficulty {
    /// The levels allowed,
    maxdiff: i32,
    maxkdiff: i32,
    /// and the levels reached.
    diff: i32,
    kdiff: i32,
    /// Whether the numbers given led somewhere the C does not expect
    /// to be: it stops the program there, or goes on with nonsense.
    /// Here the puzzle is impossible.
    confused: bool,
    /// Whether to answer as the C does where it is wrong (see the
    /// Killer cages worked out from the others).
    as_the_c: bool,
    /// Whether to look for sets as the C does, by trying every set
    /// there could be (see `Usage::set`).
    plain: bool,
    /// How many times the solver may go back to deduction after a guess
    /// before it gives the puzzle up as one it cannot settle (answered
    /// as more than one solution). The C has no such limit, and nor has
    /// anything here but the making of large jigsaws.
    guess_limit: Option<u32>,
}

impl Difficulty {
    fn new(maxdiff: i32, maxkdiff: i32) -> Difficulty {
        Difficulty {
            maxdiff,
            maxkdiff,
            diff: DIFF_BLOCK,
            kdiff: DIFF_KSINGLE,
            confused: false,
            as_the_c: false,
            plain: false,
            guess_limit: None,
        }
    }
}

struct Usage<'a> {
    cr: usize,
    blocks: &'a Blocks,
    /// The cages, with the squares filled in taken out of them and
    /// their sums, and split where part of one is known to be a cage of
    /// its own.
    kblocks: Option<Blocks>,
    /// Cages that follow from the others: what is left of a row,
    /// column or block when the cages wholly inside it are taken away.
    extra_cages: Vec<Vec<usize>>,
    extra_clues: Vec<u8>,
    /// For each square and digit, whether the digit could go there:
    /// `cube[(y*cr+x)*cr+n-1]`.
    cube: Vec<bool>,
    /// Where the answers are written: the caller's grid.
    grid: &'a mut [u8],
    /// The sum of each cage.
    kclues: Option<Vec<u8>>,
    /// Whether each digit has been placed in each row, column, block
    /// and diagonal (`\` then `/`).
    row: Vec<bool>,
    col: Vec<bool>,
    blk: Vec<bool>,
    diag: Option<Vec<bool>>,
    /// Whether sets are looked for the C's way.
    plain_set: bool,
}

/// Bits for `intersect`: for each row, column and block, which of its
/// squares each other kind shares with it, and (worked out afresh when
/// wanted) where each digit could go in it.
struct Masks {
    cr: usize,
    /// For a row and a block, the squares of the row in the block,
    row_blk: Vec<u32>,
    /// and the squares of the block in the row; the same for columns.
    blk_row: Vec<u32>,
    col_blk: Vec<u32>,
    blk_col: Vec<u32>,
    /// Where each square comes in its block.
    in_blk: Vec<u8>,
    /// For a row, column or block and a digit, the squares of it where
    /// the digit could go.
    row: Vec<u32>,
    col: Vec<u32>,
    blk: Vec<u32>,
}

impl Masks {
    fn new(cr: usize, blocks: &Blocks) -> Masks {
        let mut m = Masks {
            cr,
            row_blk: vec![0; cr * cr],
            blk_row: vec![0; cr * cr],
            col_blk: vec![0; cr * cr],
            blk_col: vec![0; cr * cr],
            in_blk: vec![0; cr * cr],
            row: vec![0; cr * cr],
            col: vec![0; cr * cr],
            blk: vec![0; cr * cr],
        };
        for (b, squares) in blocks.blocks.iter().enumerate() {
            for (i, &xy) in squares.iter().enumerate() {
                let (x, y) = (xy % cr, xy / cr);
                m.in_blk[xy] = i as u8;
                m.row_blk[y * cr + b] |= 1 << x;
                m.blk_row[b * cr + y] |= 1 << i;
                m.col_blk[x * cr + b] |= 1 << y;
                m.blk_col[b * cr + x] |= 1 << i;
            }
        }
        m
    }

    fn places(&mut self, usage: &Usage) {
        let cr = self.cr;
        self.row.fill(0);
        self.col.fill(0);
        self.blk.fill(0);
        for xy in 0..cr * cr {
            let (x, y) = (xy % cr, xy / cr);
            let b = usage.blocks.whichblock[xy] as usize;
            let i = self.in_blk[xy];
            for n in 0..cr {
                if usage.cube[xy * cr + n] {
                    self.row[y * cr + n] |= 1 << x;
                    self.col[x * cr + n] |= 1 << y;
                    self.blk[b * cr + n] |= 1 << i;
                }
            }
        }
    }

    /// Whether `intersect` would rule anything out for two regions,
    /// either way round: given a digit's places in each, and the
    /// squares of each that are in the other. It does when all the
    /// places in one are in the other, and not all those in the other
    /// are in the one.
    fn worth(places1: u32, shared1: u32, places2: u32, shared2: u32) -> bool {
        let (out1, out2) = (places1 & !shared1 != 0, places2 & !shared2 != 0);
        out1 != out2
    }
}

struct Scratch {
    grid: Vec<u8>,
    rowidx: Vec<u8>,
    colidx: Vec<u8>,
    set: Vec<u8>,
    neighbours: Vec<usize>,
    bfsqueue: Vec<usize>,
    indexlist: Vec<usize>,
    indexlist2: Vec<usize>,
}

impl Usage<'_> {
    fn cubepos2(&self, xy: usize, n: usize) -> usize {
        xy * self.cr + n - 1
    }

    fn cubepos(&self, x: usize, y: usize, n: usize) -> usize {
        self.cubepos2(y * self.cr + x, n)
    }

    fn cube(&self, x: usize, y: usize, n: usize) -> bool {
        self.cube[self.cubepos(x, y, n)]
    }

    fn cube2(&self, xy: usize, n: usize) -> bool {
        self.cube[self.cubepos2(xy, n)]
    }

    /// Puts a digit in a square, and rules it out of everywhere else it
    /// can no longer go.
    fn place(&mut self, x: usize, y: usize, n: usize) {
        let cr = self.cr;
        let sqindex = y * cr + x;
        debug_assert!(self.cube(x, y, n));

        for i in 1..=cr {
            if i != n {
                let p = self.cubepos(x, y, i);
                self.cube[p] = false;
            }
        }
        for i in 0..cr {
            if i != y {
                let p = self.cubepos(x, i, n);
                self.cube[p] = false;
            }
        }
        for i in 0..cr {
            if i != x {
                let p = self.cubepos(i, y, n);
                self.cube[p] = false;
            }
        }
        let blocks = self.blocks;
        let bi = blocks.whichblock[sqindex] as usize;
        for &bp in &blocks.blocks[bi] {
            if bp != sqindex {
                let p = self.cubepos2(bp, n);
                self.cube[p] = false;
            }
        }

        self.grid[sqindex] = n as u8;
        self.row[y * cr + n - 1] = true;
        self.col[x * cr + n - 1] = true;
        self.blk[bi * cr + n - 1] = true;

        if self.diag.is_some() {
            if ondiag0(cr, sqindex) {
                for i in 0..cr {
                    if diag0(cr, i) != sqindex {
                        let p = self.cubepos2(diag0(cr, i), n);
                        self.cube[p] = false;
                    }
                }
                if let Some(diag) = &mut self.diag {
                    diag[n - 1] = true;
                }
            }
            if ondiag1(cr, sqindex) {
                for i in 0..cr {
                    if diag1(cr, i) != sqindex {
                        let p = self.cubepos2(diag1(cr, i), n);
                        self.cube[p] = false;
                    }
                }
                if let Some(diag) = &mut self.diag {
                    diag[cr + n - 1] = true;
                }
            }
        }
    }

    /// Of `cr` places in the cube: if just one is possible, and its
    /// square is empty, the digit goes there (+1); if none is, the
    /// puzzle cannot be done (-1).
    fn elim(&mut self, indices: &[usize]) -> i32 {
        let cr = self.cr;
        let mut m = 0;
        let mut fpos = 0;
        for &p in &indices[..cr] {
            if self.cube[p] {
                fpos = p;
                m += 1;
            }
        }
        if m == 1 {
            let n = 1 + fpos % cr;
            let xy = fpos / cr;
            let (x, y) = (xy % cr, xy / cr);
            if self.grid[y * cr + x] == 0 {
                self.place(x, y, n);
                return 1;
            }
        } else if m == 0 {
            return -1;
        }
        0
    }

    /// Two lists of `cr` places, each in order: if every possible place
    /// of the first is in the second too, the places of the second that
    /// are not in the first are ruled out.
    fn intersect(&mut self, indices1: &[usize], indices2: &[usize]) -> bool {
        let cr = self.cr;
        let mut j = 0;
        for &p in &indices1[..cr] {
            while j < cr && indices2[j] < p {
                j += 1;
            }
            if self.cube[p] && !(j < cr && indices2[j] == p) {
                return false;
            }
        }
        let mut ret = false;
        let mut j = 0;
        for &p in &indices2[..cr] {
            while j < cr && indices1[j] < p {
                j += 1;
            }
            if self.cube[p] && (j >= cr || indices1[j] != p) {
                ret = true;
                self.cube[p] = false;
            }
        }
        ret
    }

    /// A `cr` by `cr` matrix of places: looks for a set of columns and
    /// a set of rows with nothing possible where they cross, whose
    /// sizes add up to the size of the matrix (once the rows with one
    /// place left, and those places' columns, are out of it). The other
    /// rows then have nothing in those columns... that is, the rows
    /// outside the set keep only the columns of the set.
    fn set(&mut self, scratch: &mut Scratch, indices: &[usize]) -> i32 {
        let cr = self.cr;
        let Scratch { grid, rowidx, colidx, set, .. } = scratch;

        rowidx[..cr].fill(1);
        colidx[..cr].fill(1);
        for i in 0..cr {
            let (mut count, mut first) = (0, 0);
            for j in 0..cr {
                if self.cube[indices[i * cr + j]] {
                    first = j;
                    count += 1;
                }
            }
            // A row with nothing possible: the puzzle cannot be done.
            if count == 0 {
                return -1;
            }
            if count == 1 {
                rowidx[i] = 0;
                colidx[first] = 0;
            }
        }

        // From flags to lists of the rows and columns left.
        let mut n = 0;
        for i in 0..cr {
            if rowidx[i] != 0 {
                rowidx[n] = i as u8;
                n += 1;
            }
        }
        let mut j = 0;
        for i in 0..cr {
            if colidx[i] != 0 {
                colidx[j] = i as u8;
                j += 1;
            }
        }
        debug_assert!(n == j);

        if !self.plain_set {
            return self.set_by_matching(&rowidx[..n], &colidx[..n], indices);
        }

        for i in 0..n {
            for j in 0..n {
                grid[i * cr + j] = self.cube[indices[rowidx[i] as usize * cr + colidx[j] as usize]] as u8;
            }
        }

        // Every set of columns in turn, counting in binary.
        set[..n].fill(0);
        let mut count = 0;
        loop {
            if count > 1 && count + 1 < n {
                // The rows with nothing in any column of the set.
                let empty =
                    |grid: &[u8], set: &[u8], i: usize| (0..n).all(|j| set[j] == 0 || grid[i * cr + j] == 0);
                let rows = (0..n).filter(|&i| empty(grid, set, i)).count();

                // More of them than there are columns outside the set
                // means digits with too few places between them.
                if rows > n - count {
                    return -1;
                }
                if rows >= n - count {
                    let mut progress = false;
                    for i in 0..n {
                        if !empty(grid, set, i) {
                            for j in 0..n {
                                if set[j] == 0 && grid[i * cr + j] != 0 {
                                    let fpos = indices[rowidx[i] as usize * cr + colidx[j] as usize];
                                    progress = true;
                                    self.cube[fpos] = false;
                                }
                            }
                        }
                    }
                    if progress {
                        return 1;
                    }
                }
            }

            let mut i = n;
            while i > 0 && set[i - 1] != 0 {
                i -= 1;
                set[i] = 0;
                count -= 1;
            }
            if i > 0 {
                i -= 1;
                set[i] = 1;
                count += 1;
            } else {
                break;
            }
        }
        0
    }

    /// What `set` finds, all at once and without trying every set.
    ///
    /// Say the rows are squares and the columns digits. A set of the
    /// kind `set` looks for is some digits that have only as many
    /// squares between them as there are of them, so that those squares
    /// can hold nothing else; and a digit can be ruled out of a square
    /// by such a set exactly when no way of giving every square its own
    /// digit puts it there. So one such way is found, and the squares
    /// are joined where one could take the digit given to another: the
    /// digit can move to it, in some other way of giving them out, only
    /// if the first can be given a digit back along a chain of such
    /// moves, which is to say only if the two are in one loop. Every
    /// digit that could go in a square but belongs to a square not in a
    /// loop with it is ruled out.
    ///
    /// That is everything `set` would rule out here, call after call,
    /// and nothing more (the sets it does not try, of one digit or all
    /// but one, are single places, which simpler deductions have dealt
    /// with before this is reached), so the solver comes to rest in the
    /// same place by either; and the C's time doubles with each square
    /// left in a row, which this one's does not.
    fn set_by_matching(&mut self, rowidx: &[u8], colidx: &[u8], indices: &[usize]) -> i32 {
        let cr = self.cr;
        let n = rowidx.len();
        let mut adj = [0u32; 32];
        for i in 0..n {
            for j in 0..n {
                if self.cube[indices[rowidx[i] as usize * cr + colidx[j] as usize]] {
                    adj[i] |= 1 << j;
                }
            }
        }

        // A column for every row,
        fn give(i: usize, adj: &[u32; 32], row_of: &mut [u8; 32], seen: &mut u32) -> bool {
            loop {
                let free = adj[i] & !*seen;
                if free == 0 {
                    return false;
                }
                let j = free.trailing_zeros() as usize;
                *seen |= 1 << j;
                if row_of[j] == u8::MAX || give(row_of[j] as usize, adj, row_of, seen) {
                    row_of[j] = i as u8;
                    return true;
                }
            }
        }
        let mut row_of = [u8::MAX; 32];
        for i in 0..n {
            let mut seen = 0;
            if !give(i, &adj, &mut row_of, &mut seen) {
                // or there is none: the puzzle cannot be done.
                return -1;
            }
        }

        // The rows each row could take the column of, and then those
        // it could set off a chain of such moves to.
        let mut reach = [0u32; 32];
        for i in 0..n {
            let mut m = adj[i];
            while m != 0 {
                reach[i] |= 1 << row_of[m.trailing_zeros() as usize];
                m &= m - 1;
            }
        }
        for k in 0..n {
            for i in 0..n {
                if reach[i] >> k & 1 != 0 {
                    reach[i] |= reach[k];
                }
            }
        }

        let mut progress = false;
        for i in 0..n {
            let mut m = adj[i];
            while m != 0 {
                let j = m.trailing_zeros() as usize;
                m &= m - 1;
                if reach[row_of[j] as usize] >> i & 1 == 0 {
                    self.cube[indices[rowidx[i] as usize * cr + colidx[j] as usize]] = false;
                    progress = true;
                }
            }
        }
        progress as i32
    }

    /// Forcing chains: from a square with two digits left, suppose one
    /// of them wrong and follow what that forces through squares with
    /// two digits left. If a square at the end of such a chain is
    /// forced to be the digit supposed wrong, then one end or the other
    /// has that digit, and a square in line with both cannot.
    fn forcing(&mut self, scratch: &mut Scratch) -> bool {
        let cr = self.cr;
        let blocks = self.blocks;
        let has_diag = self.diag.is_some();
        let Scratch { grid: number, neighbours, bfsqueue, .. } = scratch;

        for y in 0..cr {
            for x in 0..cr {
                // The two digits, by their sum.
                let (mut count, mut t) = (0, 0);
                for n in 1..=cr {
                    if self.cube(x, y, n) {
                        count += 1;
                        t += n;
                    }
                }
                if count != 2 {
                    continue;
                }

                for n in 1..=cr {
                    if !self.cube(x, y, n) {
                        continue;
                    }
                    let orign = n;
                    number[..cr * cr].fill(cr as u8 + 1);
                    let (mut head, mut tail) = (0, 0);
                    bfsqueue[tail] = y * cr + x;
                    tail += 1;
                    number[y * cr + x] = (t - n) as u8;

                    while head < tail {
                        let sq = bfsqueue[head];
                        head += 1;
                        let (xx, yy) = (sq % cr, sq / cr);
                        let currn = number[sq] as usize;

                        // The squares in line with this one.
                        let mut nneighbours = 0;
                        for yt in 0..cr {
                            neighbours[nneighbours] = yt * cr + xx;
                            nneighbours += 1;
                        }
                        for xt in 0..cr {
                            neighbours[nneighbours] = yy * cr + xt;
                            nneighbours += 1;
                        }
                        for &b in &blocks.blocks[blocks.whichblock[sq] as usize] {
                            neighbours[nneighbours] = b;
                            nneighbours += 1;
                        }
                        if has_diag {
                            if ondiag0(cr, sq) {
                                for i in 0..cr {
                                    neighbours[nneighbours] = diag0(cr, i);
                                    nneighbours += 1;
                                }
                            }
                            if ondiag1(cr, sq) {
                                for i in 0..cr {
                                    neighbours[nneighbours] = diag1(cr, i);
                                    nneighbours += 1;
                                }
                            }
                        }

                        for &nb in &neighbours[..nneighbours] {
                            let (xt, yt) = (nb % cr, nb / cr);

                            // Not been here, and it could hold `currn`.
                            if number[nb] as usize <= cr {
                                continue;
                            }
                            if !self.cube(xt, yt, currn) {
                                continue;
                            }
                            if xt == xx && yt == yy {
                                continue;
                            }

                            // The chain goes on through a square with
                            // two digits left.
                            let (mut cc, mut tt) = (0, 0);
                            for nn in 1..=cr {
                                if self.cube(xt, yt, nn) {
                                    cc += 1;
                                    tt += nn;
                                }
                            }
                            if cc == 2 {
                                bfsqueue[tail] = nb;
                                tail += 1;
                                number[nb] = (tt - currn) as u8;
                            }

                            // And this may be the square to deduce
                            // something of: in line with where the
                            // chain began, when the digit forced out is
                            // the one first supposed wrong.
                            let start = y * cr + x;
                            if currn == orign
                                && (xt == x
                                    || yt == y
                                    || blocks.whichblock[nb] == blocks.whichblock[start]
                                    || (has_diag
                                        && ((ondiag0(cr, nb) && ondiag0(cr, start))
                                            || (ondiag1(cr, nb) && ondiag1(cr, start)))))
                            {
                                let p = self.cubepos(xt, yt, orign);
                                self.cube[p] = false;
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }

    /// For each digit possible in a square of a cage: ruled out if the
    /// least or the most the other squares could hold makes the sum
    /// wrong.
    fn killer_minmax(&mut self, squares: &[usize], clue: u8) -> bool {
        let cr = self.cr;
        let clue = clue as usize;
        let mut ret = false;
        if clue == 0 {
            return false;
        }
        for (i, &x) in squares.iter().enumerate() {
            for n in 1..=cr {
                if !self.cube2(x, n) {
                    continue;
                }
                let (mut maxval, mut minval) = (0, 0);
                for (j, &y) in squares.iter().enumerate() {
                    if i == j {
                        continue;
                    }
                    if let Some(m) = (1..=cr).find(|&m| self.cube2(y, m)) {
                        minval += m;
                    }
                    if let Some(m) = (1..=cr).rev().find(|&m| self.cube2(y, m)) {
                        maxval += m;
                    }
                }
                if maxval + n < clue || minval + n > clue {
                    let p = self.cubepos2(x, n);
                    self.cube[p] = false;
                    ret = true;
                }
            }
        }
        ret
    }

    /// For a cage of two, three or four squares that lies in one
    /// region: a digit that is in no way of making the sum that every
    /// square has a digit for is ruled out. Returns -1 if there is no
    /// such way, and `None` where the C stops the program.
    fn killer_sums(&mut self, squares: &[usize], clue: usize, cage_is_region: bool) -> Option<i32> {
        let cr = self.cr;
        let nsquares = squares.len();

        if clue == 0 {
            return if nsquares == 0 { Some(0) } else { None };
        }
        if nsquares == 0 {
            return Some(-1);
        }
        if !(2..=4).contains(&nsquares) {
            return Some(0);
        }

        if !cage_is_region {
            // (One of the cages worked out from the others: the sums
            // hold only if no digit can be there twice.)
            let x0 = squares[0];
            let blocks = self.blocks;
            let same_row = squares.iter().all(|&x| x / cr == x0 / cr);
            let same_col = squares.iter().all(|&x| x % cr == x0 % cr);
            let same_block = squares.iter().all(|&x| blocks.whichblock[x] == blocks.whichblock[x0]);
            if squares.iter().any(|&x| self.grid[x] != 0) {
                return None;
            }
            if !same_row && !same_col && !same_block {
                return Some(0);
            }
        }

        let sumbits: &[u32] = match nsquares {
            2 => {
                if !(3..=17).contains(&clue) {
                    return Some(-1);
                }
                &SUM_BITS.two[clue]
            }
            3 => {
                if !(6..=24).contains(&clue) {
                    return Some(-1);
                }
                &SUM_BITS.three[clue]
            }
            _ => {
                if !(10..=30).contains(&clue) {
                    return Some(-1);
                }
                &SUM_BITS.four[clue]
            }
        };

        // The ways of making the sum for which every square has at
        // least one of the digits.
        let mut possible_addends = 0u32;
        for &bits in sumbits {
            if bits == 0 {
                break;
            }
            // (A digit larger than the grid has is never ruled out
            // here: the C clears only the bits of digits up to `cr`.)
            let fits = squares.iter().all(|&x| {
                bits >> (cr + 1) != 0 || (1..=cr).any(|n| bits & (1 << n) != 0 && self.cube2(x, n))
            });
            if fits {
                possible_addends |= bits;
            }
        }
        if possible_addends == 0 {
            return Some(-1);
        }

        let mut ret = 0;
        for &x in squares {
            for n in 1..=cr {
                if self.cube2(x, n) && possible_addends & (1 << n) == 0 {
                    let p = self.cubepos2(x, n);
                    self.cube[p] = false;
                    ret = 1;
                }
            }
        }
        Some(ret)
    }

    /// Takes out of a list of squares those that are filled in and the
    /// cages that lie wholly in the list; returns the total of what was
    /// taken out. What is left is in the order of the cages.
    fn filter_whole_cages(&self, squares: &mut Vec<usize>) -> i32 {
        let kblocks = self.kblocks.as_ref().expect("cages");
        let kclues = self.kclues.as_ref().expect("cage sums");
        let mut filtered_sum = 0;

        squares.retain(|&sq| {
            filtered_sum += self.grid[sq] as i32;
            self.grid[sq] == 0
        });

        let mut off = 0;
        for b in 0..kblocks.nr_blocks() {
            if off >= squares.len() {
                break;
            }
            let cage = &kblocks.blocks[b];
            if cage.is_empty() {
                continue;
            }

            // The squares of this cage that are in the list, brought
            // together at `off`.
            let mut matched = 0;
            for &sq in cage {
                if let Some(j) = (off..squares.len()).find(|&j| squares[j] == sq) {
                    squares.swap(off + matched, j);
                    matched += 1;
                }
            }
            if matched != cage.len() {
                off += matched;
                continue;
            }
            squares.drain(off..off + matched);
            filtered_sum += kclues[b] as i32;
        }
        debug_assert!(off == squares.len());
        filtered_sum
    }
}

/// Solves `grid` as far as the levels allowed go, writing what it finds
/// into it, and says in `dlev` how hard that was: the hardest level
/// used, or that there is no solution or more than one.
fn solver(
    cr: usize,
    blocks: &Blocks,
    kblocks: Option<&Blocks>,
    xtype: bool,
    grid: &mut [u8],
    kgrid: Option<&[u8]>,
    dlev: &mut Difficulty,
) {
    // (The C's solver calls itself for each guess, as deep as there are
    // empty squares. Here the guesses in hand are a list, so that a
    // large empty grid does not need a large stack.)
    struct Guess {
        /// The grid as far as deduction took it, and then the first
        /// answer found.
        grid: Vec<u8>,
        /// The same before any answer was written into it.
        ingrid: Vec<u8>,
        sq: usize,
        /// The digits to try there, and how many have been.
        list: Vec<u8>,
        tried: usize,
        diff: i32,
        kdiff: i32,
    }
    let mut guesses: Vec<Guess> = Vec::new();
    let mut cur = grid.to_vec();
    let mut rounds = 0;
    loop {
        if !guesses.is_empty() {
            rounds += 1;
            if dlev.guess_limit.is_some_and(|limit| rounds > limit) {
                // Not settled in the time allowed.
                dlev.diff = DIFF_AMBIGUOUS;
                return;
            }
        }
        if let Some((sq, list)) = solver_once(cr, blocks, kblocks, xtype, &mut cur, kgrid, dlev) {
            let mut next = cur.clone();
            next[sq] = list[0];
            guesses.push(Guess {
                ingrid: cur.clone(),
                grid: cur,
                sq,
                list,
                tried: 1,
                diff: DIFF_IMPOSSIBLE, // no solution found yet
                kdiff: dlev.kdiff,
            });
            cur = next;
            continue;
        }

        // An answer for `cur`: back to the guess it was made for, and
        // to the one that was made for, for as long as they are done.
        loop {
            let Some(g) = guesses.last_mut() else {
                grid.copy_from_slice(&cur);
                return;
            };
            // The first solution found is the one given back.
            if g.diff == DIFF_IMPOSSIBLE && dlev.diff != DIFF_IMPOSSIBLE {
                g.grid.copy_from_slice(&cur);
            }
            if dlev.diff == DIFF_AMBIGUOUS {
                g.diff = DIFF_AMBIGUOUS;
            } else if dlev.diff != DIFF_IMPOSSIBLE {
                // Just one solution that way.
                g.diff = if g.diff == DIFF_IMPOSSIBLE { DIFF_RECURSIVE } else { DIFF_AMBIGUOUS };
            }
            // Two are enough.
            if g.diff != DIFF_AMBIGUOUS && g.tried < g.list.len() {
                cur.copy_from_slice(&g.ingrid);
                cur[g.sq] = g.list[g.tried];
                g.tried += 1;
                break;
            }
            let g = guesses.pop().expect("a guess");
            dlev.diff = g.diff;
            dlev.kdiff = g.kdiff;
            cur = g.grid;
        }
    }
}

/// The solver as far as it goes without guessing. If a guess is wanted
/// and allowed, the square and the digits to try in it are given back
/// (and of `dlev` only the Killer level is set); otherwise `dlev` has
/// the answer.
fn solver_once(
    cr: usize,
    blocks: &Blocks,
    kblocks: Option<&Blocks>,
    xtype: bool,
    grid: &mut [u8],
    kgrid: Option<&[u8]>,
    dlev: &mut Difficulty,
) -> Option<(usize, Vec<u8>)> {
    let mut diff = DIFF_BLOCK;
    let mut kdiff = DIFF_KSINGLE;

    let mut kclues = None;
    if let (Some(kgrid), Some(kblocks)) = (kgrid, kblocks) {
        let mut clues = vec![0u8; cr * cr];
        for (i, cage) in kblocks.blocks.iter().enumerate() {
            for &sq in cage {
                if kgrid[sq] != 0 {
                    clues[i] = kgrid[sq];
                }
            }
            // (`validate_desc` sees to it that every cage has a sum.)
            debug_assert!(clues[i] > 0);
        }
        kclues = Some(clues);
    }

    let mut usage = Usage {
        cr,
        blocks,
        kblocks: kblocks.cloned(),
        extra_cages: Vec::new(),
        extra_clues: Vec::new(),
        cube: vec![true; cr * cr * cr],
        grid,
        kclues,
        row: vec![false; cr * cr],
        col: vec![false; cr * cr],
        blk: vec![false; cr * cr],
        diag: xtype.then(|| vec![false; cr * 2]),
        // (Killer keeps the C's way: its grids are small, and its
        // solver can be in places where the two would differ.)
        plain_set: dlev.plain || kblocks.is_some(),
    };
    let mut masks = Masks::new(cr, blocks);
    let mut scratch = Scratch {
        grid: vec![0; cr * cr],
        rowidx: vec![0; cr],
        colidx: vec![0; cr],
        set: vec![0; cr],
        neighbours: vec![0; 5 * cr],
        bfsqueue: vec![0; cr * cr],
        indexlist: vec![0; cr * cr],
        indexlist2: vec![0; cr],
    };

    'result: {
        // The numbers given.
        for x in 0..cr {
            for y in 0..cr {
                let n = usage.grid[y * cr + x] as usize;
                if n != 0 {
                    if !usage.cube(x, y, n) {
                        diff = DIFF_IMPOSSIBLE;
                        break 'result;
                    }
                    usage.place(x, y, n);
                }
            }
        }

        // Every deduction in turn, from the first again whenever one
        // comes off, until none does.
        'cont: loop {
            macro_rules! elim {
                ($level:expr) => {{
                    let ret = usage.elim(&scratch.indexlist);
                    if ret < 0 {
                        diff = DIFF_IMPOSSIBLE;
                        break 'result;
                    } else if ret > 0 {
                        diff = diff.max($level);
                        continue 'cont;
                    }
                }};
            }
            macro_rules! intersect {
                () => {{
                    if usage.intersect(&scratch.indexlist, &scratch.indexlist2)
                        || usage.intersect(&scratch.indexlist2, &scratch.indexlist)
                    {
                        diff = diff.max(DIFF_INTERSECT);
                        continue 'cont;
                    }
                }};
            }
            macro_rules! set {
                ($level:expr) => {{
                    let indexlist = core::mem::take(&mut scratch.indexlist);
                    let ret = usage.set(&mut scratch, &indexlist);
                    scratch.indexlist = indexlist;
                    if ret < 0 {
                        diff = DIFF_IMPOSSIBLE;
                        break 'result;
                    } else if ret > 0 {
                        diff = diff.max($level);
                        continue 'cont;
                    }
                }};
            }

            // A digit with one place left in a block.
            for b in 0..cr {
                for n in 1..=cr {
                    if !usage.blk[b * cr + n - 1] {
                        for i in 0..cr {
                            scratch.indexlist[i] = usage.cubepos2(blocks.blocks[b][i], n);
                        }
                        elim!(DIFF_BLOCK);
                    }
                }
            }

            if usage.kclues.is_some() {
                let mut changed = false;

                // The squares filled in come out of their cages, and
                // off the sums; and what is in a cage is nowhere else
                // in it.
                let nr = usage.kblocks.as_ref().unwrap().nr_blocks();
                for b in 0..nr {
                    let mut i = usage.kblocks.as_ref().unwrap().blocks[b].len();
                    while i > 0 {
                        i -= 1;
                        let x = usage.kblocks.as_ref().unwrap().blocks[b][i];
                        let t = usage.grid[x];
                        if t == 0 {
                            continue;
                        }
                        usage.kblocks.as_mut().unwrap().remove(b, x);
                        let kclues = usage.kclues.as_mut().unwrap();
                        if t > kclues[b] {
                            diff = DIFF_IMPOSSIBLE;
                            break 'result;
                        }
                        kclues[b] -= t;
                        for k in 0..usage.kblocks.as_ref().unwrap().blocks[b].len() {
                            let sq = usage.kblocks.as_ref().unwrap().blocks[b][k];
                            let p = usage.cubepos2(sq, t as usize);
                            usage.cube[p] = false;
                        }
                    }
                }

                // A cage of one square is its sum.
                for b in 0..nr {
                    let cage = &usage.kblocks.as_ref().unwrap().blocks[b];
                    if cage.len() == 1 {
                        let sq = cage[0];
                        let v = usage.kclues.as_ref().unwrap()[b] as usize;
                        if v < 1 || v > cr {
                            diff = DIFF_IMPOSSIBLE;
                            break 'result;
                        }
                        let (x, y) = (sq % cr, sq / cr);
                        if !usage.cube(x, y, v) {
                            diff = DIFF_IMPOSSIBLE;
                            break 'result;
                        }
                        usage.place(x, y, v);
                        changed = true;
                    }
                }
                if changed {
                    kdiff = kdiff.max(DIFF_KSINGLE);
                    continue 'cont;
                }
            }

            if dlev.maxkdiff >= DIFF_KINTERSECT && usage.kclues.is_some() {
                let mut changed = false;

                // Every row, column and block has the same total. Take
                // away the cages that lie wholly inside one, and what
                // is left is a cage too, with what is left of the
                // total: part of a real cage, which is then split, or
                // squares of several.
                usage.extra_cages.clear();
                usage.extra_clues.clear();
                for i in 0..3 {
                    for n in 0..cr {
                        let mut extra_list: Vec<usize> = match i {
                            0 => (0..cr).map(|k| n * cr + k).collect(),
                            1 => (0..cr).map(|k| k * cr + n).collect(),
                            _ => blocks.blocks[n].clone(),
                        };
                        let mut sum = (cr * (cr + 1) / 2) as i32;
                        sum -= usage.filter_whole_cages(&mut extra_list);
                        let nsquares = extra_list.len();
                        if nsquares == cr || nsquares == 0 {
                            continue;
                        }
                        if sum <= 0 {
                            // The cages inside come to the whole total
                            // or more: impossible. The C means to say
                            // so when it may guess, but then returns
                            // the level it had got to, as if this
                            // branch were solved (and when it may not
                            // guess it stops the program). The
                            // generator needs the same answers as the
                            // C to make the same puzzles.
                            dlev.confused = true;
                            if !(dlev.as_the_c && dlev.maxdiff >= DIFF_RECURSIVE) {
                                diff = DIFF_IMPOSSIBLE;
                            }
                            break 'result;
                        }
                        if nsquares == 1 {
                            if sum as usize > cr {
                                diff = DIFF_IMPOSSIBLE;
                                break 'result;
                            }
                            let (x, y) = (extra_list[0] % cr, extra_list[0] / cr);
                            if !usage.cube(x, y, sum as usize) {
                                diff = DIFF_IMPOSSIBLE;
                                break 'result;
                            }
                            usage.place(x, y, sum as usize);
                            changed = true;
                        }
                        let kblocks = usage.kblocks.as_mut().unwrap();
                        let b = kblocks.whichblock[extra_list[0]];
                        if extra_list.iter().all(|&sq| kblocks.whichblock[sq] == b) {
                            let b = b as usize;
                            if kblocks.blocks[b].len() <= nsquares {
                                dlev.confused = true;
                                diff = DIFF_IMPOSSIBLE;
                                break 'result;
                            }
                            kblocks.split(&extra_list);
                            let kclues = usage.kclues.as_mut().unwrap();
                            let last = kblocks.nr_blocks() - 1;
                            if last >= kclues.len() {
                                kclues.resize(last + 1, 0);
                            }
                            kclues[last] = sum as u8;
                            kclues[b] = kclues[b].wrapping_sub(sum as u8);
                        } else {
                            usage.extra_cages.push(extra_list);
                            usage.extra_clues.push(sum as u8);
                        }
                    }
                }
                if changed {
                    kdiff = kdiff.max(DIFF_KINTERSECT);
                    continue 'cont;
                }
            }

            // The least and the most the rest of a cage can come to.
            if dlev.maxkdiff >= DIFF_KMINMAX && usage.kclues.is_some() {
                let mut changed = false;
                for b in 0..usage.kblocks.as_ref().unwrap().nr_blocks() {
                    let cage = core::mem::take(&mut usage.kblocks.as_mut().unwrap().blocks[b]);
                    let clue = usage.kclues.as_ref().unwrap()[b];
                    changed |= usage.killer_minmax(&cage, clue);
                    usage.kblocks.as_mut().unwrap().blocks[b] = cage;
                }
                for b in 0..usage.extra_cages.len() {
                    let cage = core::mem::take(&mut usage.extra_cages[b]);
                    let clue = usage.extra_clues[b];
                    changed |= usage.killer_minmax(&cage, clue);
                    usage.extra_cages[b] = cage;
                }
                if changed {
                    kdiff = kdiff.max(DIFF_KMINMAX);
                    continue 'cont;
                }
            }

            // The digits that can make a cage's sum.
            if dlev.maxkdiff >= DIFF_KSUMS && usage.kclues.is_some() {
                let mut changed = false;
                for b in 0..usage.kblocks.as_ref().unwrap().nr_blocks() {
                    let cage = core::mem::take(&mut usage.kblocks.as_mut().unwrap().blocks[b]);
                    let clue = usage.kclues.as_ref().unwrap()[b] as usize;
                    let ret = usage.killer_sums(&cage, clue, true);
                    usage.kblocks.as_mut().unwrap().blocks[b] = cage;
                    match ret {
                        Some(0) => {}
                        Some(1) => {
                            changed = true;
                            kdiff = kdiff.max(DIFF_KSUMS);
                        }
                        Some(_) => {
                            diff = DIFF_IMPOSSIBLE;
                            break 'result;
                        }
                        None => {
                            dlev.confused = true;
                            diff = DIFF_IMPOSSIBLE;
                            break 'result;
                        }
                    }
                }
                for b in 0..usage.extra_cages.len() {
                    let cage = core::mem::take(&mut usage.extra_cages[b]);
                    let clue = usage.extra_clues[b] as usize;
                    let ret = usage.killer_sums(&cage, clue, false);
                    usage.extra_cages[b] = cage;
                    match ret {
                        Some(0) => {}
                        Some(1) => {
                            changed = true;
                            kdiff = kdiff.max(DIFF_KSUMS);
                        }
                        Some(_) => {
                            diff = DIFF_IMPOSSIBLE;
                            break 'result;
                        }
                        None => {
                            dlev.confused = true;
                            diff = DIFF_IMPOSSIBLE;
                            break 'result;
                        }
                    }
                }
                if changed {
                    continue 'cont;
                }
            }

            if dlev.maxdiff <= DIFF_BLOCK {
                break;
            }

            // A digit with one place left in a row,
            for y in 0..cr {
                for n in 1..=cr {
                    if !usage.row[y * cr + n - 1] {
                        for x in 0..cr {
                            scratch.indexlist[x] = usage.cubepos(x, y, n);
                        }
                        elim!(DIFF_SIMPLE);
                    }
                }
            }
            // a column,
            for x in 0..cr {
                for n in 1..=cr {
                    if !usage.col[x * cr + n - 1] {
                        for y in 0..cr {
                            scratch.indexlist[y] = usage.cubepos(x, y, n);
                        }
                        elim!(DIFF_SIMPLE);
                    }
                }
            }
            // or a diagonal.
            if usage.diag.is_some() {
                for n in 1..=cr {
                    if !usage.diag.as_ref().unwrap()[n - 1] {
                        for i in 0..cr {
                            scratch.indexlist[i] = usage.cubepos2(diag0(cr, i), n);
                        }
                        elim!(DIFF_SIMPLE);
                    }
                }
                for n in 1..=cr {
                    if !usage.diag.as_ref().unwrap()[cr + n - 1] {
                        for i in 0..cr {
                            scratch.indexlist[i] = usage.cubepos2(diag1(cr, i), n);
                        }
                        elim!(DIFF_SIMPLE);
                    }
                }
            }

            // A square with one digit left.
            for x in 0..cr {
                for y in 0..cr {
                    if usage.grid[y * cr + x] == 0 {
                        for n in 1..=cr {
                            scratch.indexlist[n - 1] = usage.cubepos(x, y, n);
                        }
                        elim!(DIFF_SIMPLE);
                    }
                }
            }

            if dlev.maxdiff <= DIFF_SIMPLE {
                break;
            }

            // (Where each digit could still go in each row, column and
            // block, as bits, to pass over the pairs below for which
            // `intersect` would find nothing to do: nearly all of them.)
            masks.places(&usage);

            // Rows against blocks,
            for y in 0..cr {
                for b in 0..cr {
                    for n in 1..=cr {
                        if usage.row[y * cr + n - 1] || usage.blk[b * cr + n - 1] {
                            continue;
                        }
                        if !Masks::worth(
                            masks.row[y * cr + n - 1],
                            masks.row_blk[y * cr + b],
                            masks.blk[b * cr + n - 1],
                            masks.blk_row[b * cr + y],
                        ) {
                            continue;
                        }
                        for i in 0..cr {
                            scratch.indexlist[i] = usage.cubepos(i, y, n);
                            scratch.indexlist2[i] = usage.cubepos2(blocks.blocks[b][i], n);
                        }
                        intersect!();
                    }
                }
            }
            // columns against blocks,
            for x in 0..cr {
                for b in 0..cr {
                    for n in 1..=cr {
                        if usage.col[x * cr + n - 1] || usage.blk[b * cr + n - 1] {
                            continue;
                        }
                        if !Masks::worth(
                            masks.col[x * cr + n - 1],
                            masks.col_blk[x * cr + b],
                            masks.blk[b * cr + n - 1],
                            masks.blk_col[b * cr + x],
                        ) {
                            continue;
                        }
                        for i in 0..cr {
                            scratch.indexlist[i] = usage.cubepos(x, i, n);
                            scratch.indexlist2[i] = usage.cubepos2(blocks.blocks[b][i], n);
                        }
                        intersect!();
                    }
                }
            }
            // and the diagonals against blocks.
            if usage.diag.is_some() {
                for b in 0..cr {
                    for n in 1..=cr {
                        if usage.diag.as_ref().unwrap()[n - 1] || usage.blk[b * cr + n - 1] {
                            continue;
                        }
                        for i in 0..cr {
                            scratch.indexlist[i] = usage.cubepos2(diag0(cr, i), n);
                            scratch.indexlist2[i] = usage.cubepos2(blocks.blocks[b][i], n);
                        }
                        intersect!();
                    }
                }
                for b in 0..cr {
                    for n in 1..=cr {
                        if usage.diag.as_ref().unwrap()[cr + n - 1] || usage.blk[b * cr + n - 1] {
                            continue;
                        }
                        for i in 0..cr {
                            scratch.indexlist[i] = usage.cubepos2(diag1(cr, i), n);
                            scratch.indexlist2[i] = usage.cubepos2(blocks.blocks[b][i], n);
                        }
                        intersect!();
                    }
                }
            }

            if dlev.maxdiff <= DIFF_INTERSECT {
                break;
            }

            // Sets, in a block,
            for b in 0..cr {
                for i in 0..cr {
                    for n in 1..=cr {
                        scratch.indexlist[i * cr + n - 1] = usage.cubepos2(blocks.blocks[b][i], n);
                    }
                }
                set!(DIFF_SET);
            }
            // a row,
            for y in 0..cr {
                for x in 0..cr {
                    for n in 1..=cr {
                        scratch.indexlist[x * cr + n - 1] = usage.cubepos(x, y, n);
                    }
                }
                set!(DIFF_SET);
            }
            // a column,
            for x in 0..cr {
                for y in 0..cr {
                    for n in 1..=cr {
                        scratch.indexlist[y * cr + n - 1] = usage.cubepos(x, y, n);
                    }
                }
                set!(DIFF_SET);
            }
            // or a diagonal.
            if usage.diag.is_some() {
                for i in 0..cr {
                    for n in 1..=cr {
                        scratch.indexlist[i * cr + n - 1] = usage.cubepos2(diag0(cr, i), n);
                    }
                }
                set!(DIFF_SET);
                for i in 0..cr {
                    for n in 1..=cr {
                        scratch.indexlist[i * cr + n - 1] = usage.cubepos2(diag1(cr, i), n);
                    }
                }
                set!(DIFF_SET);
            }

            if dlev.maxdiff <= DIFF_SET {
                break;
            }

            // Sets of rows against columns, for one digit.
            for n in 1..=cr {
                for y in 0..cr {
                    for x in 0..cr {
                        scratch.indexlist[y * cr + x] = usage.cubepos(x, y, n);
                    }
                }
                set!(DIFF_EXTREME);
            }

            if usage.forcing(&mut scratch) {
                diff = diff.max(DIFF_EXTREME);
                continue 'cont;
            }

            break;
        }

        if dlev.maxdiff >= DIFF_RECURSIVE {
            // Guessing: each digit that could go in one of the squares
            // with the fewest left.
            let mut best = None;
            let mut bestcount = cr + 1;
            for y in 0..cr {
                for x in 0..cr {
                    if usage.grid[y * cr + x] == 0 {
                        let count = (1..=cr).filter(|&n| usage.cube(x, y, n)).count();
                        debug_assert!(count > 1);
                        if count < bestcount {
                            bestcount = count;
                            best = Some((x, y));
                        }
                    }
                }
            }

            if let Some((x, y)) = best {
                let list: Vec<u8> = (1..=cr).filter(|&n| usage.cube(x, y, n)).map(|n| n as u8).collect();
                dlev.kdiff = kdiff;
                return Some((y * cr + x, list));
            }
        } else if usage.grid.contains(&0) {
            // Not allowed to guess, and not finished.
            diff = DIFF_IMPOSSIBLE;
        }
    }

    dlev.diff = diff;
    dlev.kdiff = kdiff;
    None
}

// ----------------------------------------------------------------------
// A filled grid, made by backtracking: the square with the fewest
// digits left is filled with each of them in a random order.

#[derive(Clone, Copy)]
struct GridgenCoord {
    x: usize,
    y: usize,
    /// A random number, to choose between squares with as few digits
    /// left as each other.
    r: i32,
}

struct GridgenUsage<'a> {
    cr: usize,
    blocks: &'a Blocks,
    kblocks: Option<&'a Blocks>,
    grid: &'a mut [u8],
    /// For each row, column, block, cage and diagonal, bit `n` if
    /// digit `n` is in it.
    row: Vec<u32>,
    col: Vec<u32>,
    blk: Vec<u32>,
    cge: Vec<u32>,
    diag: Option<[u32; 2]>,
    /// The empty squares.
    spaces: Vec<GridgenCoord>,
    nspaces: usize,
}

impl GridgenUsage<'_> {
    fn toggle(&mut self, x: usize, y: usize, n: u8, on: bool) {
        let cr = self.cr;
        let sq = y * cr + x;
        let bit = 1u32 << n;
        let set = |v: &mut u32| {
            if on {
                *v |= bit;
            } else {
                *v &= !bit;
            }
        };
        set(&mut self.row[y]);
        set(&mut self.col[x]);
        set(&mut self.blk[self.blocks.whichblock[sq] as usize]);
        if let Some(kblocks) = self.kblocks {
            set(&mut self.cge[kblocks.whichblock[sq] as usize]);
        }
        if let Some(diag) = &mut self.diag {
            if ondiag0(cr, sq) {
                set(&mut diag[0]);
            }
            if ondiag1(cr, sq) {
                set(&mut diag[1]);
            }
        }
        self.grid[sq] = if on { n } else { 0 };
    }

    fn used(&self, x: usize, y: usize) -> u32 {
        let cr = self.cr;
        let sq = y * cr + x;
        let mut used = self.row[y] | self.col[x] | self.blk[self.blocks.whichblock[sq] as usize];
        if let Some(kblocks) = self.kblocks {
            used |= self.cge[kblocks.whichblock[sq] as usize];
        }
        if let Some(diag) = &self.diag {
            if ondiag0(cr, sq) {
                used |= diag[0];
            }
            if ondiag1(cr, sq) {
                used |= diag[1];
            }
        }
        used
    }

    /// Fills the rest of the grid, if it can within `steps` squares
    /// tried.
    fn real(&mut self, rs: &mut RandomState, steps: &mut i32) -> bool {
        let cr = self.cr;
        if self.nspaces == 0 {
            return true;
        }
        if *steps <= 0 {
            return false;
        }
        *steps -= 1;

        // The square with the fewest digits left.
        let all = ((1u64 << (cr + 1)) - 2) as u32;
        let mut bestm = cr + 1;
        let mut bestr = 0;
        let mut used = !0u32;
        let (mut i, mut sx, mut sy) = (0, 0, 0);
        for j in 0..self.nspaces {
            let GridgenCoord { x, y, r } = self.spaces[j];
            let used_xy = self.used(x, y);
            let m = (!used_xy & all).count_ones() as usize;
            if m < bestm || (m == bestm && r < bestr) {
                bestm = m;
                bestr = r;
                sx = x;
                sy = y;
                i = j;
                used = used_xy;
            }
        }

        // It goes to the end of the list, where it is out of the way
        // while it is filled.
        let last = self.nspaces - 1;
        self.spaces.swap(i, last);

        let mut digits: Vec<i32> = (1..=cr as i32).filter(|&n| used & (1 << n) == 0).collect();
        rs.shuffle(&mut digits);

        for &n in &digits {
            self.toggle(sx, sy, n as u8, true);
            self.nspaces -= 1;
            if self.real(rs, steps) {
                return true;
            }
            self.toggle(sx, sy, n as u8, false);
            self.nspaces += 1;
        }
        false
    }
}

/// Fills `grid` with a random solution, or gives up after `maxsteps`.
fn gridgen(
    cr: usize,
    blocks: &Blocks,
    kblocks: Option<&Blocks>,
    xtype: bool,
    grid: &mut [u8],
    rs: &mut RandomState,
    mut maxsteps: i32,
) -> bool {
    grid.fill(0);

    // The top row is the digits in a random order: they are all
    // different, so this only chooses their names.
    let mut top: Vec<u8> = (1..=cr as u8).collect();
    rs.shuffle(&mut top);

    let mut usage = GridgenUsage {
        cr,
        blocks,
        kblocks,
        grid,
        row: vec![0; cr],
        col: vec![0; cr],
        blk: vec![0; cr],
        cge: vec![0; kblocks.map_or(0, Blocks::nr_blocks)],
        diag: xtype.then_some([0; 2]),
        spaces: Vec::with_capacity(cr * cr),
        nspaces: 0,
    };
    for (x, &n) in top.iter().enumerate() {
        usage.toggle(x, 0, n, true);
    }
    for y in 1..cr {
        for x in 0..cr {
            usage.spaces.push(GridgenCoord { x, y, r: rs.bits(31) as i32 });
        }
    }
    usage.nspaces = usage.spaces.len();

    usage.real(rs, &mut maxsteps)
}

/// The largest jigsaw whose grid is filled the C's way. `gridgen` takes
/// the square with the fewest digits left and never asks whether some
/// digit has nowhere left to go in a row, a column or a block; among
/// the crooked blocks of a jigsaw it mostly finds that out far too
/// late, runs out of steps, and has the blocks drawn again. Most
/// jigsaws of 12 take a few hundred goes, about a second in all; one of
/// 14 can take a quarter of a minute, and it gets worse fast. Above
/// this size `fill_jigsaw` is used instead (unless the original
/// generators are asked for), so the puzzles made are not the C's.
const JIGSAW_AS_THE_C: usize = 12;

/// Fills `grid` with a random solution for a large jigsaw, or gives up
/// (so that other blocks are drawn), which it seldom has to.
///
/// No search that puts digits in one at a time gets far with large
/// crooked blocks: what a digit here rules out over there is settled by
/// whole groups of blocks and rows together, which no rule about one
/// row, column or block sees, so a search is led a long way down ways
/// with no end. This works the other way round. Every block is given
/// each digit once, anywhere, and then two squares of a block change
/// places, over and over, whenever that leaves no more digits repeated
/// in the rows and columns than before, and now and then when it leaves
/// one or two more, so as not to stick. The square moved is always one
/// that repeats a digit of its row or column. Blocks that large have
/// solutions in plenty, and this walks into one.
fn fill_jigsaw(cr: usize, blocks: &Blocks, xtype: bool, grid: &mut [u8], rs: &mut RandomState) -> bool {
    fill_jigsaw_with(cr, blocks, xtype, grid, rs, fill_odds(cr), FILL_MOVES * cr * cr)
}

/// For a large jigsaw that is to need guessing: how many times the
/// solver may go back to deduction after a guess while one number is
/// tried. All the numbers are tried with the first, which is quick and
/// usually finds one; only if none can go, with the next.
const GUESS_ROUNDS: [u32; 3] = [4, 16, 64];

/// How seldom `fill_jigsaw` takes a step that adds a repeated digit: one
/// time in this many, and one in this many squared for a step that adds
/// two. Too often and it never settles, too seldom and it sticks; the
/// larger the grid, the seldomer does best.
fn fill_odds(cr: usize) -> usize {
    cr * cr / 8
}

/// How many steps `fill_jigsaw` takes for each square of the grid before
/// it asks for other blocks.
const FILL_MOVES: usize = 20000;

fn fill_jigsaw_with(
    cr: usize,
    blocks: &Blocks,
    xtype: bool,
    grid: &mut [u8],
    rs: &mut RandomState,
    odds: usize,
    max_moves: usize,
) -> bool {
    let area = cr * cr;
    let stride = cr + 1;

    // The lines no digit may repeat in: rows, columns, and the diagonals
    // of an X puzzle.
    let mut lines: Vec<Vec<usize>> = Vec::new();
    for y in 0..cr {
        lines.push((0..cr).map(|x| y * cr + x).collect());
    }
    for x in 0..cr {
        lines.push((0..cr).map(|y| y * cr + x).collect());
    }
    if xtype {
        lines.push((0..cr).map(|i| diag0(cr, i)).collect());
        lines.push((0..cr).map(|i| diag1(cr, i)).collect());
    }
    let mut lines_of = vec![Vec::new(); area];
    for (l, squares) in lines.iter().enumerate() {
        for &sq in squares {
            lines_of[sq].push(l);
        }
    }

    for block in &blocks.blocks {
        let mut digits: Vec<u8> = (1..=cr as u8).collect();
        rs.shuffle(&mut digits);
        for (&sq, d) in block.iter().zip(digits) {
            grid[sq] = d;
        }
    }

    // How many of each digit each line holds, how many digits too many
    // that makes in the line, and in all.
    let mut count = vec![0u16; lines.len() * stride];
    let mut surplus = vec![0i32; lines.len()];
    let mut cost = 0;
    for sq in 0..area {
        for &l in &lines_of[sq] {
            let c = &mut count[l * stride + grid[sq] as usize];
            if *c > 0 {
                surplus[l] += 1;
                cost += 1;
            }
            *c += 1;
        }
    }

    // Takes a digit out of the lines of a square, or puts one in, and
    // says what that does to the cost.
    fn shift(
        lines_of: &[Vec<usize>],
        count: &mut [u16],
        surplus: &mut [i32],
        stride: usize,
        sq: usize,
        digit: u8,
        put: bool,
    ) -> i32 {
        let mut d = 0;
        for &l in &lines_of[sq] {
            let c = &mut count[l * stride + digit as usize];
            if put {
                if *c > 0 {
                    surplus[l] += 1;
                    d += 1;
                }
                *c += 1;
            } else {
                *c -= 1;
                if *c > 0 {
                    surplus[l] -= 1;
                    d -= 1;
                }
            }
        }
        d
    }

    let mut moves = 0;
    while cost > 0 {
        if moves >= max_moves {
            return false;
        }
        moves += 1;

        // A square that repeats a digit of one of its lines,
        let l = loop {
            let l = rs.upto(lines.len() as _) as usize;
            if surplus[l] > 0 {
                break l;
            }
        };
        let p = loop {
            let sq = lines[l][rs.upto(cr as _) as usize];
            if count[l * stride + grid[sq] as usize] > 1 {
                break sq;
            }
        };
        // and another of its block to change places with.
        let q = blocks.blocks[blocks.whichblock[p] as usize][rs.upto(cr as _) as usize];
        if p == q {
            continue;
        }

        let (dp, dq) = (grid[p], grid[q]);
        let mut d = 0;
        d += shift(&lines_of, &mut count, &mut surplus, stride, p, dp, false);
        d += shift(&lines_of, &mut count, &mut surplus, stride, q, dq, false);
        d += shift(&lines_of, &mut count, &mut surplus, stride, p, dq, true);
        d += shift(&lines_of, &mut count, &mut surplus, stride, q, dp, true);
        let accept =
            d <= 0 || (d == 1 && rs.upto(odds as _) == 0) || (d == 2 && rs.upto((odds * odds) as _) == 0);
        if accept {
            grid.swap(p, q);
            cost += d;
        } else {
            shift(&lines_of, &mut count, &mut surplus, stride, p, dq, false);
            shift(&lines_of, &mut count, &mut surplus, stride, q, dp, false);
            shift(&lines_of, &mut count, &mut surplus, stride, p, dp, true);
            shift(&lines_of, &mut count, &mut surplus, stride, q, dq, true);
        }
    }
    true
}

/// Whether a cage is full with the wrong sum (0), full with the right
/// one (1), or not full (-1).
fn check_killer_cage_sum(kblocks: &Blocks, kgrid: &[u8], grid: &[u8], blk: usize) -> i32 {
    let (mut sum, mut clue) = (0, 0);
    for &xy in &kblocks.blocks[blk] {
        if grid[xy] == 0 {
            return -1;
        }
        sum += grid[xy] as i32;
        if kgrid[xy] != 0 {
            clue = kgrid[xy] as i32;
        }
    }
    (sum == clue) as i32
}

/// Whether a grid is a finished puzzle. (Without `kgrid` the sums of
/// the cages are not looked at.)
fn check_valid(
    cr: usize,
    blocks: &Blocks,
    kblocks: Option<&Blocks>,
    kgrid: Option<&[u8]>,
    xtype: bool,
    grid: &[u8],
) -> bool {
    // One of everything in a list of squares.
    let all = |squares: &mut dyn Iterator<Item = usize>| {
        let mut used = 0u32;
        for sq in squares {
            if grid[sq] > 0 && grid[sq] as usize <= cr {
                used |= 1 << grid[sq];
            }
        }
        (1..=cr).all(|n| used & (1 << n) != 0)
    };

    for y in 0..cr {
        if !all(&mut (0..cr).map(|x| y * cr + x)) {
            return false;
        }
    }
    for x in 0..cr {
        if !all(&mut (0..cr).map(|y| y * cr + x)) {
            return false;
        }
    }
    for i in 0..cr {
        if !all(&mut blocks.blocks[i].iter().copied()) {
            return false;
        }
    }

    // No more than one of anything in a cage, and the right sum.
    if let Some(kblocks) = kblocks {
        for (i, cage) in kblocks.blocks.iter().enumerate() {
            let mut used = 0u32;
            for &sq in cage {
                if grid[sq] > 0 && grid[sq] as usize <= cr {
                    if used & (1 << grid[sq]) != 0 {
                        return false;
                    }
                    used |= 1 << grid[sq];
                }
            }
            if let Some(kgrid) = kgrid {
                if check_killer_cage_sum(kblocks, kgrid, grid, i) != 1 {
                    return false;
                }
            }
        }
    }

    if xtype {
        if !all(&mut (0..cr).map(|i| diag0(cr, i))) {
            return false;
        }
        if !all(&mut (0..cr).map(|i| diag1(cr, i))) {
            return false;
        }
    }
    true
}

/// A square and its images under a symmetry, the square itself first.
fn symmetries(cr: i32, x: i32, y: i32, s: i32) -> Vec<(i32, i32)> {
    let mut out = vec![(x, y)];
    match s {
        SYMM_ROT2 => out.push((cr - 1 - x, cr - 1 - y)),
        SYMM_ROT4 => out.extend([(cr - 1 - y, x), (y, cr - 1 - x), (cr - 1 - x, cr - 1 - y)]),
        SYMM_REF2 => out.push((cr - 1 - x, y)),
        SYMM_REF2D => out.push((y, x)),
        SYMM_REF4 => out.extend([(cr - 1 - x, y), (x, cr - 1 - y), (cr - 1 - x, cr - 1 - y)]),
        SYMM_REF4D => out.extend([(y, x), (cr - 1 - x, cr - 1 - y), (cr - 1 - y, cr - 1 - x)]),
        SYMM_REF8 => out.extend([
            (cr - 1 - x, y),
            (x, cr - 1 - y),
            (cr - 1 - x, cr - 1 - y),
            (y, x),
            (y, cr - 1 - x),
            (cr - 1 - y, x),
            (cr - 1 - y, cr - 1 - x),
        ]),
        _ => {}
    }
    out
}

/// A whole grid as the move Solve makes: `S` and every digit.
fn encode_solve_move(grid: &[u8]) -> String {
    let mut ret = String::from("S");
    for (i, &d) in grid.iter().enumerate() {
        if i > 0 {
            ret.push(',');
        }
        let _ = write!(ret, "{d}");
    }
    ret
}

// ----------------------------------------------------------------------
// Descriptions.

/// The blocks as the lines between them: the runs of places with no
/// line, along the upright lines row by row and then along the level
/// ones column by column. `_` is no places, `a` to `y` are 1 to 25, and
/// `z` is 25 with no line after them.
fn encode_block_structure_desc(p: &mut String, blocks: &Blocks) {
    let cr = (blocks.c * blocks.r) as usize;
    let mut currrun = 0;
    for i in 0..=2 * cr * (cr - 1) {
        let edge = if i == 2 * cr * (cr - 1) {
            true
        } else {
            let (p0, p1);
            if i < cr * (cr - 1) {
                let (y, x) = (i / (cr - 1), i % (cr - 1));
                p0 = y * cr + x;
                p1 = y * cr + x + 1;
            } else {
                let (x, y) = (i / (cr - 1) - cr, i % (cr - 1));
                p0 = y * cr + x;
                p1 = (y + 1) * cr + x;
            }
            blocks.whichblock[p0] != blocks.whichblock[p1]
        };
        if edge {
            while currrun > 25 {
                p.push('z');
                currrun -= 25;
            }
            p.push(if currrun != 0 { (b'a' - 1 + currrun as u8) as char } else { '_' });
            currrun = 0;
        } else {
            currrun += 1;
        }
    }
}

/// A grid of numbers: runs of empty squares as letters, and `_`
/// between two numbers side by side.
fn encode_grid(p: &mut String, grid: &[u8]) {
    let start = p.len();
    let mut run = 0;
    for i in 0..=grid.len() {
        let n = if i < grid.len() { grid[i] as i32 } else { -1 };
        if n == 0 {
            run += 1;
        } else {
            if run != 0 {
                while run > 0 {
                    let c = if run > 26 { 26 } else { run };
                    p.push((b'a' - 1 + c as u8) as char);
                    run -= c;
                }
            } else if p.len() > start && n > 0 {
                p.push('_');
            }
            if n > 0 {
                let _ = write!(p, "{n}");
            }
            run = 0;
        }
    }
}

fn encode_puzzle_desc(
    params: &Params,
    grid: &[u8],
    blocks: &Blocks,
    kgrid: Option<&[u8]>,
    kblocks: Option<&Blocks>,
) -> String {
    let mut desc = String::new();
    encode_grid(&mut desc, grid);
    if params.r == 1 {
        desc.push(',');
        encode_block_structure_desc(&mut desc, blocks);
    }
    if params.killer {
        desc.push(',');
        encode_block_structure_desc(&mut desc, kblocks.expect("cages"));
        desc.push(',');
        encode_grid(&mut desc, kgrid.expect("cage sums"));
    }
    desc
}

// ----------------------------------------------------------------------
// Killer cages.

/// Meant to join two cages that touch and have no digit in common,
/// picked at random, and say whether it did. The C lists the pairs of
/// cages that touch but never counts them, so its list is always empty
/// and it joins nothing: cages stay as `gen_killer_cages` made them.
/// That decides which puzzles are made, so it is the same here.
fn merge_some_cages(_b: &mut Blocks, _cr: usize, _grid: &[u8], _rs: &mut RandomState) -> bool {
    false
}

/// Writes each cage's sum in its first square.
fn compute_kclues(cages: &Blocks, kclues: &mut [u8], grid: &[u8]) {
    kclues.fill(0);
    for i in 0..cages.nr_blocks() as i32 {
        let sum: i32 = (0..grid.len()).filter(|&j| cages.whichblock[j] == i).map(|j| grid[j] as i32).sum();
        let first = (0..grid.len()).find(|&j| cages.whichblock[j] == i).expect("a cage with a square");
        kclues[first] = sum as u8;
    }
}

/// Random cages of one or two squares, the ones of one square then
/// joined to a neighbour unless they are wanted.
fn gen_killer_cages(cr: usize, rs: &mut RandomState, remove_singletons: bool) -> Blocks {
    let area = cr * cr;
    let mut b = Blocks::new(1, cr as i32, area, cr);
    let mut n_singletons = 0;
    let mut nr = 0;
    for y in 0..cr {
        for x in 0..cr {
            let xy = y * cr + x;
            if b.whichblock[xy] != -1 {
                continue;
            }
            b.whichblock[xy] = nr;
            let rnd = rs.bits(4);
            if xy + 1 < area && (rnd >= 4 || (!remove_singletons && rnd >= 1)) {
                let mut xy2 = xy + 1;
                if x + 1 == cr || b.whichblock[xy2] != -1 || (xy + cr < area && rs.bits(1) == 0) {
                    xy2 = xy + cr;
                }
                if xy2 >= area {
                    n_singletons += 1;
                } else {
                    b.whichblock[xy2] = nr;
                }
            } else {
                n_singletons += 1;
            }
            nr += 1;
        }
    }
    b.make_blocks(nr as usize);
    debug_assert!(b.blocks.iter().filter(|c| c.len() == 1).count() == n_singletons);

    if n_singletons > 0 && remove_singletons {
        let mut n = 0;
        while n < b.nr_blocks() {
            if b.blocks[n].len() > 1 {
                n += 1;
                continue;
            }
            let xy = b.blocks[n][0];
            let (x, y) = (xy % cr, xy / cr);
            let xy2 = if xy + 1 == area {
                xy - 1
            } else if x + 1 < cr && (y + 1 == cr || rs.bits(1) == 0) {
                xy + 1
            } else {
                xy + cr
            };
            let other = b.whichblock[xy2] as usize;
            b.merge(n, other);
            if n < other {
                n += 1;
            }
        }
    }
    b
}

// ----------------------------------------------------------------------
// Making a puzzle.

fn generate(params: &Params, rs: &mut RandomState) -> (String, String) {
    let (c, r) = (params.c, params.r);
    let cr = (c * r) as usize;
    let area = cr * cr;

    // All 2x2 puzzles are Trivial, and all jigsaws of two or three, so
    // nothing harder can be held out for.
    let mut dlev = Difficulty::new(params.diff, params.kdiff);
    dlev.as_the_c = true;
    if (c == 2 && r == 2) || (r == 1 && c < 4) {
        dlev.maxdiff = DIFF_BLOCK;
    }

    let mut grid = vec![0u8; area];
    let mut grid2 = vec![0u8; area];
    let mut blocks = Blocks::new(c, r, area, cr);
    let mut kblocks: Option<Blocks> = None;
    let mut kgrid = params.killer.then(|| vec![0u8; area]);
    let mut aux;

    let strong_filler = r == 1 && cr > JIGSAW_AS_THE_C && !util::original_generators();
    // A large jigsaw that is to need guessing is made in two steps (see
    // below), so that the guessing is kept within bounds.
    let two_steps = strong_filler && !params.killer && dlev.maxdiff >= DIFF_RECURSIVE;

    // Grids are made until one comes out at the level asked for.
    loop {
        if r == 1 {
            let mut dsf = divvy_rectangle(cr as i32, cr as i32, cr as i32, rs);
            blocks.set_from_dsf(&mut dsf);
        } else {
            for y in 0..cr {
                for x in 0..cr {
                    blocks.whichblock[y * cr + x] = ((y / c as usize) * c as usize + x / r as usize) as i32;
                }
            }
            blocks.make_blocks(cr);
        }

        if params.killer {
            kblocks = Some(gen_killer_cages(cr, rs, params.kdiff > DIFF_KSINGLE));
        }

        let filled = if strong_filler {
            fill_jigsaw(cr, &blocks, params.xtype, &mut grid, rs)
        } else {
            gridgen(cr, &blocks, kblocks.as_ref(), params.xtype, &mut grid, rs, (area * area) as i32)
        };
        if !filled {
            continue;
        }
        debug_assert!(check_valid(cr, &blocks, kblocks.as_ref(), None, params.xtype, &grid));

        // The solution goes with the puzzle.
        aux = encode_solve_move(&grid);

        // A Killer puzzle has no numbers given: the cages are joined
        // up, two at a time, for as long as the solver can still do it.
        if params.killer {
            let kgrid = kgrid.as_mut().unwrap();
            let mut cages = kblocks.take().unwrap();
            let mut good_cages: Option<Blocks> = None;
            let mut last_cages: Option<Blocks> = None;
            let mut ntries = 0;

            grid2.copy_from_slice(&grid);
            loop {
                compute_kclues(&cages, kgrid, &grid2);
                grid.fill(0);
                solver(cr, &blocks, Some(&cages), params.xtype, &mut grid, Some(kgrid), &mut dlev);
                if dlev.diff == dlev.maxdiff && dlev.kdiff == dlev.maxkdiff {
                    // One at the level wanted: kept, and tried further.
                    ntries = 0;
                    good_cages = Some(cages.clone());
                    if !merge_some_cages(&mut cages, cr, &grid2, rs) {
                        break;
                    }
                } else if dlev.diff > dlev.maxdiff || dlev.kdiff > dlev.maxkdiff {
                    // Too hard. Give up after enough of these;
                    // otherwise back to the good one, or failing that
                    // to the last that was too easy, and on from there.
                    ntries += 1;
                    if ntries > 50 {
                        break;
                    }
                    if let Some(good) = &good_cages {
                        cages = good.clone();
                        if !merge_some_cages(&mut cages, cr, &grid2, rs) {
                            break;
                        }
                    } else {
                        match last_cages.take() {
                            None => break,
                            Some(last) => cages = last,
                        }
                    }
                } else {
                    last_cages = Some(cages.clone());
                    if !merge_some_cages(&mut cages, cr, &grid2, rs) {
                        break;
                    }
                }
            }
            if let Some(good) = good_cages {
                compute_kclues(&good, kgrid, &grid2);
                grid.fill(0);
                kblocks = Some(good);
                break;
            }
            kblocks = Some(cages);
            continue;
        }

        // The squares that stand for each class of the symmetry: those
        // with no image before them.
        let cri = cr as i32;
        let mut locs: Vec<(i32, i32)> = Vec::new();
        for y in 0..cri {
            for x in 0..cri {
                let i = y * cri + x;
                if symmetries(cri, x, y, params.symm).iter().all(|&(sx, sy)| sy * cri + sx >= i) {
                    locs.push((x, y));
                }
            }
        }
        rs.shuffle(&mut locs);

        // Each in turn is taken away, with its images, if the grid can
        // still be solved without. (In two steps: without guessing.)
        let mut step = dlev;
        if two_steps {
            step.maxdiff = DIFF_RECURSIVE - 1;
        }
        for &(x, y) in &locs {
            grid2.copy_from_slice(&grid);
            let coords = symmetries(cri, x, y, params.symm);
            for &(sx, sy) in &coords {
                grid2[(sy * cri + sx) as usize] = 0;
            }
            solver(cr, &blocks, kblocks.as_ref(), params.xtype, &mut grid2, kgrid.as_deref(), &mut step);
            if step.diff <= step.maxdiff && (!params.killer || step.kdiff <= step.maxkdiff) {
                for &(sx, sy) in &coords {
                    grid[(sy * cri + sx) as usize] = 0;
                }
            }
        }

        if two_steps {
            // The C's one pass, guessing allowed, spends nearly all its
            // time on numbers that cannot go: with one of those taken
            // away the solver has to find a second answer by guessing,
            // in a grid this size, for every one of them. So the numbers
            // left by the pass above, which all matter to deduction, are
            // tried once more with guessing allowed but only so far (see
            // `GUESS_ROUNDS`): a number the solver cannot settle in that
            // time is kept. The first that goes makes the puzzle need a
            // guess, which is all Unreasonable means, and ends it.
            let mut step = dlev;
            let mut guessing = false;
            'rounds: for rounds in GUESS_ROUNDS {
                step.guess_limit = Some(rounds);
                for &(x, y) in &locs {
                    if grid[(y * cri + x) as usize] == 0 {
                        continue;
                    }
                    grid2.copy_from_slice(&grid);
                    let coords = symmetries(cri, x, y, params.symm);
                    for &(sx, sy) in &coords {
                        grid2[(sy * cri + sx) as usize] = 0;
                    }
                    solver(cr, &blocks, None, params.xtype, &mut grid2, None, &mut step);
                    if step.diff <= DIFF_RECURSIVE {
                        for &(sx, sy) in &coords {
                            grid[(sy * cri + sx) as usize] = 0;
                        }
                        if step.diff == DIFF_RECURSIVE {
                            guessing = true;
                            break 'rounds;
                        }
                    }
                }
            }
            // The puzzle is as it was when the solver last agreed to a
            // number's going, so there is no need to ask it again.
            if guessing {
                break;
            }
            continue;
        }

        grid2.copy_from_slice(&grid);
        solver(cr, &blocks, kblocks.as_ref(), params.xtype, &mut grid2, kgrid.as_deref(), &mut dlev);
        if dlev.diff == dlev.maxdiff && (!params.killer || dlev.kdiff == dlev.maxkdiff) {
            break;
        }
    }

    let desc = encode_puzzle_desc(params, &grid, &blocks, kgrid.as_deref(), kblocks.as_ref());
    (desc, aux)
}

// ----------------------------------------------------------------------
// Reading a description.

/// The end of a part of a description: a comma, or the end of it all.
fn at_end(desc: &[u8]) -> bool {
    desc.first().is_none_or(|&c| c == b',')
}

/// Reads a grid of numbers. The description has been validated.
fn spec_to_grid<'a>(mut desc: &'a [u8], grid: &mut [u8]) -> &'a [u8] {
    let mut i = 0;
    while !at_end(desc) {
        let n = desc[0];
        if n.is_ascii_lowercase() {
            i += (n - b'a' + 1) as usize;
            desc = &desc[1..];
        } else if n == b'_' {
            desc = &desc[1..];
        } else {
            // (Kept in a byte, as the C keeps it: a cage's sum of 256
            // or more loses its high bits.)
            grid[i] = atoi(desc) as u8;
            i += 1;
            desc = &desc[digits(desc)..];
        }
    }
    desc
}

/// Reads a division of the grid into blocks, as a dsf, and returns what
/// follows it in the description.
fn spec_to_dsf(mut desc: &[u8], cr: usize, area: usize) -> Result<(Dsf, &[u8]), &'static CStr> {
    let mut dsf = Dsf::new(area);
    let mut pos = 0;
    while !at_end(desc) {
        let ch = desc[0];
        let mut c = if ch == b'_' {
            0
        } else if ch.is_ascii_lowercase() {
            (ch - b'a' + 1) as usize
        } else {
            return Err(c"Invalid character in game description");
        };
        desc = &desc[1..];

        // (`z` is 25 places and no line after them.)
        let adv = c != 26;
        if !adv {
            c = 25;
        }
        for _ in 0..c {
            // No line here: the squares either side are in one block.
            if pos >= 2 * cr * (cr - 1) {
                return Err(c"Too much data in block structure specification");
            }
            let (p0, p1);
            if pos < cr * (cr - 1) {
                let (y, x) = (pos / (cr - 1), pos % (cr - 1));
                p0 = y * cr + x;
                p1 = y * cr + x + 1;
            } else {
                let (x, y) = (pos / (cr - 1) - cr, pos % (cr - 1));
                p0 = y * cr + x;
                p1 = (y + 1) * cr + x;
            }
            dsf.merge(p0, p1);
            pos += 1;
        }
        if adv {
            pos += 1;
        }
    }

    // One place past the end, for the line that ends it all.
    if pos != 2 * cr * (cr - 1) + 1 {
        return Err(c"Not enough data in block structure specification");
    }
    Ok((dsf, desc))
}

fn validate_grid_desc(mut desc: &[u8], range: i32, area: usize) -> Result<&[u8], &'static CStr> {
    let mut squares = 0usize;
    while !at_end(desc) {
        let n = desc[0];
        if n.is_ascii_lowercase() {
            squares += (n - b'a' + 1) as usize;
            desc = &desc[1..];
        } else if n == b'_' {
            desc = &desc[1..];
        } else if (b'1'..=b'9').contains(&n) {
            let val = atoi(desc);
            if val < 1 || val > range {
                return Err(c"Number out of range in game description");
            }
            squares += 1;
            desc = &desc[digits(desc)..];
        } else {
            return Err(c"Invalid character in game description");
        }
    }
    if squares < area {
        return Err(c"Not enough data to fill grid");
    }
    if squares > area {
        return Err(c"Too much data to fit in grid");
    }
    Ok(desc)
}

fn validate_block_desc(
    desc: &[u8],
    cr: usize,
    area: usize,
    min_nr_blocks: usize,
    max_nr_blocks: usize,
    min_nr_squares: usize,
    max_nr_squares: usize,
) -> Result<&[u8], &'static CStr> {
    let (mut dsf, rest) = spec_to_dsf(desc, cr, area)?;

    // The right number of blocks, of the right sizes.
    let mut canons: Vec<usize> = Vec::new();
    let mut counts: Vec<usize> = Vec::new();
    for i in 0..area {
        let j = dsf.canonify(i);
        match canons.iter().position(|&c| c == j) {
            Some(c) => {
                counts[c] += 1;
                if counts[c] > max_nr_squares {
                    return Err(c"A jigsaw block is too big");
                }
            }
            None => {
                if canons.len() >= max_nr_blocks {
                    return Err(c"Too many distinct jigsaw blocks");
                }
                canons.push(j);
                counts.push(1);
            }
        }
    }
    if canons.len() < min_nr_blocks {
        return Err(c"Not enough distinct jigsaw blocks");
    }
    if counts.iter().any(|&count| count < min_nr_squares) {
        return Err(c"A jigsaw block is too small");
    }
    Ok(rest)
}

fn validate_desc(params: &Params, desc: &[u8]) -> Result<(), &'static CStr> {
    let cr = (params.c * params.r) as usize;
    let area = cr * cr;

    let mut desc = validate_grid_desc(desc, cr as i32, area)?;

    if params.r == 1 {
        // The blocks of a jigsaw: the right number, all of a size.
        if desc.first() != Some(&b',') {
            return Err(c"Expected jigsaw block structure in game description");
        }
        desc = validate_block_desc(&desc[1..], cr, area, cr, cr, cr, cr)?;
    }
    if params.killer {
        if desc.first() != Some(&b',') {
            return Err(c"Expected killer block structure in game description");
        }
        let cages = &desc[1..];
        desc = validate_block_desc(cages, cr, area, cr, area, 2, cr)?;
        if desc.first() != Some(&b',') {
            return Err(c"Expected killer clue grid in game description");
        }
        let sums = &desc[1..];
        desc = validate_grid_desc(sums, (cr * area) as i32, area)?;

        // One sum in every cage. (Not in the C as it came, which then
        // stopped the program when a cage without one, or with two,
        // was filled in or solved.)
        let (mut dsf, _) = spec_to_dsf(cages, cr, area)?;
        let mut kgrid = vec![0u8; area];
        spec_to_grid(sums, &mut kgrid);
        let mut nclues = vec![0; area];
        for i in 0..area {
            if kgrid[i] != 0 {
                nclues[dsf.canonify(i)] += 1;
            }
        }
        if (0..area).any(|i| nclues[dsf.canonify(i)] != 1) {
            return Err(c"Every killer cage must have exactly one clue");
        }
    }
    if !desc.is_empty() {
        return Err(c"Unexpected data at end of game description");
    }
    Ok(())
}

// ----------------------------------------------------------------------
// The game.

#[derive(Clone)]
pub struct State {
    /// The width and height of the grid.
    cr: usize,
    blocks: Rc<Blocks>,
    kblocks: Option<Rc<Blocks>>,
    xtype: bool,
    killer: bool,
    grid: Vec<u8>,
    /// The sum of each cage, in one of its squares.
    kgrid: Option<Rc<[u8]>>,
    /// For each square, each digit.
    pencil: Vec<bool>,
    /// The numbers given.
    immutable: Rc<[bool]>,
    completed: bool,
    cheated: bool,
}

fn new_game(params: &Params, desc: &[u8]) -> State {
    let (c, r) = (params.c, params.r);
    let cr = (c * r) as usize;
    let area = cr * cr;

    let mut grid = vec![0u8; area];
    let mut desc = spec_to_grid(desc, &mut grid);
    let immutable: Vec<bool> = grid.iter().map(|&d| d != 0).collect();

    let mut blocks = Blocks::new(c, r, area, cr);
    if r == 1 {
        let (mut dsf, rest) = spec_to_dsf(&desc[1..], cr, area).expect("a validated description");
        desc = rest;
        blocks.set_from_dsf(&mut dsf);
    } else {
        for y in 0..cr {
            for x in 0..cr {
                blocks.whichblock[y * cr + x] = ((y / c as usize) * c as usize + x / r as usize) as i32;
            }
        }
        blocks.make_blocks(cr);
    }

    let (mut kblocks, mut kgrid) = (None, None);
    if params.killer {
        let mut cages = Blocks::new(c, r, area, cr);
        let (mut dsf, rest) = spec_to_dsf(&desc[1..], cr, area).expect("a validated description");
        cages.set_from_dsf(&mut dsf);
        let mut sums = vec![0u8; area];
        spec_to_grid(&rest[1..], &mut sums);
        kblocks = Some(Rc::new(cages));
        kgrid = Some(Rc::from(sums));
    }

    State {
        cr,
        blocks: Rc::new(blocks),
        kblocks,
        xtype: params.xtype,
        killer: params.killer,
        grid,
        kgrid,
        pencil: vec![false; area * cr],
        immutable: Rc::from(immutable),
        completed: false,
        cheated: false,
    }
}

/// The grid as text: digits apart for the lines between blocks in a
/// plain puzzle, and further apart for a jigsaw, where a line may come
/// between any two.
fn grid_text_format(cr: usize, blocks: &Blocks, xtype: bool, grid: &[u8]) -> String {
    let (vmod, hmod) = if blocks.r != 1 { (blocks.r as usize, blocks.c as usize) } else { (1, 1) };
    let which = |x: usize, y: usize| blocks.whichblock[y * cr + x];
    let mut ret = String::new();

    for y in 0..cr {
        for x in 0..cr {
            let d = grid[y * cr + x];
            ret.push(if d == 0 {
                // (The diagonals of an X puzzle show as underscores.)
                if xtype && (ondiag0(cr, y * cr + x) || ondiag1(cr, y * cr + x)) {
                    '_'
                } else {
                    '.'
                }
            } else if d <= 9 {
                (b'0' + d) as char
            } else {
                (b'a' + d - 10) as char
            });
            if x == cr - 1 {
                ret.push('\n');
                continue;
            }
            ret.push(' ');
            if (x + 1) % vmod != 0 {
                continue;
            }
            ret.push(if which(x, y) != which(x + 1, y) { '|' } else { ' ' });
            ret.push(' ');
        }
        if y == cr - 1 || (y + 1) % hmod != 0 {
            continue;
        }

        // A row of lines.
        for x in 0..cr {
            let mut dwid = 2;
            if x == cr - 1 {
                dwid -= 1;
            }
            if x > 0 && x % vmod == 0 {
                dwid += 1;
            }
            let ch = if which(x, y) != which(x, y + 1) { '-' } else { ' ' };
            for _ in 0..dwid {
                ret.push(ch);
            }
            if x == cr - 1 {
                ret.push('\n');
                break;
            }
            if (x + 1) % vmod != 0 {
                continue;
            }
            // Where four squares meet.
            let (tl, tr, bl, br) = (which(x, y), which(x + 1, y), which(x, y + 1), which(x + 1, y + 1));
            ret.push(if tl == tr && tr == bl && bl == br {
                ' '
            } else if tl == bl && tr == br {
                '|'
            } else if tl == tr && bl == br {
                '-'
            } else {
                '+'
            });
        }
    }
    ret
}

pub struct Ui {
    /// The square highlighted, if `hshow`,
    hx: i32,
    hy: i32,
    /// for pencil marks or for a number.
    hpencil: bool,
    hshow: bool,
    /// Whether the highlight is a keyboard cursor: it then stays after
    /// a key and may be on a number that was given.
    hcursor: bool,
    /// The preference: whether a highlight made with the mouse stays
    /// after a key.
    pencil_keep_highlight: bool,
}

pub struct DrawState {
    started: bool,
    xtype: bool,
    tilesize: i32,
    grid: Vec<u8>,
    pencil: Vec<bool>,
    hl: Vec<u8>,
    /// How many times each digit is in each row, column, block,
    /// diagonal and cage: worked out afresh for each redraw.
    entered_items: Vec<i32>,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }

    fn gridextra(&self) -> i32 {
        (self.tilesize / 32).max(1)
    }
}

fn size(cr: i32, tilesize: i32) -> i32 {
    cr * tilesize + 2 * (tilesize / 2) + 1
}

/// The character for a digit: 1 to 9, then letters.
fn digit_char(d: usize) -> char {
    if d <= 9 {
        (b'0' + d as u8) as char
    } else {
        (b'a' + d as u8 - 10) as char
    }
}

fn draw_number(dr: &mut Drawing, ds: &mut DrawState, state: &State, x: usize, y: usize, hl: u8) {
    let cr = state.cr;
    let sq = y * cr + x;
    let col_killer = if hl & 32 != 0 { COL_ERROR } else { COL_KILLER };

    if ds.grid[sq] == state.grid[sq]
        && ds.hl[sq] == hl
        && ds.pencil[sq * cr..(sq + 1) * cr] == state.pencil[sq * cr..(sq + 1) * cr]
    {
        return; // no change required
    }

    let (ts, ge) = (ds.tilesize, ds.gridextra());
    let tx = ds.border() + x as i32 * ts + 1 + ge;
    let ty = ds.border() + y as i32 * ts + 1 + ge;
    let (tw, th) = (ts - 1 - 2 * ge, ts - 1 - 2 * ge);
    let (mut cx, mut cy, mut cw, mut ch) = (tx, ty, tw, th);

    let which = &state.blocks.whichblock;
    if x > 0 && which[sq] == which[sq - 1] {
        cx -= ge;
        cw += ge;
    }
    if x + 1 < cr && which[sq] == which[sq + 1] {
        cw += ge;
    }
    if y > 0 && which[sq] == which[sq - cr] {
        cy -= ge;
        ch += ge;
    }
    if y + 1 < cr && which[sq] == which[sq + cr] {
        ch += ge;
    }

    dr.clip(cx, cy, cw, ch);

    // The background,
    let background = if hl & 15 == 1 {
        COL_HIGHLIGHT
    } else if ds.xtype && (ondiag0(cr, sq) || ondiag1(cr, sq)) {
        COL_XDIAGONALS
    } else {
        COL_BACKGROUND
    };
    dr.rect(cx, cy, cw, ch, background);

    // the corner that marks a highlight for pencil marks,
    if hl & 15 == 2 {
        dr.polygon(&[cx, cy, cx + cw / 2, cy, cx, cy + ch / 2], COL_HIGHLIGHT, COL_HIGHLIGHT);
    }

    // and the corners of thick lines that belong to the squares
    // diagonally next to this one, which jut into it.
    if x > 0 && y > 0 && which[sq] != which[sq - cr - 1] {
        dr.rect(tx - ge, ty - ge, ge, ge, COL_GRID_BLOCK);
    }
    if x + 1 < cr && y > 0 && which[sq] != which[sq - cr + 1] {
        dr.rect(tx + ts - 1 - 2 * ge, ty - ge, ge, ge, COL_GRID_BLOCK);
    }
    if x > 0 && y + 1 < cr && which[sq] != which[sq + cr - 1] {
        dr.rect(tx - ge, ty + ts - 1 - 2 * ge, ge, ge, COL_GRID_BLOCK);
    }
    if x + 1 < cr && y + 1 < cr && which[sq] != which[sq + cr + 1] {
        dr.rect(tx + ts - 1 - 2 * ge, ty + ts - 1 - 2 * ge, ge, ge, COL_GRID_BLOCK);
    }

    if let Some(kblocks) = &state.kblocks {
        let kwhich = &kblocks.whichblock;
        let t = ge * 3;

        // In a plain puzzle the cages are drawn a fixed way in from
        // the lines of the grid, thick or thin. In a jigsaw that would
        // leave the outlines in two squares side by side out of line,
        // so they are drawn a fixed way from the middle of the lines.
        let (kcx, kcy, kcw, kch) = if state.blocks.r == 1 { (tx, ty, tw, th) } else { (cx, cy, cw, ch) };
        let (mut kl, mut kt, mut kr, mut kb) = (kcx - 1, kcy - 1, kcx + kcw, kcy + kch);

        // The sides this square has to its cage,
        let has_left = x == 0 || kwhich[sq] != kwhich[sq - 1];
        let has_right = x + 1 >= cr || kwhich[sq] != kwhich[sq + 1];
        let has_top = y == 0 || kwhich[sq] != kwhich[sq - cr];
        let has_bottom = y + 1 >= cr || kwhich[sq] != kwhich[sq + cr];
        if has_left {
            kl += t;
        }
        if has_right {
            kr -= t;
        }
        if has_top {
            kt += t;
        }
        if has_bottom {
            kb -= t;
        }
        if has_top {
            dr.line(kl, kt, kr, kt, col_killer);
        }
        if has_bottom {
            dr.line(kl, kb, kr, kb, col_killer);
        }
        if has_left {
            dr.line(kl, kt, kl, kb, col_killer);
        }
        if has_right {
            dr.line(kr, kt, kr, kb, col_killer);
        }

        // and the corners, where there is no side.
        if x > 0 && y > 0 && !has_left && !has_top && kwhich[sq] != kwhich[sq - cr - 1] {
            dr.line(kl, kt + t, kl + t, kt + t, col_killer);
            dr.line(kl + t, kt, kl + t, kt + t, col_killer);
        }
        if x + 1 < cr && y > 0 && !has_right && !has_top && kwhich[sq] != kwhich[sq - cr + 1] {
            dr.line(kcx + kcw - t, kt + t, kcx + kcw, kt + t, col_killer);
            dr.line(kcx + kcw - t, kt, kcx + kcw - t, kt + t, col_killer);
        }
        if x > 0 && y + 1 < cr && !has_left && !has_bottom && kwhich[sq] != kwhich[sq + cr - 1] {
            dr.line(kl, kcy + kch - t, kl + t, kcy + kch - t, col_killer);
            dr.line(kl + t, kcy + kch - t, kl + t, kcy + kch, col_killer);
        }
        if x + 1 < cr && y + 1 < cr && !has_right && !has_bottom && kwhich[sq] != kwhich[sq + cr + 1] {
            dr.line(kcx + kcw - t, kcy + kch - t, kcx + kcw - t, kcy + kch, col_killer);
            dr.line(kcx + kcw - t, kcy + kch - t, kcx + kcw, kcy + kch - t, col_killer);
        }
    }

    let kclue = state.kgrid.as_ref().map_or(0, |kgrid| kgrid[sq]);
    if state.killer && kclue != 0 {
        dr.text(
            tx + ge * 4,
            ty + ge * 4 + ts / 4,
            ffi::FONT_VARIABLE,
            ts / 4,
            ffi::ALIGN_VNORMAL | ffi::ALIGN_HLEFT,
            col_killer,
            &format!("{kclue}"),
        );
    }

    if state.grid[sq] != 0 {
        let colour = if state.immutable[sq] {
            COL_CLUE
        } else if hl & 16 != 0 {
            COL_ERROR
        } else {
            COL_USER
        };
        let mut buf = [0u8; 4];
        let symbol = digit_char(state.grid[sq] as usize).encode_utf8(&mut buf);
        let (cx, cy, align) = (tx + ts / 2, ty + ts / 2, ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE);
        if state.killer {
            // Here the digits add up, so they are numbers.
            dr.text(cx, cy, ffi::FONT_VARIABLE, ts / 2, align, colour, symbol);
        } else {
            // Otherwise they only have to differ.
            dr.label(cx, cy, ffi::FONT_VARIABLE, ts / 2, align, colour, symbol);
        }
        dr.held(cx, cy, ts * 3 / 10, colour, symbol);
    } else {
        let marks = &state.pencil[sq * cr..(sq + 1) * cr];
        let npencil = marks.iter().filter(|&&m| m).count() as i32;
        if npencil != 0 {
            let minph = 2;

            // The room there is for pencil marks: the square, less the
            // cages and the number of a cage.
            let mut pl = tx + ge;
            let mut pr = pl + ts - ge;
            let mut pt = ty + ge;
            let mut pb = pt + ts - ge;
            if state.killer {
                pl += ge * 3;
                pr -= ge * 3;
                pt += ge * 3;
                pb -= ge * 3;
                if kclue != 0 {
                    pt += ts / 4;
                }
            }

            // The marks go in rows, as many to a row as lets them be
            // largest.
            let mut bestsize = 0.0f32;
            let mut pbest = 1;
            for pw in 3..npencil.max(4) {
                let ph = ((npencil + pw - 1) / pw).max(minph);
                let fw = (pr - pl) as f32 / pw as f32;
                let fh = (pb - pt) as f32 / ph as f32;
                let fs = fw.min(fh);
                if fs >= bestsize {
                    bestsize = fs;
                    pbest = pw;
                }
            }
            let pw = pbest;
            let ph = ((npencil + pw - 1) / pw).max(minph);

            // A whole number of pixels each, in the middle of the
            // square, and clear of the number of a cage.
            let fontsize = ((pr - pl) / pw).min((pb - pt) / ph);
            let pl = tx + (ts - fontsize * pw) / 2;
            let mut pt = ty + (ts - fontsize * ph) / 2;
            if state.killer && kclue != 0 {
                pt = pt.max(ty + ge * 3 + ts / 4);
            }

            for (j, (i, _)) in marks.iter().enumerate().filter(|(_, &m)| m).enumerate() {
                let j = j as i32;
                let (dx, dy) = (j % pw, j / pw);
                let mut buf = [0u8; 4];
                let symbol = digit_char(i + 1).encode_utf8(&mut buf);
                let (cx, cy) = (pl + fontsize * (2 * dx + 1) / 2, pt + fontsize * (2 * dy + 1) / 2);
                let align = ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE;
                if state.killer {
                    dr.text(cx, cy, ffi::FONT_VARIABLE, fontsize, align, COL_PENCIL, symbol);
                } else {
                    dr.label(cx, cy, ffi::FONT_VARIABLE, fontsize, align, COL_PENCIL, symbol);
                }
            }
        }
    }

    dr.unclip();
    dr.update(cx, cy, cw, ch);

    ds.grid[sq] = state.grid[sq];
    ds.pencil[sq * cr..(sq + 1) * cr].copy_from_slice(&state.pencil[sq * cr..(sq + 1) * cr]);
    ds.hl[sq] = hl;
}

/// The outline of each block as a thick polygon, followed round with
/// the block on the left hand.
fn outline_block_structure(dr: &mut Drawing, ds: &DrawState, state: &State, blocks: &Blocks, ink: i32) {
    let cr = state.cr as i32;
    let inside = |x: i32, y: i32, bi: usize| {
        x >= 0 && x < cr && y >= 0 && y < cr && blocks.whichblock[(y * cr + x) as usize] == bi as i32
    };
    let mut coords: Vec<i32> = Vec::with_capacity(4 * cr as usize + 4);

    for (bi, block) in blocks.blocks.iter().enumerate() {
        if block.is_empty() {
            continue;
        }
        // A square of the block with an edge of it on the left.
        let start = block
            .iter()
            .copied()
            .find(|&j| j as i32 % cr == 0 || blocks.whichblock[j - 1] != bi as i32)
            .expect("every block has a leftmost square");
        let (mut x, mut y) = (start as i32 % cr, start as i32 / cr);
        let (mut dx, mut dy) = (-1, 0);
        let (sx, sy, sdx, sdy) = (x, y, dx, dy);
        coords.clear();

        // (x,y) is always a square of the block and (x+dx,y+dy) one
        // outside it, with an edge of the block between them.
        loop {
            // The two squares beyond the edge: both outside, and the
            // edge turns right; both inside, left; one of each, and it
            // goes straight on.
            let mut nin = 0;
            nin += inside(x - dy + dx, y + dx + dy, bi) as i32;
            nin += inside(x - dy, y + dx, bi) as i32;
            if nin == 0 {
                (dx, dy) = (-dy, dx);
            } else if nin == 2 {
                x += dx;
                y += dy;
                (dx, dy) = (dy, -dx);
                x -= dx;
                y -= dy;
            } else {
                x -= dy;
                y += dx;
            }
            debug_assert!(inside(x, y, bi) && !inside(x + dx, y + dy, bi));

            // The corner just passed.
            let cx = ((2 * x + 1) + dy + dx) / 2;
            let cy = ((2 * y + 1) - dx + dy) / 2;
            coords.push(ds.border() + cx * ds.tilesize);
            coords.push(ds.border() + cy * ds.tilesize);

            if x == sx && y == sy && dx == sdx && dy == sdy {
                break;
            }
        }
        dr.thick_polygon(3.0, &coords, -1, ink);
    }
}

pub struct Solo;

impl Game for Solo {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Solo";
    const WINHELP_TOPIC: &'static CStr = c"games.solo";
    const HTMLHELP_TOPIC: &'static CStr = c"solo";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON | ffi::REQUIRE_NUMPAD;
    const HAS_PREFS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        // (A plausible symmetry and the easiest level.)
        preset(3, 3, SYMM_ROT2, DIFF_BLOCK, DIFF_KINTERSECT, false, false)
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let (name, params) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some(((*name).into(), *params))
    }

    fn decode_params(ret: &mut Params, string: &[u8]) {
        let mut seen_r = false;
        ret.c = atoi(string);
        ret.r = ret.c;
        ret.xtype = false;
        ret.killer = false;
        let mut p = &string[digits(string)..];
        if p.first() == Some(&b'x') {
            p = &p[1..];
            ret.r = atoi(p);
            seen_r = true;
            p = &p[digits(p)..];
        }
        while let Some(&ch) = p.first() {
            p = &p[1..];
            match ch {
                b'j' => {
                    if seen_r {
                        ret.c = ret.c.wrapping_mul(ret.r);
                    }
                    ret.r = 1;
                }
                b'x' => ret.xtype = true,
                b'k' => ret.killer = true,
                b'r' | b'm' | b'a' => {
                    let mut sd = false;
                    if ch == b'm' && p.first() == Some(&b'd') {
                        sd = true;
                        p = &p[1..];
                    }
                    let sn = atoi(p);
                    p = &p[digits(p)..];
                    match (ch, sn) {
                        (b'm', 8) => ret.symm = SYMM_REF8,
                        (b'm', 4) => ret.symm = if sd { SYMM_REF4D } else { SYMM_REF4 },
                        (b'm', 2) => ret.symm = if sd { SYMM_REF2D } else { SYMM_REF2 },
                        (b'r', 4) => ret.symm = SYMM_ROT4,
                        (b'r', 2) => ret.symm = SYMM_ROT2,
                        (b'a', _) => ret.symm = SYMM_NONE,
                        _ => {}
                    }
                }
                b'd' => {
                    let diff = match p.first() {
                        Some(b't') => Some(DIFF_BLOCK),
                        Some(b'b') => Some(DIFF_SIMPLE),
                        Some(b'i') => Some(DIFF_INTERSECT),
                        Some(b'a') => Some(DIFF_SET),
                        Some(b'e') => Some(DIFF_EXTREME),
                        Some(b'u') => Some(DIFF_RECURSIVE),
                        _ => None,
                    };
                    if let Some(diff) = diff {
                        p = &p[1..];
                        ret.diff = diff;
                    }
                }
                _ => {} // eat unknown character
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut s =
            if params.r > 1 { format!("{}x{}", params.c, params.r) } else { format!("{}j", params.c) };
        if params.xtype {
            s.push('x');
        }
        if params.killer {
            s.push('k');
        }
        if full {
            s.push_str(match params.symm {
                SYMM_REF8 => "m8",
                SYMM_REF4 => "m4",
                SYMM_REF4D => "md4",
                SYMM_REF2 => "m2",
                SYMM_REF2D => "md2",
                SYMM_ROT4 => "r4",
                SYMM_NONE => "a",
                _ => "", // two-way rotation is the default
            });
            s.push_str(match params.diff {
                DIFF_SIMPLE => "db",
                DIFF_INTERSECT => "di",
                DIFF_SET => "da",
                DIFF_EXTREME => "de",
                DIFF_RECURSIVE => "du",
                _ => "", // and so is Trivial
            });
        }
        s
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Columns of sub-blocks", kw: None, value: format!("{}", params.c) },
            ConfigItem::String { name: c"Rows of sub-blocks", kw: None, value: format!("{}", params.r) },
            ConfigItem::Boolean {
                name: c"\"X\" (require every number in each main diagonal)",
                kw: None,
                value: params.xtype,
            },
            ConfigItem::Boolean {
                name: c"Jigsaw (irregularly shaped sub-blocks)",
                kw: None,
                value: params.r == 1,
            },
            ConfigItem::Boolean { name: c"Killer (digit sums)", kw: None, value: params.killer },
            ConfigItem::Choices {
                name: c"Symmetry",
                kw: None,
                names: c":None:2-way rotation:4-way rotation:2-way mirror:2-way diagonal mirror:4-way mirror:4-way diagonal mirror:8-way mirror",
                kws: None,
                selected: params.symm,
            },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Trivial:Basic:Intermediate:Advanced:Extreme:Unreasonable",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        let mut ret = Params {
            c: atoi(cfg.string(0)),
            r: atoi(cfg.string(1)),
            xtype: cfg.boolean(2),
            killer: cfg.boolean(4),
            symm: cfg.choice(5),
            diff: cfg.choice(6),
            kdiff: DIFF_KINTERSECT,
        };
        if cfg.boolean(3) {
            ret.c = ret.c.wrapping_mul(ret.r);
            ret.r = 1;
        }
        ret
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        // (The C as it came did not look at the rows, and stopped the
        // program for none or fewer.)
        if params.c < 2 || params.r < 1 {
            return Some(c"Both dimensions must be at least 2");
        }
        if params.c > 255 || params.r > 255 {
            return Some(c"Dimensions greater than 255 are not supported");
        }
        if params.c * params.r > 31 {
            return Some(c"Unable to support more than 31 distinct symbols in a puzzle");
        }
        if params.killer && params.c * params.r > 9 {
            return Some(c"Killer puzzle dimensions must be smaller than 10");
        }
        if params.xtype && params.c * params.r < 4 {
            return Some(c"X-type puzzle dimensions must be larger than 3");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (desc, aux) = generate(params, rs);
        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        validate_desc(params, desc).err()
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        new_game(params, desc)
    }

    fn solve(state: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        // The solution that came with the puzzle, if one did.
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }
        let mut grid = state.grid.clone();
        let mut dlev = Difficulty::new(DIFF_RECURSIVE, DIFF_KINTERSECT);
        solver(
            state.cr,
            &state.blocks,
            state.kblocks.as_deref(),
            state.xtype,
            &mut grid,
            state.kgrid.as_deref(),
            &mut dlev,
        );
        match dlev.diff {
            DIFF_IMPOSSIBLE => Err(c"No solution exists for this puzzle"),
            DIFF_AMBIGUOUS => Err(c"Multiple solutions exist for this puzzle"),
            _ => Ok(encode_solve_move(&grid)),
        }
    }

    fn can_format_as_text_now(params: &Params) -> bool {
        // (There is no good way to show the cages.)
        !params.killer
    }

    fn text_format(state: &State) -> String {
        assert!(state.kblocks.is_none());
        grid_text_format(state.cr, &state.blocks, state.xtype, &state.grid)
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Boolean {
            name: c"Keep cursor after changing numbers",
            kw: Some(c"pencil-keep-highlight"),
            value: ui.pencil_keep_highlight,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.pencil_keep_highlight = cfg.boolean(PREF_PENCIL_KEEP_HIGHLIGHT);
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let cursor = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 };
        Ui { hx: 0, hy: 0, hpencil: false, hshow: cursor, hcursor: cursor, pencil_keep_highlight: true }
    }

    fn request_keys(params: &Params) -> (Vec<KeyLabel>, i32) {
        let cr = params.c * params.r;
        let mut keys: Vec<KeyLabel> = (0..cr)
            .map(|i| KeyLabel {
                label: None,
                button: if i < 9 { b'1' as i32 + i } else { b'a' as i32 + i - 9 },
                needs_arrows: false,
            })
            .collect();
        keys.push(KeyLabel { label: None, button: 8, needs_arrows: false });
        keys.push(KeyLabel { label: Some("Mark".into()), button: b'M' as i32, needs_arrows: false });
        (keys, ffi::ANDROID_ARROWS_LEFT)
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.hshow = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // A highlight for pencil marks does not stay on a square that
        // has been filled (by Undo, Redo or Solve), unless it is the
        // keyboard's.
        if ui.hshow && ui.hpencil && !ui.hcursor && new.grid[ui.hy as usize * new.cr + ui.hx as usize] != 0 {
            ui.hshow = false;
            ui.hpencil = false;
        }
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if ui.hshow && button == ffi::CURSOR_SELECT {
            return if ui.hpencil { c"Ink" } else { c"Pencil" };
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
        let cr = state.cr as i32;
        let button = button & !ffi::MOD_MASK;

        let (tx, ty) = match ds.filter(|ds| ds.tilesize > 0) {
            Some(ds) => {
                let ts = ds.tilesize;
                ((x + ts - ds.border()) / ts - 1, (y + ts - ds.border()) / ts - 1)
            }
            None => (-1, -1),
        };

        if tx >= 0 && tx < cr && ty >= 0 && ty < cr {
            let sq = (ty * cr + tx) as usize;
            if button == ffi::LEFT_BUTTON {
                if state.immutable[sq] {
                    ui.hshow = false;
                    ui.hpencil = false;
                } else if tx == ui.hx && ty == ui.hy && ui.hshow {
                    // A second touch turns the highlight to pencil
                    // marks and back.
                    ui.hpencil = !ui.hpencil;
                } else {
                    ui.hx = tx;
                    ui.hy = ty;
                    ui.hshow = true;
                }
                ui.hcursor = false;
                return Move::UiUpdate;
            }
            if button == ffi::RIGHT_BUTTON {
                // A highlight for pencil marks, on an empty square.
                if state.grid[sq] == 0 {
                    if tx == ui.hx && ty == ui.hy && ui.hshow && ui.hpencil {
                        ui.hshow = false;
                    } else {
                        ui.hpencil = true;
                        ui.hx = tx;
                        ui.hy = ty;
                        ui.hshow = true;
                    }
                } else {
                    ui.hshow = false;
                    ui.hpencil = false;
                }
                ui.hcursor = false;
                return Move::UiUpdate;
            }
        } else if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            ui.hshow = false;
            ui.hpencil = false;
            return Move::UiUpdate;
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            ui.hcursor = true;
            return move_cursor(button, &mut ui.hx, &mut ui.hy, cr, cr, false, Some(&mut ui.hshow));
        }
        if ui.hshow && button == ffi::CURSOR_SELECT {
            ui.hpencil = !ui.hpencil;
            ui.hcursor = true;
            return Move::UiUpdate;
        }

        let (zero, a, big_a) = (b'0' as i32, b'a' as i32, b'A' as i32);
        let n = if button == ffi::CURSOR_SELECT2 || button == 8 {
            Some(0)
        } else if (zero..=zero + 9).contains(&button) && button - zero <= cr {
            Some(button - zero)
        } else if (a..=b'z' as i32).contains(&button) && button - a + 10 <= cr {
            Some(button - a + 10)
        } else if (big_a..=b'Z' as i32).contains(&button) && button - big_a + 10 <= cr {
            Some(button - big_a + 10)
        } else {
            None
        };
        if let (true, Some(n)) = (ui.hshow, n) {
            let sq = (ui.hy * cr + ui.hx) as usize;

            // Not over a number that was given, nor pencil marks in a
            // square that is filled: the keyboard's cursor can be on
            // either.
            if state.immutable[sq] {
                return Move::Unused;
            }
            if ui.hpencil && state.grid[sq] != 0 {
                return Move::Unused;
            }

            // What is there already changes nothing,
            if (!ui.hpencil || n == 0) && state.grid[sq] as i32 == n {
                let cr = cr as usize;
                let anypencil = state.pencil[sq * cr..(sq + 1) * cr].contains(&true);
                if !anypencil {
                    // but may take away a highlight made with the
                    // mouse.
                    if !ui.hcursor && !ui.pencil_keep_highlight {
                        ui.hshow = false;
                        return Move::UiUpdate;
                    }
                    return Move::Unused;
                }
            }

            let c = if ui.hpencil && n > 0 { 'P' } else { 'R' };
            let mv = format!("{c}{},{},{n}", ui.hx, ui.hy);
            if !ui.hcursor && !ui.pencil_keep_highlight {
                ui.hshow = false;
            }
            return Move::Make(mv);
        }

        if button == b'M' as i32 || button == b'm' as i32 {
            return Move::Make("M".into());
        }
        Move::Unused
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let cr = from.cr;
        match *mv.first()? {
            b'S' => {
                let mut ret = from.clone();
                ret.completed = true;
                ret.cheated = true;
                let mut p = &mv[1..];
                for n in 0..cr * cr {
                    // (Into a byte before it is looked at, as in the
                    // C.)
                    ret.grid[n] = atoi(p) as u8;
                    if p.is_empty() || ret.grid[n] < 1 || ret.grid[n] as usize > cr {
                        return None;
                    }
                    p = &p[digits(p)..];
                    if p.first() == Some(&b',') {
                        p = &p[1..];
                    }
                }
                Some(ret)
            }
            c @ (b'P' | b'R') => {
                let (x, p) = scan_int(&mv[1..])?;
                let (y, p) = scan_int(p.strip_prefix(b",")?)?;
                let (n, _) = scan_int(p.strip_prefix(b",")?)?;
                let cri = cr as i32;
                if x < 0 || x >= cri || y < 0 || y >= cri || n < 0 || n > cri {
                    return None;
                }
                let sq = (y * cri + x) as usize;
                let mut ret = from.clone();
                if c == b'P' && n > 0 {
                    let index = sq * cr + (n - 1) as usize;
                    ret.pencil[index] = !ret.pencil[index];
                } else {
                    ret.grid[sq] = n as u8;
                    ret.pencil[sq * cr..(sq + 1) * cr].fill(false);

                    // A change to the grid may have finished it.
                    if !ret.completed
                        && check_valid(
                            cr,
                            &ret.blocks,
                            ret.kblocks.as_deref(),
                            ret.kgrid.as_deref(),
                            ret.xtype,
                            &ret.grid,
                        )
                    {
                        ret.completed = true;
                    }
                }
                Some(ret)
            }
            b'M' => {
                // Every pencil mark in every empty square, for those
                // who like to start there and rule things out.
                let mut ret = from.clone();
                for sq in 0..cr * cr {
                    if ret.grid[sq] == 0 {
                        ret.pencil[sq * cr..(sq + 1) * cr].fill(true);
                    }
                }
                Some(ret)
            }
            _ => None,
        }
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let s = size(params.c * params.r, tilesize);
        (s, s)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let bg = fe.default_colour();
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let mut set = |colour: i32, rgb: [f32; 3]| {
            ret[colour as usize * 3..colour as usize * 3 + 3].copy_from_slice(&rgb);
        };
        set(COL_BACKGROUND, bg);
        set(COL_XDIAGONALS, [0.9 * bg[0], 0.9 * bg[1], 0.9 * bg[2]]);
        set(COL_GRID, [0.0, 0.0, 0.0]);
        set(COL_GRID_BLOCK, [0.0, 0.0, 0.0]);
        set(COL_CLUE, [0.0, 0.0, 0.0]);
        set(COL_USER, [0.0, 0.6 * bg[1], 0.0]);
        set(COL_HIGHLIGHT, [0.78 * bg[0], 0.78 * bg[1], 0.78 * bg[2]]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_PENCIL, [0.5 * bg[0], 0.5 * bg[1], bg[2]]);
        set(COL_KILLER, [0.5 * bg[0], 0.5 * bg[1], 0.1 * bg[2]]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let cr = state.cr;
        // A row of counts for each row, column, block, diagonal and
        // cage.
        let nregions = cr * 3 + 2 + state.kblocks.as_ref().map_or(0, |k| k.nr_blocks());
        DrawState {
            started: false,
            xtype: state.xtype,
            tilesize: 0,
            grid: vec![cr as u8 + 2; cr * cr],
            pencil: vec![false; cr * cr * cr],
            hl: vec![0; cr * cr],
            entered_items: vec![0; cr * nregions],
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
        let cr = state.cr;
        let (ts, ge) = (ds.tilesize, ds.gridextra());

        if !ds.started {
            // The grid, as one black square that the numbers' squares
            // are then cut out of.
            let side = cr as i32 * ts + 1 + 2 * ge;
            dr.rect(ds.border() - ge, ds.border() - ge, side, side, COL_GRID);
        }

        // (Every time, in the Android port.)
        outline_block_structure(dr, ds, state, &state.blocks, COL_GRID_BLOCK);

        // How many of each digit there are in each row, column, block,
        // diagonal and cage, to show those that are there twice.
        ds.entered_items.fill(0);
        let which = &state.blocks.whichblock;
        let kwhich = state.kblocks.as_ref().map(|k| &k.whichblock);
        for x in 0..cr {
            for y in 0..cr {
                let sq = y * cr + x;
                let d = state.grid[sq] as usize;
                if d == 0 {
                    continue;
                }
                ds.entered_items[x * cr + d - 1] += 1;
                ds.entered_items[(y + cr) * cr + d - 1] += 1;
                ds.entered_items[(which[sq] as usize + 2 * cr) * cr + d - 1] += 1;
                if ds.xtype {
                    if ondiag0(cr, sq) {
                        ds.entered_items[3 * cr * cr + d - 1] += 1;
                    }
                    if ondiag1(cr, sq) {
                        ds.entered_items[(3 * cr + 1) * cr + d - 1] += 1;
                    }
                }
                if let Some(kwhich) = kwhich {
                    ds.entered_items[(kwhich[sq] as usize + 3 * cr + 2) * cr + d - 1] += 1;
                }
            }
        }

        for x in 0..cr {
            for y in 0..cr {
                let sq = y * cr + x;
                let d = state.grid[sq] as usize;
                let mut highlight = 0u8;

                if flash_time > 0.0
                    && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0)
                {
                    highlight = 1;
                }
                if x as i32 == ui.hx && y as i32 == ui.hy && ui.hshow {
                    highlight = if ui.hpencil { 2 } else { 1 };
                }

                // A digit that is twice in something,
                if d != 0 {
                    let items = &ds.entered_items;
                    let twice = items[x * cr + d - 1] > 1
                        || items[(y + cr) * cr + d - 1] > 1
                        || items[(which[sq] as usize + 2 * cr) * cr + d - 1] > 1
                        || (ds.xtype
                            && ((ondiag0(cr, sq) && items[3 * cr * cr + d - 1] > 1)
                                || (ondiag1(cr, sq) && items[(3 * cr + 1) * cr + d - 1] > 1)))
                        || kwhich
                            .is_some_and(|kwhich| items[(kwhich[sq] as usize + 3 * cr + 2) * cr + d - 1] > 1);
                    if twice {
                        highlight |= 16;
                    }
                }
                // and a cage that is full with the wrong sum.
                if d != 0 {
                    if let (Some(kblocks), Some(kgrid)) = (&state.kblocks, &state.kgrid) {
                        if check_killer_cage_sum(kblocks, kgrid, &state.grid, kblocks.whichblock[sq] as usize)
                            == 0
                        {
                            highlight |= 32;
                        }
                    }
                }

                draw_number(dr, ds, state, x, y, highlight);
            }
        }

        if !ds.started {
            let s = size(cr as i32, ts);
            dr.update(0, 0, s, s);
            ds.started = true;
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
        ui.hshow.then(|| {
            let (ts, ge) = (ds.tilesize, ds.gridextra());
            (ds.border() + ui.hx * ts + 1 + ge, ds.border() + ui.hy * ts + 1 + ge, ts, ts)
        })
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{phrase, twice_in_line};
    let cr = state.cr;
    let ts = ds.tilesize;
    board.grid(cr as i32, cr as i32);
    let jigsaw = state.blocks.r == 1;
    let name = |d: usize| String::from(digit_char(d).to_ascii_uppercase());

    // A number twice in a row, column, block, diagonal or cage.
    let mut twice = twice_in_line(cr, |x, y| state.grid[y * cr + x] as i32);
    let mut groups: Vec<Vec<usize>> = state.blocks.blocks.clone();
    if let Some(k) = &state.kblocks {
        groups.extend(k.blocks.iter().cloned());
    }
    if state.xtype {
        groups.push((0..cr * cr).filter(|&sq| ondiag0(cr, sq)).collect());
        groups.push((0..cr * cr).filter(|&sq| ondiag1(cr, sq)).collect());
    }
    for group in &groups {
        for &sq in group {
            let d = state.grid[sq];
            if d != 0 && group.iter().any(|&other| other != sq && state.grid[other] == d) {
                twice[sq] = true;
            }
        }
    }

    for y in 0..cr {
        for x in 0..cr {
            let sq = y * cr + x;
            let d = state.grid[sq] as usize;
            let given = state.immutable[sq];
            let contents = match (d, given) {
                (0, _) => String::from("empty"),
                (_, true) => format!("given {}", name(d)),
                (_, false) => name(d),
            };
            let noted: Vec<String> = (1..=cr).filter(|&n| state.pencil[sq * cr + n - 1]).map(name).collect();
            let notes = if d == 0 && !noted.is_empty() {
                format!("notes {}", noted.join(", "))
            } else {
                String::new()
            };
            let mut clue = String::new();
            if jigsaw {
                clue = format!("block {}", state.blocks.whichblock[sq] + 1);
            }
            if let (Some(k), Some(kgrid)) = (&state.kblocks, &state.kgrid) {
                let cage = &k.blocks[k.whichblock[sq] as usize];
                let sum: i32 = cage.iter().map(|&s| kgrid[s] as i32).sum();
                let cage = format!("cage sum {sum}, {} squares", cage.len());
                clue = phrase(&[&clue, &cage]);
            }
            let selected = match (ui.hshow && ui.hx == x as i32 && ui.hy == y as i32, ui.hpencil) {
                (false, _) => "",
                (true, false) => "selected",
                (true, true) => "selected for notes",
            };
            let error = if twice[sq] { "conflict" } else { "" };
            let text = phrase(&[&contents, &notes, &clue, selected, error]);
            let at = (ds.border() + x as i32 * ts, ds.border() + y as i32 * ts);
            let item = board.square(y as i32, x as i32, at, ts, text);
            if given {
                continue;
            }
            crate::describe::number_moves(item, cr as i32, d != 0, !noted.is_empty(), |n| {
                digit_char(n as usize) as i32
            });
        }
    }
}

pub static DESCRIBER: crate::describe::Describer = crate::describer!(c"Solo", State, DrawState, Ui, describe);

mod export {
    crate::export_game!(solo, super::Solo);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::compare;
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_ulong, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_solo: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_solo) }
    }

    const KEYS: &str = "1234567890abcdgM\u{8} ";

    fn params(text: &str) -> Params {
        let mut p = Solo::default_params();
        Solo::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Solo::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Solo::new_desc(&p, &mut rs, false);
        assert_eq!(Solo::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Solo::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Solo::new_game(&p, desc.as_bytes())
    }

    #[test]
    fn descriptions_match_c() {
        for (i, (_, p)) in PRESETS.iter().enumerate() {
            let p = Solo::encode_params(p, true);
            for seed in 0..2 {
                let seed = format!("preset{i}-{seed}");
                assert_eq!(rust_desc(&p, &seed), c_desc(&p, &seed), "{p} {seed}");
            }
        }
        for (p, seeds) in [
            ("2x2", 6),
            ("2x2x", 6),
            ("2x3du", 4),
            ("3x2dt", 4),
            ("2x4de", 3),
            ("3x3m8dt", 3),
            ("3x3m4di", 3),
            ("3x3md4da", 3),
            ("3x3m2de", 3),
            ("3x3md2du", 3),
            ("3x3r4du", 3),
            ("3x3adu", 3),
            ("3x3xdu", 3),
            ("3x3xm8de", 3),
            ("4j", 6),
            ("4jx", 6),
            ("5jdu", 4),
            ("6jxde", 3),
            ("7jm8da", 3),
            ("9jdi", 2),
            ("11jdt", 1),
            ("2x2k", 4),
            ("2x2kxdu", 4),
            ("2x3kdi", 3),
            ("3x3kdb", 2),
            ("3x3kdu", 2),
            ("3x3kxada", 1),
            ("3x3km8da", 2),
            ("5jkdu", 3),
            ("3x4de", 1),
            ("4x4di", 1),
            ("4x4da", 2),
            ("4x4de", 1),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, (_, p)) in PRESETS.iter().enumerate() {
            let p = Solo::encode_params(p, true);
            for seed in 0..2 {
                compare(c(), &export::solo, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_odd_sizes() {
        for (i, p) in
            ["2x2", "2x2x", "4j", "5jx", "2x2k", "2x3kx", "5jkdu", "3x4", "11jdt", "5jkxa", "3x2m4de"]
                .iter()
                .enumerate()
        {
            for seed in 0..3 {
                compare(c(), &export::solo, Some(p), &format!("odd{i}-{seed}"), seed + 10, 400, KEYS);
            }
        }
    }

    /// The C's `struct block_structure` and `struct game_state`, to
    /// look inside.
    #[repr(C)]
    struct CBlocks {
        refcount: c_int,
        c: c_int,
        r: c_int,
        area: c_int,
        whichblock: *const c_int,
        blocks: *const *const c_int,
        nr_squares: *const c_int,
        blocks_data: *const c_int,
        nr_blocks: c_int,
        max_nr_squares: c_int,
    }

    #[repr(C)]
    struct CState {
        cr: c_int,
        blocks: *const CBlocks,
        kblocks: *const CBlocks,
        xtype: bool,
        killer: bool,
        grid: *const u8,
        kgrid: *const u8,
        pencil: *const bool,
        immutable: *const bool,
        completed: bool,
        cheated: bool,
    }

    /// What changes in the course of a game: numbers, pencil marks,
    /// finished, solved for the player.
    type Snapshot = (Vec<u8>, Vec<bool>, bool, bool);

    unsafe fn c_snapshot(state: *const ffi::game_state) -> Snapshot {
        unsafe {
            let s = &*(state as *const CState);
            let cr = s.cr as usize;
            (
                core::slice::from_raw_parts(s.grid, cr * cr).to_vec(),
                core::slice::from_raw_parts(s.pencil, cr * cr * cr).to_vec(),
                s.completed,
                s.cheated,
            )
        }
    }

    fn snapshot(state: &State) -> Snapshot {
        (state.grid.clone(), state.pencil.clone(), state.completed, state.cheated)
    }

    /// What does not change: the blocks, the cages and their sums, the
    /// numbers given.
    type Fixed = (usize, bool, bool, Vec<Vec<usize>>, Option<Vec<Vec<usize>>>, Option<Vec<u8>>, Vec<bool>);

    unsafe fn c_blocks(b: *const CBlocks) -> Vec<Vec<usize>> {
        unsafe {
            let b = &*b;
            let which = core::slice::from_raw_parts(b.whichblock, b.area as usize);
            (0..b.nr_blocks as usize)
                .map(|i| {
                    let n = *b.nr_squares.add(i) as usize;
                    let squares: Vec<usize> = core::slice::from_raw_parts(*b.blocks.add(i), n)
                        .iter()
                        .map(|&s| s as usize)
                        .collect();
                    assert!(squares.iter().all(|&s| which[s] as usize == i));
                    squares
                })
                .collect()
        }
    }

    fn c_fixed(p: &str, desc: &str) -> Fixed {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let s = &*(state as *const CState);
            let area = (s.cr * s.cr) as usize;
            let out = (
                s.cr as usize,
                s.xtype,
                s.killer,
                c_blocks(s.blocks),
                (!s.kblocks.is_null()).then(|| c_blocks(s.kblocks)),
                (!s.kgrid.is_null()).then(|| core::slice::from_raw_parts(s.kgrid, area).to_vec()),
                core::slice::from_raw_parts(s.immutable, area).to_vec(),
            );
            g.free_game.unwrap()(state);
            out
        })
    }

    fn rust_blocks(b: &Blocks) -> Vec<Vec<usize>> {
        for (i, squares) in b.blocks.iter().enumerate() {
            assert!(squares.iter().all(|&s| b.whichblock[s] as usize == i));
        }
        b.blocks.clone()
    }

    fn rust_fixed(p: &str, desc: &str) -> Fixed {
        let s = game(p, desc);
        (
            s.cr,
            s.xtype,
            s.killer,
            rust_blocks(&s.blocks),
            s.kblocks.as_deref().map(rust_blocks),
            s.kgrid.as_deref().map(|k| k.to_vec()),
            s.immutable.to_vec(),
        )
    }

    fn c_validate_params(text: &str, full: bool) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let err = c().0.validate_params.unwrap()(p, full);
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    fn c_encode_params(text: &str, full: bool) -> String {
        with_c_params(text, |p| unsafe {
            let e = c().0.encode_params.unwrap()(p, full);
            let out = CStr::from_ptr(e).to_str().unwrap().into();
            free(e as *mut c_void);
            out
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
        Solo::validate_desc(&params(text), desc).map(|e| e.to_str().unwrap().into())
    }

    /// The game after the C has made some moves on a new one, move by
    /// move; or which move it refused.
    fn c_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<Snapshot>, usize> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mut state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut out = vec![c_snapshot(state)];
            let mut refused = None;
            for (k, mv) in moves.iter().enumerate() {
                let mv = alloc::ffi::CString::new(*mv).unwrap();
                let next = g.execute_move.unwrap()(state, mv.as_ptr());
                if next.is_null() {
                    refused = Some(k);
                    break;
                }
                g.free_game.unwrap()(state);
                state = next;
                out.push(c_snapshot(state));
            }
            g.free_game.unwrap()(state);
            refused.map_or(Ok(out), Err)
        })
    }

    /// The same from the Rust.
    fn rust_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<Snapshot>, usize> {
        let mut state = game(p, desc);
        let mut out = vec![snapshot(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Solo::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(snapshot(&state));
        }
        Ok(out)
    }

    /// What the C's Solve says of a new game, or why it cannot.
    fn c_solve(p: &str, desc: &str) -> Result<String, String> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut err: *const c_char = core::ptr::null();
            let mv = g.solve.unwrap()(state, state, core::ptr::null(), &mut err);
            let out = if mv.is_null() {
                Err(CStr::from_ptr(err).to_str().unwrap().into())
            } else {
                let out = CStr::from_ptr(mv).to_str().unwrap().into();
                free(mv as *mut c_void);
                Ok(out)
            };
            g.free_game.unwrap()(state);
            out
        })
    }

    /// The same from the Rust, and whether the C is to be left out of
    /// it: whether the solver came to a place where the C stops the
    /// program or answers wrongly.
    fn rust_solve(p: &str, desc: &str) -> (Result<String, String>, bool) {
        let state = game(p, desc);
        let mut grid = state.grid.clone();
        let mut dlev = Difficulty::new(DIFF_RECURSIVE, DIFF_KINTERSECT);
        solver(
            state.cr,
            &state.blocks,
            state.kblocks.as_deref(),
            state.xtype,
            &mut grid,
            state.kgrid.as_deref(),
            &mut dlev,
        );
        (Solo::solve(&state, &state, None).map_err(|e| e.to_str().unwrap().into()), dlev.confused)
    }

    /// A description with its numbers changed by `f`.
    fn with_numbers(p: &str, desc: &str, f: impl FnOnce(&mut Vec<u8>)) -> String {
        let cr = (params(p).c * params(p).r) as usize;
        let mut grid = vec![0u8; cr * cr];
        let rest = spec_to_grid(desc.as_bytes(), &mut grid);
        f(&mut grid);
        let mut out = String::new();
        encode_grid(&mut out, &grid);
        out + core::str::from_utf8(rest).unwrap()
    }

    #[test]
    fn new_games_match_c() {
        for p in ["3x3", "2x3x", "5j", "9jx", "3x3k", "2x2kx", "6jk", "12jdt", "4x4"] {
            for seed in 0..2 {
                let (desc, _) = rust_desc(p, &format!("new{seed}"));
                assert_eq!(rust_fixed(p, &desc), c_fixed(p, &desc), "{p}:{desc}");
                assert_eq!(rust_play(p, &desc, &[]), c_play(p, &desc, &[]), "{p}:{desc}");
            }
        }
    }

    #[test]
    fn params_match_c() {
        for text in [
            "3x3",
            "2x2",
            "1x1",
            "1x2",
            "2x1",
            "0x3",
            "3x0",
            "3x-1",
            "-2x3",
            "2",
            "3",
            "4j",
            "1j",
            "2j",
            "3j",
            "31j",
            "32j",
            "5x6",
            "6x5",
            "5x7",
            "4x8",
            "256x1",
            "256j",
            "1x256",
            "3x3k",
            "3x4k",
            "10jk",
            "9jk",
            "2x2x",
            "3jx",
            "4jx",
            "1x3x",
            "3x1x",
            "3x3m8",
            "3x3m4",
            "3x3md4",
            "3x3m2",
            "3x3md2",
            "3x3r4",
            "3x3r2",
            "3x3r8",
            "3x3a",
            "3x3m3",
            "3x3md3",
            "3x3db",
            "3x3di",
            "3x3da",
            "3x3de",
            "3x3du",
            "3x3dt",
            "3x3dq",
            "3x3xkm8du",
            "3x3kxadb",
            "3x3q",
            "3x3m",
            "3x3d",
            "3x3r",
            "x",
            "k",
            "",
            "j",
            "3xk",
            "5jxkr4dadu",
            "3x3xx",
            "3x3m8m2",
            "9",
            "09j",
            "3x3e99",
            "2x3 k",
        ] {
            for full in [false, true] {
                let p = params(text);
                assert_eq!(
                    Solo::validate_params(&p, full).map(|e| e.to_str().unwrap().to_string()),
                    c_validate_params(text, full),
                    "{text:?}"
                );
                assert_eq!(Solo::encode_params(&p, full), c_encode_params(text, full), "{text:?}");
            }
        }
    }

    #[test]
    fn bad_descriptions_are_refused_as_in_c() {
        let mut tried = 0;
        for p in ["2x2", "2x3x", "4j", "5jx", "2x2k", "5jk", "3x3k", "9j"] {
            let (desc, _) = rust_desc(p, "bad");
            let d = desc.as_bytes();
            let mut tries: Vec<Vec<u8>> = Vec::new();
            for i in 0..=d.len() {
                tries.push(d[..i].to_vec());
                tries.push(d[i..].to_vec());
                for ins in [&b"a"[..], b"_", b"z", b"1", b"0", b",", b"99", b"-", b"A", b" ", b"300", b"__"] {
                    // Put in,
                    let mut t = d.to_vec();
                    t.splice(i..i, ins.iter().copied());
                    tries.push(t);
                    // and put in place of what is there.
                    if i < d.len() {
                        let mut t = d.to_vec();
                        t.splice(i..i + 1, ins.iter().copied());
                        tries.push(t);
                    }
                }
            }
            for t in tries {
                assert_eq!(
                    rust_validate_desc(p, &t),
                    c_validate_desc(p, &t),
                    "{p}:{}",
                    String::from_utf8_lossy(&t)
                );
                tried += 1;
            }
        }
        assert!(tried > 5000);
    }

    #[test]
    fn every_cage_needs_one_sum() {
        let p = "2x2k";
        // Four cages, each a row.
        let cages = "l____________";
        let good = format!("p,{cages},10c10c10c10c");
        assert_eq!(rust_validate_desc(p, good.as_bytes()), None);
        assert_eq!(c_validate_desc(p, good.as_bytes()), None);
        for bad in
            [format!("p,{cages},10c10g10c"), format!("p,{cages},10_10b10c10c10c"), format!("p,{cages},p")]
        {
            assert_eq!(
                rust_validate_desc(p, bad.as_bytes()).as_deref(),
                Some("Every killer cage must have exactly one clue"),
                "{bad}"
            );
            assert_eq!(rust_validate_desc(p, bad.as_bytes()), c_validate_desc(p, bad.as_bytes()), "{bad}");
        }
    }

    #[test]
    fn long_runs_in_blocks_read_back() {
        // Blocks that are the rows: 72 places with no line between
        // them, which takes two `z`s.
        let cr = 9;
        let mut blocks = Blocks::new(9, 1, cr * cr, cr);
        blocks.whichblock = (0..cr * cr).map(|i| (i / cr) as i32).collect();
        blocks.make_blocks(cr);
        let mut spec = String::new();
        encode_block_structure_desc(&mut spec, &blocks);
        assert!(spec.starts_with("zzv_"), "{spec}");
        let desc = format!("zzzc,{spec}");
        assert_eq!(rust_validate_desc("9j", desc.as_bytes()), None);
        assert_eq!(c_validate_desc("9j", desc.as_bytes()), None);
        let fixed = rust_fixed("9j", &desc);
        assert_eq!(fixed.3, (0..cr).map(|y| (y * cr..(y + 1) * cr).collect()).collect::<Vec<Vec<usize>>>());
        assert_eq!(fixed, c_fixed("9j", &desc));
    }

    #[test]
    fn solve_matches_c() {
        let mut rs = RandomState::new(b"solve");
        let (mut solved, mut ambiguous, mut impossible, mut skipped) = (0, 0, 0, 0);
        for p in
            ["2x2", "3x3du", "3x3xde", "2x3", "5jdu", "7jx", "2x2k", "2x3kdu", "3x3kdu", "5jkx", "3x3kxdu"]
        {
            for seed in 0..3 {
                let (desc, aux) = rust_desc(p, &format!("solve{seed}"));
                let (answer, confused) = rust_solve(p, &desc);
                assert_eq!(answer.as_deref(), Ok(&aux[..]), "{p}:{desc}");
                if !confused {
                    assert_eq!(answer, c_solve(p, &desc), "{p}:{desc}");
                }

                // With numbers taken away, added and changed.
                for k in 0..12 {
                    let changed = with_numbers(p, &desc, |grid| {
                        let cr = (grid.len() as f64).sqrt() as usize;
                        for _ in 0..1 + k / 3 {
                            let i = rs.upto(grid.len() as c_ulong) as usize;
                            grid[i] = match k % 3 {
                                0 => 0,
                                _ => 1 + rs.upto(cr as c_ulong) as u8,
                            };
                        }
                    });
                    let (answer, confused) = rust_solve(p, &changed);
                    match &answer {
                        Ok(_) => solved += 1,
                        Err(e) if e.starts_with("Multiple") => ambiguous += 1,
                        Err(_) => impossible += 1,
                    }
                    if let Ok(mv) = &answer {
                        // An answer is a finished game.
                        let state = game(p, &changed);
                        let done = Solo::execute_move(&state, mv.as_bytes()).unwrap();
                        assert!(
                            check_valid(
                                done.cr,
                                &done.blocks,
                                done.kblocks.as_deref(),
                                done.kgrid.as_deref(),
                                done.xtype,
                                &done.grid
                            ),
                            "{p}:{changed}"
                        );
                        assert!(state.grid.iter().zip(&done.grid).all(|(&a, &b)| a == 0 || a == b));
                    }
                    if confused {
                        skipped += 1;
                    } else {
                        assert_eq!(answer, c_solve(p, &changed), "{p}:{changed}");
                    }
                }
            }
        }
        assert!(solved > 20 && ambiguous > 20 && impossible > 20 && skipped < 20);
    }

    #[test]
    fn moves_match_c() {
        for p in ["2x2", "2x3x", "4j", "2x2k", "3x3", "3x3kx"] {
            let (desc, aux) = rust_desc(p, "moves");
            let cr = (params(p).c * params(p).r) as usize;
            let state = game(p, &desc);
            let empty = state.grid.iter().position(|&d| d == 0).unwrap();
            // (A Killer puzzle may have no numbers given.)
            let given = state.grid.iter().position(|&d| d != 0).unwrap_or(0);
            let (ex, ey) = (empty % cr, empty / cr);
            let (gx, gy) = (given % cr, given / cr);
            let solution: Vec<&str> = aux[1..].split(',').collect();

            // The numbers of the answer one by one, which ends it.
            let fill: Vec<String> = (0..cr * cr)
                .filter(|&i| state.grid[i] == 0)
                .map(|i| format!("R{},{},{}", i % cr, i / cr, solution[i]))
                .collect();
            let fill: Vec<&str> = fill.iter().map(|s| &s[..]).collect();
            let r = rust_play(p, &desc, &fill).unwrap();
            assert!(r.last().unwrap().2 && !r.last().unwrap().3);
            assert!(!r[r.len() - 2].2);
            assert_eq!(Ok(r), c_play(p, &desc, &fill), "{p}:{desc}");

            let scripts: Vec<Vec<String>> = vec![
                vec![aux.clone(), format!("R{ex},{ey},0"), format!("R{ex},{ey},1")],
                vec![
                    format!("P{ex},{ey},1"),
                    format!("P{ex},{ey},{cr}"),
                    format!("P{ex},{ey},1"),
                    "M".into(),
                ],
                vec![format!("P{ex},{ey},2"), format!("R{ex},{ey},2"), "M".into(), format!("R{ex},{ey},0")],
                vec!["M".into(), format!("P{ex},{ey},0"), format!("P{gx},{gy},1")],
                // Nothing stops a number given from being changed.
                vec![format!("R{gx},{gy},0"), format!("R{gx},{gy},{cr}"), aux.clone()],
                vec![format!("R{ex},{ey},{}", cr + 1)],
                vec![format!("P{ex},{ey},{}", cr + 1)],
                vec![format!("R{cr},0,1")],
                vec![format!("R0,{cr},1")],
                vec!["R-1,0,1".into()],
                vec!["R0,-1,1".into()],
                vec!["R0,0,-1".into()],
                vec!["R0,0".into()],
                vec!["R0,0,".into()],
                vec!["R 0, 0, 1".into()],
                vec!["R0,0,1x".into()],
                vec!["R0 ,0,1".into()],
                vec!["P".into()],
                vec!["".into()],
                vec!["X".into()],
                vec!["Mx".into()],
                vec!["S".into()],
                vec![aux[..aux.len() - 2].into()],
                vec![format!("{aux},1")],
                vec![aux.replace(',', "")],
                vec![aux.replacen(',', ",,", 1)],
                vec![aux.replacen(',', " ", 1)],
                // (A number is cut to a byte before it is looked at.)
                vec![format!("S257{}", &aux[2..])],
                vec![format!("S0{}", &aux[2..])],
                vec![format!("S{}{}", cr + 1, &aux[2..])],
                vec![format!("S-1{}", &aux[2..])],
                vec![format!("S{}", vec!["1"; cr * cr].join(","))],
            ];
            for script in scripts {
                let script: Vec<&str> = script.iter().map(|s| &s[..]).collect();
                assert_eq!(rust_play(p, &desc, &script), c_play(p, &desc, &script), "{p}:{desc} {script:?}");
            }
        }
    }

    /// What the solver makes of a grid with every deduction up to a
    /// level allowed, looking for sets the C's way or the port's.
    fn solved_to(state: &State, maxdiff: i32, plain: bool) -> (i32, Vec<u8>) {
        let mut grid = state.grid.clone();
        let mut dlev = Difficulty::new(maxdiff, DIFF_KINTERSECT);
        dlev.plain = plain;
        solver(state.cr, &state.blocks, None, state.xtype, &mut grid, None, &mut dlev);
        (dlev.diff, grid)
    }

    #[test]
    fn sets_by_matching_find_what_the_c_finds() {
        let mut rs = RandomState::new(b"sets");
        let mut differ = 0;
        for p in ["3x3du", "3x3xde", "2x4da", "7jde", "3x3dt", "2x3du"] {
            for seed in 0..2 {
                let (desc, _) = rust_desc(p, &format!("sets{seed}"));
                // The puzzle, and the puzzle with numbers taken away
                // (which leaves more to be found, or too little to go
                // on) and with all of them taken away.
                let mut descs = vec![desc.clone()];
                for k in 1..5 {
                    descs.push(with_numbers(p, &desc, |grid| {
                        for _ in 0..k * k {
                            let i = rs.upto(grid.len() as c_ulong) as usize;
                            grid[i] = 0;
                        }
                    }));
                }
                descs.push(with_numbers(p, &desc, |grid| grid.fill(0)));
                for desc in descs {
                    let state = game(p, &desc);
                    let mut last = None;
                    for maxdiff in DIFF_BLOCK..=DIFF_RECURSIVE {
                        let ours = solved_to(&state, maxdiff, false);
                        if maxdiff < DIFF_RECURSIVE || ours.0 != DIFF_AMBIGUOUS {
                            assert_eq!(ours, solved_to(&state, maxdiff, true), "{p}:{desc} at {maxdiff}");
                        } else {
                            // (With more than one answer, which of them
                            // is left in the grid is as it falls out.)
                            assert_eq!(ours.0, solved_to(&state, maxdiff, true).0, "{p}:{desc}");
                        }
                        if last.is_some_and(|l| l != ours) {
                            differ += 1;
                        }
                        last = Some(ours);
                    }
                }
            }
        }
        // (The levels are not all alike on these.)
        assert!(differ > 30, "{differ}");
    }

    /// A tool, not a test: how long the puzzles named in
    /// `PUZZLES_SOLO_TIME` (settings, with spaces between) take to make.
    #[test]
    #[ignore = "a tool: times the making of the puzzles it is given"]
    fn time_generation() {
        let Ok(list) = std::env::var("PUZZLES_SOLO_TIME") else { return };
        for p in list.split_whitespace() {
            for seed in ["time-a", "time-b"] {
                let start = std::time::Instant::now();
                let (desc, _) = with_original_generators(false, || rust_desc(p, seed));
                let given = desc.bytes().filter(u8::is_ascii_digit).count();
                println!(
                    "{p} {seed}: {:.2}s ({given} digits in the description)",
                    start.elapsed().as_secs_f64()
                );
            }
        }
    }

    #[test]
    fn large_jigsaws_are_filled_another_way() {
        for (p, diff) in [
            ("13jdt", DIFF_BLOCK),
            ("14jdb", DIFF_SIMPLE),
            ("13jxdi", DIFF_INTERSECT),
            ("20jdb", DIFF_SIMPLE),
            ("25jdt", DIFF_BLOCK),
            // Needing a guess, made in two steps.
            ("13jdu", DIFF_RECURSIVE),
            ("16jdu", DIFF_RECURSIVE),
        ] {
            let (desc, aux) = with_original_generators(false, || rust_desc(p, "large"));
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None, "{p}");
            let state = game(p, &desc);
            // One answer, the one that came with it, at the level asked
            // for and no lower.
            assert_eq!(Solo::solve(&state, &state, None).as_deref(), Ok(&aux[..]), "{p}");
            assert_eq!(solved_to(&state, diff, false).0, diff, "{p}");
            if diff > DIFF_BLOCK {
                assert!(solved_to(&state, diff - 1, false).0 > diff - 1, "{p}");
            }
            let done = Solo::execute_move(&state, aux.as_bytes()).unwrap();
            assert!(check_valid(done.cr, &done.blocks, None, None, done.xtype, &done.grid));
            assert_eq!(rust_play(p, &desc, &[&aux]), c_play(p, &desc, &[&aux]), "{p}");
        }
        // The C's way is still there when asked for,
        let theirs = c_desc("13jdt", "large");
        assert_eq!(with_original_generators(true, || rust_desc("13jdt", "large")), theirs);
        assert_ne!(with_original_generators(false, || rust_desc("13jdt", "large")), theirs);
        // and is the only way up to 12.
        let theirs = c_desc("12jdt", "large");
        assert_eq!(with_original_generators(false, || rust_desc("12jdt", "large")), theirs);
    }

    fn c_text(p: &str, desc: &str, moves: &[&str]) -> String {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mut state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            for mv in moves {
                let mv = alloc::ffi::CString::new(*mv).unwrap();
                let next = g.execute_move.unwrap()(state, mv.as_ptr());
                g.free_game.unwrap()(state);
                state = next;
            }
            assert!(g.can_format_as_text_now.unwrap()(params));
            let t = g.text_format.unwrap()(state);
            let out = CStr::from_ptr(t).to_str().unwrap().into();
            free(t as *mut c_void);
            g.free_game.unwrap()(state);
            out
        })
    }

    #[test]
    fn text_matches_c() {
        for p in ["2x2", "3x3", "2x3x", "3x2", "5j", "7jx", "4x4", "12jdt", "3x4x"] {
            let (desc, aux) = rust_desc(p, "text");
            assert!(Solo::can_format_as_text_now(&params(p)));
            let state = game(p, &desc);
            assert_eq!(Solo::text_format(&state), c_text(p, &desc, &[]), "{p}");
            let done = Solo::execute_move(&state, aux.as_bytes()).unwrap();
            assert_eq!(Solo::text_format(&done), c_text(p, &desc, &[&aux]), "{p}");
        }
        assert!(!Solo::can_format_as_text_now(&params("3x3k")));
        with_c_params("3x3k", |p| unsafe { assert!(!c().0.can_format_as_text_now.unwrap()(p)) });

        let state = game("2x2", SMALL);
        assert_eq!(Solo::text_format(&state), c_text("2x2", SMALL, &[]));
        assert!(Solo::text_format(&state).starts_with("1 . | 2 3\n. . | . .\n----+----\n"));
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        let cr = state.cr;
        DrawState {
            started: false,
            xtype: state.xtype,
            tilesize,
            grid: vec![0; cr * cr],
            pencil: vec![false; cr * cr * cr],
            hl: vec![0; cr * cr],
            entered_items: Vec::new(),
        }
    }

    fn ui() -> Ui {
        Ui { hx: 0, hy: 0, hpencil: false, hshow: false, hcursor: false, pencil_keep_highlight: true }
    }

    fn made(m: Move) -> String {
        match m {
            Move::Make(s) => s,
            Move::Unused => panic!("unused"),
            Move::NoEffect => panic!("no effect"),
            Move::UiUpdate => panic!("only the display changed"),
        }
    }

    /// A 2x2 grid with `1 . 2 3` in its top row.
    const SMALL: &str = "1a2_3l";

    #[test]
    fn highlights_and_keys() {
        let state = game("2x2", SMALL);
        let ds = drawstate(&state, 48);
        let at = |i: i32| ds.border() + i * 48 + 24;
        let click = |ui: &mut Ui, x: i32, y: i32, b: i32| {
            Solo::interpret_move(&state, ui, Some(&ds), at(x), at(y), b)
        };
        let key = |ui: &mut Ui, state: &State, b: i32| Solo::interpret_move(state, ui, None, 0, 0, b);
        let mut ui = ui();

        // A touch on an empty square highlights it; a second turns the
        // highlight to pencil, a third back.
        assert!(matches!(click(&mut ui, 1, 0, ffi::LEFT_BUTTON), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hpencil, ui.hcursor), (1, 0, true, false, false));
        assert_eq!(Solo::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "Pencil");
        click(&mut ui, 1, 0, ffi::LEFT_BUTTON);
        assert!(ui.hshow && ui.hpencil);
        assert_eq!(Solo::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "Ink");
        assert_eq!(made(key(&mut ui, &state, '4' as i32)), "P1,0,4");
        click(&mut ui, 1, 0, ffi::LEFT_BUTTON);
        assert!(ui.hshow && !ui.hpencil);
        assert_eq!(made(key(&mut ui, &state, '4' as i32)), "R1,0,4");
        // No digit above the size, and nothing for nothing where there
        // is nothing.
        assert!(matches!(key(&mut ui, &state, '5' as i32), Move::Unused));
        assert!(matches!(key(&mut ui, &state, 'a' as i32), Move::Unused));
        assert!(matches!(key(&mut ui, &state, 8), Move::Unused));
        assert!(matches!(key(&mut ui, &state, '0' as i32), Move::Unused));

        // A number given takes the highlight away,
        click(&mut ui, 0, 0, ffi::LEFT_BUTTON);
        assert!(!ui.hshow);
        // as does a touch outside the grid.
        click(&mut ui, 1, 0, ffi::LEFT_BUTTON);
        assert!(matches!(
            Solo::interpret_move(&state, &mut ui, Some(&ds), 2, 2, ffi::LEFT_BUTTON),
            Move::UiUpdate
        ));
        assert!(!ui.hshow);

        // The other button goes straight to pencil, on an empty square
        // only, and off again.
        click(&mut ui, 1, 0, ffi::RIGHT_BUTTON);
        assert!(ui.hshow && ui.hpencil);
        click(&mut ui, 1, 0, ffi::RIGHT_BUTTON);
        assert!(!ui.hshow);
        let filled = Solo::execute_move(&state, b"R1,0,4").unwrap();
        click(&mut ui, 1, 0, ffi::RIGHT_BUTTON);
        assert!(matches!(
            Solo::interpret_move(&filled, &mut ui, Some(&ds), at(1), at(0), ffi::RIGHT_BUTTON),
            Move::UiUpdate
        ));
        assert!(!ui.hshow && !ui.hpencil);

        // The keyboard's cursor goes anywhere, but changes nothing
        // given and pencils nothing filled.
        let mut ui = self::ui();
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_DOWN), Move::UiUpdate));
        assert_eq!((ui.hx, ui.hy, ui.hshow, ui.hcursor), (0, 1, true, true));
        assert_eq!(made(key(&mut ui, &state, '2' as i32)), "R0,1,2");
        key(&mut ui, &state, ffi::CURSOR_UP);
        assert!(matches!(key(&mut ui, &state, '2' as i32), Move::Unused));
        key(&mut ui, &state, ffi::CURSOR_RIGHT);
        assert_eq!(made(key(&mut ui, &state, '2' as i32)), "R1,0,2");
        assert!(matches!(key(&mut ui, &state, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert!(ui.hpencil);
        assert!(matches!(key(&mut ui, &filled, '2' as i32), Move::Unused));
        assert_eq!(made(key(&mut ui, &state, '2' as i32)), "P1,0,2");
        // Rubbing out pencil marks is a plain clear.
        let marked = Solo::execute_move(&state, b"P1,0,2").unwrap();
        assert_eq!(made(key(&mut ui, &marked, 8)), "R1,0,0");
        assert_eq!(made(key(&mut ui, &marked, ffi::CURSOR_SELECT2)), "R1,0,0");

        // Mark, in either case, cursor or none.
        assert_eq!(made(key(&mut ui, &state, 'M' as i32)), "M");
        ui.hshow = false;
        assert_eq!(made(key(&mut ui, &state, 'm' as i32)), "M");
        assert_eq!(Solo::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "");

        // Letters stand for the digits above nine, in either case.
        let big = game("4x4", &rust_desc("4x4", "keys").0);
        let empty = big.grid.iter().position(|&d| d == 0).unwrap();
        let mut ui = Ui { hx: (empty % 16) as i32, hy: (empty / 16) as i32, hshow: true, ..self::ui() };
        let (x, y) = (ui.hx, ui.hy);
        assert_eq!(made(key(&mut ui, &big, 'a' as i32)), format!("R{x},{y},10"));
        assert_eq!(made(key(&mut ui, &big, 'G' as i32)), format!("R{x},{y},16"));
        assert!(matches!(key(&mut ui, &big, 'h' as i32), Move::Unused));

        let (keys, arrows) = Solo::request_keys(&params("3x4"));
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT);
        let buttons: String = keys.iter().map(|k| char::from_u32(k.button as u32).unwrap()).collect();
        assert_eq!(buttons, "123456789abc\u{8}M");
        assert_eq!(keys[13].label.as_deref(), Some("Mark"));
    }

    #[test]
    fn the_highlight_can_go_after_each_number() {
        let state = game("2x2", SMALL);
        let ds = drawstate(&state, 48);
        let mut ui = Ui { pencil_keep_highlight: false, ..ui() };
        let (x, y) = (ds.border() + 48 + 24, ds.border() + 24);

        // Put there with the mouse, it goes once a number is entered.
        Solo::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON);
        assert_eq!(made(Solo::interpret_move(&state, &mut ui, None, 0, 0, '4' as i32)), "R1,0,4");
        assert!(!ui.hshow);
        // Even when the number changes nothing.
        Solo::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON);
        assert!(matches!(Solo::interpret_move(&state, &mut ui, None, 0, 0, 8), Move::UiUpdate));
        assert!(!ui.hshow);
        // The keyboard cursor stays whatever the setting.
        Solo::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_DOWN);
        assert_eq!(made(Solo::interpret_move(&state, &mut ui, None, 0, 0, '4' as i32)), "R1,1,4");
        assert!(ui.hshow);

        let prefs = Solo::get_prefs(&ui);
        assert_eq!(prefs.len(), 1);
        assert!(matches!(&prefs[0], ConfigItem::Boolean { value: false, .. }));
    }

    #[test]
    fn a_pencil_highlight_goes_when_its_square_fills() {
        let state = game("2x2", SMALL);
        let filled = Solo::execute_move(&state, b"R1,0,4").unwrap();

        let mut ui = Ui { hx: 1, hy: 0, hshow: true, hpencil: true, ..ui() };
        Solo::changed_state(&mut ui, Some(&state), &filled);
        assert_eq!((ui.hshow, ui.hpencil), (false, false));
        // Not the keyboard cursor, nor a plain highlight.
        let mut ui = Ui { hx: 1, hy: 0, hshow: true, hpencil: true, hcursor: true, ..self::ui() };
        Solo::changed_state(&mut ui, Some(&state), &filled);
        assert!(ui.hshow && ui.hpencil);
        let mut ui = Ui { hx: 1, hy: 0, hshow: true, ..self::ui() };
        Solo::changed_state(&mut ui, Some(&state), &filled);
        assert!(ui.hshow);
    }

    /// The C's `struct game_params`.
    #[repr(C)]
    struct CParams {
        c: c_int,
        r: c_int,
        symm: c_int,
        diff: c_int,
        kdiff: c_int,
        xtype: bool,
        killer: bool,
    }

    #[test]
    fn killer_levels_match_c() {
        // The Killer level is not in a parameter string: it is what
        // the last preset left. Below the hardest, the C as it came
        // read cages it had never worked out.
        for text in ["2x3kdu", "2x2kx", "2x3kxdi"] {
            for kdiff in DIFF_KSINGLE..=DIFF_KINTERSECT {
                for seed in 0..2 {
                    let seed = format!("level{seed}");
                    let theirs = with_c_params(text, |p| unsafe {
                        (*(p as *mut CParams)).kdiff = kdiff;
                        let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
                        let mut aux: *mut c_char = core::ptr::null_mut();
                        let desc = c().0.new_desc.unwrap()(p, rs as *mut _, &mut aux, false);
                        let out: String = CStr::from_ptr(desc).to_str().unwrap().into();
                        free(desc as *mut c_void);
                        free(aux as *mut c_void);
                        cref_random_free(rs);
                        out
                    });
                    let mut p = params(text);
                    p.kdiff = kdiff;
                    let mut rs = RandomState::new(seed.as_bytes());
                    let ours = Solo::new_desc(&p, &mut rs, false).desc;
                    assert_eq!(ours, theirs, "{text} at {kdiff} {seed}");
                }
            }
        }
    }

    #[test]
    fn sums_that_cannot_be_are_no_solution() {
        // (A generated puzzle with its first sum raised from 4 to 10.
        // The C answers with a grid that is not finished.)
        let state = game("2x2k", "p,a_____aaaa_aa_aa,10a3_7_6_9e6_5c");
        assert_eq!(
            Solo::solve(&state, &state, None).unwrap_err().to_str().unwrap(),
            "No solution exists for this puzzle"
        );
        assert_eq!(
            c_solve("2x2k", "p,a_____aaaa_aa_aa,10a3_7_6_9e6_5c").unwrap(),
            "S0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0"
        );
        let state = game("2x2k", "p,a_____aaaa_aa_aa,4a3_7_6_9e6_5c");
        assert!(Solo::solve(&state, &state, None).is_ok());
    }
}
