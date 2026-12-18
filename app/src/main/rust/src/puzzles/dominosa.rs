//! Dominosa: a full set of dominoes has been laid out in a rectangle and
//! the outlines removed; work out from the numbers where each domino is.
//!
//! Ported from `dominosa.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::findloop::FindLoop;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::laydomino::domino_layout;
use crate::random::RandomState;
use crate::sort::arraysort;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

/// nth triangular number
fn tri(n: i32) -> i32 {
    n * (n + 1) / 2
}

/// number of dominoes for value n
fn dcount(n: i32) -> i32 {
    tri(n + 1)
}

/// map a pair of numbers to a unique domino index from 0 upwards.
fn dindex(n1: i32, n2: i32) -> i32 {
    tri(n1.max(n2)) + n1.min(n2)
}

const FLASH_TIME: f32 = 0.13;

const DIFF_TRIVIAL: i32 = 0;
const DIFF_BASIC: i32 = 1;
const DIFF_HARD: i32 = 2;
const DIFF_EXTREME: i32 = 3;
const DIFF_AMBIGUOUS: i32 = 4;
const DIFFCOUNT: i32 = 5;
const DIFFNAMES: [&str; 5] = ["Trivial", "Basic", "Hard", "Extreme", "Ambiguous"];
const DIFFCHARS: &[u8; 5] = b"tbhea";

const COL_BACKGROUND: i32 = 0;
const COL_TEXT: i32 = 1;
const COL_DOMINO: i32 = 2;
const COL_DOMINOCLASH: i32 = 3;
const COL_DOMINOTEXT: i32 = 4;
const COL_EDGE: i32 = 5;
const COL_CURSOR: i32 = 6;
const COL_DOMINOCURSOR: i32 = 7;
const COL_HIGHLIGHT_1: i32 = 8;
const COL_HIGHLIGHT_2: i32 = 9;
const NCOLOURS: usize = 10;

const EDGE_L: u16 = 0x100;
const EDGE_R: u16 = 0x200;
const EDGE_T: u16 = 0x400;
const EDGE_B: u16 = 0x800;

const PREFERRED_TILESIZE: i32 = 32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    /// The highest number on a domino.
    pub n: i32,
    pub diff: i32,
}

#[derive(Clone, Debug)]
pub struct State {
    params: Params,
    w: i32,
    h: i32,
    /// The number in each square.
    numbers: Rc<Vec<i32>>,
    /// For each square, the other square of the domino the player has
    /// placed on it, or itself if none.
    grid: Vec<i32>,
    /// The barriers the player has drawn round each square.
    edges: Vec<u16>,
    completed: bool,
    cheated: bool,
}

pub struct Ui {
    /// The keyboard cursor, on a grid twice as fine as the squares so
    /// that it can sit on the boundary between two of them.
    cur_x: i32,
    cur_y: i32,
    /// Numbers picked out in colour, or -1.
    highlight_1: i32,
    highlight_2: i32,
    cur_visible: bool,
}

pub struct DrawState {
    tilesize: i32,
    visible: Vec<u64>,
}

// ----------------------------------------------------------------------
// Solver.
//
// The solver keeps, for every domino and every square, the list of
// placements (pairs of adjacent squares) not yet ruled out for it, and
// applies a series of deductions that each rule placements out. The
// order of those lists changes as entries are removed (the last entry is
// moved into the gap), and the deductions depend on that order, so all of
// it is kept exactly as in the C; only the pointers have become indices.

/// Information about a particular domino.
struct SolverDomino {
    /// The numbers on the domino.
    lo: i32,
    hi: i32,
    /// Placements not yet ruled out for this domino: this many entries
    /// of `domino_placement_lists`, from `first`.
    nplacements: usize,
    first: usize,
}

#[derive(Clone)]
struct SolverPlacement {
    /// The two squares that make up this placement.
    squares: [usize; 2],
    /// The domino that has to go in this position, if any does.
    domino: usize,
    /// The index of this placement in each square's placements array,
    /// and in that of the domino.
    spi: [usize; 2],
    dpi: usize,
    /// Whether this is still considered a possible placement.
    active: bool,
    /// Other domino placements that overlap with this one. (Maximum 6:
    /// three overlapping each square of the placement.)
    noverlaps: usize,
    overlaps: [usize; 6],
}

/// Information about a particular square.
#[derive(Clone)]
struct SolverSquare {
    /// Domino placements not yet ruled out for this square.
    nplacements: usize,
    placements: [usize; 4],
    /// The number in the square.
    number: i32,
}

struct Solver {
    n: i32,
    dc: usize,
    pc: usize,
    wh: usize,
    max_diff_used: i32,
    dominoes: Vec<SolverDomino>,
    placements: Vec<SolverPlacement>,
    squares: Vec<SolverSquare>,
    domino_placement_lists: Vec<usize>,
    squares_by_number: Vec<usize>,
    /// Scratch tables for set analysis, indexed by subset.
    subset_dominoes: Vec<u16>,
    subset_adjacent: Vec<u16>,
    fls: FindLoop,
    wh_scratch: Vec<i32>,
    pc_scratch: Vec<i32>,
    pc_scratch2: Vec<i32>,
    dc_scratch: Vec<usize>,
    dsf_scratch: Dsf,
}

impl Solver {
    fn new(n: i32) -> Solver {
        let dc = dcount(n) as usize;
        let (w, h) = ((n + 2) as usize, (n + 1) as usize);
        let wh = w * h;
        let pc = (w - 1) * h + w * (h - 1);

        let mut dominoes = Vec::with_capacity(dc);
        for hi in 0..=n {
            for lo in 0..=hi {
                debug_assert!(dominoes.len() as i32 == dindex(hi, lo));
                dominoes.push(SolverDomino { lo, hi, nplacements: 0, first: 0 });
            }
        }

        let mut squares = vec![SolverSquare { nplacements: 0, placements: [0; 4], number: 0 }; wh];

        let blank = SolverPlacement {
            squares: [0; 2],
            domino: 0,
            spi: [0; 2],
            dpi: 0,
            active: false,
            noverlaps: 0,
            overlaps: [0; 6],
        };
        let mut placements = Vec::with_capacity(pc);
        for y in 0..h - 1 {
            for x in 0..w {
                placements.push(SolverPlacement { squares: [y * w + x, (y + 1) * w + x], ..blank.clone() });
            }
        }
        for y in 0..h {
            for x in 0..w - 1 {
                placements.push(SolverPlacement { squares: [y * w + x, y * w + x + 1], ..blank.clone() });
            }
        }
        assert!(placements.len() == pc);

        // Set up the full placement lists for all squares, temporarily,
        // so as to use them to calculate the overlap lists.
        for (pi, p) in placements.iter_mut().enumerate() {
            for si in 0..2 {
                let sq = &mut squares[p.squares[si]];
                p.spi[si] = sq.nplacements;
                sq.placements[sq.nplacements] = pi;
                sq.nplacements += 1;
            }
        }

        // Actually calculate the overlap lists.
        for pi in 0..pc {
            for si in 0..2 {
                let sq = &squares[placements[pi].squares[si]];
                for j in 0..sq.nplacements {
                    let q = sq.placements[j];
                    if q != pi {
                        let p = &mut placements[pi];
                        p.overlaps[p.noverlaps] = q;
                        p.noverlaps += 1;
                    }
                }
            }
        }

        Solver {
            n,
            dc,
            pc,
            wh,
            max_diff_used: DIFF_TRIVIAL,
            dominoes,
            placements,
            squares,
            domino_placement_lists: vec![0; pc],
            squares_by_number: Vec::new(),
            subset_dominoes: Vec::new(),
            subset_adjacent: Vec::new(),
            fls: FindLoop::new(wh),
            wh_scratch: vec![0; wh],
            pc_scratch: vec![0; pc],
            pc_scratch2: vec![0; pc],
            dc_scratch: vec![0; dc],
            dsf_scratch: Dsf::new_flip(pc),
        }
    }

    /// Starts again on a grid of numbers, with every placement possible.
    fn setup_grid(&mut self, numbers: &[i32]) {
        for (sq, &number) in self.squares.iter_mut().zip(numbers) {
            sq.nplacements = 0;
            sq.number = number;
        }
        self.squares_by_number.clear();

        for p in self.placements.iter_mut() {
            p.domino = dindex(self.squares[p.squares[0]].number, self.squares[p.squares[1]].number) as usize;
        }

        for d in self.dominoes.iter_mut() {
            d.nplacements = 0;
        }
        for p in &self.placements {
            self.dominoes[p.domino].nplacements += 1;
        }
        let mut j = 0;
        for d in self.dominoes.iter_mut() {
            d.first = j;
            j += d.nplacements;
            d.nplacements = 0;
        }
        for (pi, p) in self.placements.iter_mut().enumerate() {
            let d = &mut self.dominoes[p.domino];
            p.dpi = d.nplacements;
            self.domino_placement_lists[d.first + d.nplacements] = pi;
            d.nplacements += 1;
            p.active = true;
        }

        for (pi, p) in self.placements.iter_mut().enumerate() {
            for j in 0..2 {
                let sq = &mut self.squares[p.squares[j]];
                p.spi[j] = sq.nplacements;
                sq.placements[sq.nplacements] = pi;
                sq.nplacements += 1;
            }
        }

        self.max_diff_used = DIFF_TRIVIAL;
    }

    /// The `i`th remaining placement of domino `d`.
    fn dplace(&self, d: usize, i: usize) -> usize {
        self.domino_placement_lists[self.dominoes[d].first + i]
    }

    /// Given two placements p,q that overlap, returns si such that
    /// p.squares[si] is the square also in q.
    fn common_square_index(&self, p: usize, q: usize) -> usize {
        let (p, q) = (&self.placements[p], &self.placements[q]);
        if p.squares[0] == q.squares[0] || p.squares[0] == q.squares[1] {
            0
        } else {
            1
        }
    }

    /// The square of placement `p` that is not `sq`.
    fn other_square(&self, p: usize, sq: usize) -> usize {
        let p = &self.placements[p];
        p.squares[0] + p.squares[1] - sq
    }

    fn rule_out_placement(&mut self, pi: usize) {
        let (di, i) = {
            let p = &mut self.placements[pi];
            p.active = false;
            (p.domino, p.dpi)
        };

        let d = &mut self.dominoes[di];
        debug_assert!(self.domino_placement_lists[d.first + i] == pi);
        d.nplacements -= 1;
        if d.nplacements != i {
            let moved = self.domino_placement_lists[d.first + d.nplacements];
            self.domino_placement_lists[d.first + i] = moved;
            self.placements[moved].dpi = i;
        }

        for si in 0..2 {
            let (sqi, i) = (self.placements[pi].squares[si], self.placements[pi].spi[si]);
            let sq = &mut self.squares[sqi];
            debug_assert!(sq.placements[i] == pi);
            sq.nplacements -= 1;
            if sq.nplacements != i {
                let moved = sq.placements[sq.nplacements];
                sq.placements[i] = moved;
                let j = if self.placements[moved].squares[0] == sqi { 0 } else { 1 };
                self.placements[moved].spi[j] = i;
            }
        }
    }

    /// If a domino has only one placement left, nothing else can overlap
    /// it.
    fn deduce_domino_single_placement(&mut self, di: usize) -> bool {
        if self.dominoes[di].nplacements != 1 {
            return false;
        }
        let p = self.dplace(di, 0);
        let mut done_something = false;
        for oi in 0..self.placements[p].noverlaps {
            let q = self.placements[p].overlaps[oi];
            if self.placements[q].active {
                done_something = true;
                self.rule_out_placement(q);
            }
        }
        done_something
    }

    /// If a square has only one placement left, the domino that goes
    /// there cannot go anywhere else.
    fn deduce_square_single_placement(&mut self, si: usize) -> bool {
        if self.squares[si].nplacements != 1 {
            return false;
        }
        let p = self.squares[si].placements[0];
        let d = self.placements[p].domino;
        if self.dominoes[d].nplacements <= 1 {
            return false; // we already knew everything this would tell us
        }
        while self.dominoes[d].nplacements > 1 {
            let first = self.dplace(d, 0);
            let victim = if first == p { self.dplace(d, 1) } else { first };
            self.rule_out_placement(victim);
        }
        true
    }

    /// If every placement left for a square is of the same domino, that
    /// domino cannot go anywhere that does not cover the square.
    fn deduce_square_single_domino(&mut self, si: usize) -> bool {
        let sq = &self.squares[si];
        if sq.nplacements < 2 {
            return false;
        }
        let d = self.placements[sq.placements[0]].domino;
        if (1..sq.nplacements).any(|i| self.placements[sq.placements[i]].domino != d) {
            return false; // not all the same domino
        }
        if self.dominoes[d].nplacements <= sq.nplacements {
            return false; // no other placements of d to rule out
        }
        for i in (0..self.dominoes[d].nplacements).rev() {
            let p = self.dplace(d, i);
            if !self.placements[p].squares.contains(&si) {
                self.rule_out_placement(p);
            }
        }
        true
    }

    /// A placement that overlaps every remaining placement of some domino
    /// would leave that domino nowhere to go.
    fn deduce_domino_must_overlap(&mut self, di: usize) -> bool {
        let nplacements = self.dominoes[di].nplacements;
        if nplacements < 2 {
            return false;
        }

        // Initialise our set of overlapped placements with all the active
        // ones overlapped by placements[0].
        let mut intersection = [0usize; 6];
        let mut nintersection = 0;
        let p = &self.placements[self.dplace(di, 0)];
        for &q in &p.overlaps[..p.noverlaps] {
            if self.placements[q].active {
                intersection[nintersection] = q;
                nintersection += 1;
            }
        }

        // Now loop over the other placements of d, winnowing that set.
        for j in 1..nplacements {
            let p = &self.placements[self.dplace(di, j)];
            let old_n = nintersection;
            nintersection = 0;
            for k in 0..old_n {
                if p.overlaps[..p.noverlaps].contains(&intersection[k]) {
                    intersection[nintersection] = intersection[k];
                    nintersection += 1;
                }
            }
        }

        if nintersection == 0 {
            return false; // no new exclusions
        }
        for &p in &intersection[..nintersection] {
            self.rule_out_placement(p);
        }
        true
    }

    /// A placement is impossible if it would leave a neighbouring square
    /// with nothing but a second copy of the same domino.
    fn deduce_local_duplicate(&mut self, pi: usize) -> bool {
        if !self.placements[pi].active {
            return false;
        }
        let d = self.placements[pi].domino;
        for i in 0..self.placements[pi].noverlaps {
            let q = self.placements[pi].overlaps[i];
            if !self.placements[q].active {
                continue;
            }
            // Find the square of q that _isn't_ part of p.
            let sq = &self.squares[self.placements[q].squares[1 - self.common_square_index(q, pi)]];
            let forced =
                sq.placements[..sq.nplacements].iter().all(|&r| r == q || self.placements[r].domino == d);
            if forced {
                // Every possible placement for sq is either q itself, or
                // another copy of d. Success! We can rule out p.
                self.rule_out_placement(pi);
                return true;
            }
        }
        false
    }

    /// A placement is impossible if it would leave two neighbouring
    /// squares each needing a copy of one and the same other domino.
    fn deduce_local_duplicate_2(&mut self, pi: usize) -> bool {
        if !self.placements[pi].active {
            return false;
        }

        // Iterate over pairs of placements qi,qj overlapping p.
        let noverlaps = self.placements[pi].noverlaps;
        for i in 0..noverlaps {
            let qi = self.placements[pi].overlaps[i];
            if !self.placements[qi].active {
                continue;
            }
            // Find the square of qi that _isn't_ part of p.
            let sqi_index = self.placements[qi].squares[1 - self.common_square_index(qi, pi)];
            let sqi = &self.squares[sqi_index];

            // The one domino all its other placements are of, if so.
            let mut di = None;
            let mut single = true;
            for &pk in &sqi.placements[..sqi.nplacements] {
                if pk == qi {
                    continue; // not counting qi itself
                }
                match di {
                    None => di = Some(self.placements[pk].domino),
                    Some(d) if d != self.placements[pk].domino => {
                        single = false;
                        break;
                    }
                    Some(_) => {}
                }
            }
            let Some(di) = di.filter(|_| single) else {
                continue;
            };

            // Now find an appropriate qj != qi.
            for j in 0..noverlaps {
                let qj = self.placements[pi].overlaps[j];
                if j == i || !self.placements[qj].active {
                    continue;
                }
                let sqj = &self.squares[self.placements[qj].squares[1 - self.common_square_index(qj, pi)]];
                let mut found_di = false;
                let mut ok = true;
                for &pk in &sqj.placements[..sqj.nplacements] {
                    if pk == qj {
                        continue; // not counting qj itself
                    }
                    if self.placements[pk].domino != di {
                        ok = false; // found a different domino
                        break;
                    }
                    if self.placements[pk].squares.contains(&sqi_index) {
                        ok = false; // sqi,sqj can be joined to each other
                        break;
                    }
                    found_di = true;
                }
                if !ok || !found_di {
                    continue;
                }
                // Every placement for either of sqi and sqj is a copy of
                // di, except for the ones that overlap p. Success! We
                // can rule out p.
                self.rule_out_placement(pi);
                return true;
            }
        }
        false
    }

    /// A placement is impossible if it would cut the remaining
    /// possibilities into two areas with an odd number of squares each.
    fn deduce_parity(&mut self) -> bool {
        let mut done_something = false;

        // Run findloop, aka Tarjan's bridge-finding algorithm, on the
        // graph whose vertices are squares, with two vertices separated
        // by an edge iff some not-yet-ruled-out domino placement covers
        // them both.
        let (squares, placements) = (&self.squares, &self.placements);
        self.fls.run(self.wh, |vertex, out| {
            let sq = &squares[vertex];
            for &p in &sq.placements[..sq.nplacements] {
                let p = &placements[p];
                out.push((p.squares[0] + p.squares[1] - vertex) as i32);
            }
        });

        // Now, any placement whose edge is a bridge and has an even
        // number of squares on each side must be ruled out.
        for pi in 0..self.pc {
            let p = &self.placements[pi];
            if !p.active {
                continue;
            }
            let Some((size0, size1)) = self.fls.is_bridge(p.squares[0], p.squares[1]) else {
                continue;
            };
            // To make a deduction, size0 and size1 must both be even,
            // i.e. after placing this domino decrements each by 1 they
            // would both become odd and untileable areas.
            if (size0 | size1) & 1 != 0 {
                continue;
            }
            self.rule_out_placement(pi);
            done_something = true;
        }
        done_something
    }

    /// Set analysis: if some squares showing one number can between them
    /// only be covered by as many dominoes as there are squares, those
    /// dominoes cannot go anywhere else. With `doubles`, the trickier
    /// cases where two of the squares are adjacent (so that the double
    /// could cover both) are considered as well.
    fn deduce_set(&mut self, doubles: bool) -> bool {
        const MAX_SQUARES: usize = 16;
        let mut domino_sets = [0u64; MAX_SQUARES];
        let mut adjacent = [0u64; MAX_SQUARES];
        let mut ds = [0usize; 64];
        let mut done_something = false;

        // Squares in order of their numbers, then of position.
        let mut by_number = core::mem::take(&mut self.squares_by_number);
        if by_number.is_empty() {
            by_number.extend(0..self.wh);
            by_number.sort_by_key(|&si| (self.squares[si].number, si));
        }

        let mut sqp = 0;
        for num in 0..=self.n {
            // Find the bounds of the subinterval of squares_by_number
            // containing squares with this particular number.
            let start = sqp;
            while sqp < self.wh && self.squares[by_number[sqp]].number == num {
                sqp += 1;
            }
            let sqs = &by_number[start..sqp];
            let nsq = sqs.len();

            // Now sqs[0], ..., sqs[nsq-1] are the squares containing
            // 'num'.
            if nsq > MAX_SQUARES {
                continue;
            }

            for (i, &sq) in sqs.iter().enumerate() {
                self.wh_scratch[sq] = i as i32;
            }
            adjacent[..nsq].fill(0);

            for (i, &sqi) in sqs.iter().enumerate() {
                let sq = &self.squares[sqi];
                let mut mask = 0u64;
                for &p in &sq.placements[..sq.nplacements] {
                    let d = self.placements[p].domino;
                    let othernum = self.dominoes[d].lo + self.dominoes[d].hi - num;
                    mask |= 1 << othernum;
                    ds[othernum as usize] = d; // so we can find them later
                    if othernum == num {
                        // If this domino is a double, it links the
                        // square it's in with another one of ours.
                        let i2 = self.wh_scratch[self.other_square(p, sqi)] as usize;
                        adjacent[i] |= 1 << i2;
                        adjacent[i2] |= 1 << i;
                    }
                }
                domino_sets[i] = mask;
            }

            // The C works out, for every subset afresh, the dominoes its
            // squares can inhabit and whether any two of them are
            // adjacent. Here both come from tables built up from the
            // subset with its lowest square removed, which is the same
            // answer for much less work. (Numbers and squares both fit
            // in 16 bits, given MAX_SQUARES.)
            let mut subset_dominoes = core::mem::take(&mut self.subset_dominoes);
            let mut subset_adjacent = core::mem::take(&mut self.subset_adjacent);
            subset_dominoes.clear();
            subset_adjacent.clear();
            subset_dominoes.push(0u16);
            subset_adjacent.push(0u16);
            for squares in 1usize..1 << nsq {
                let low = squares.trailing_zeros() as usize;
                let rest = squares & (squares - 1);
                subset_dominoes.push(subset_dominoes[rest] | domino_sets[low] as u16);
                subset_adjacent.push(subset_adjacent[rest] | adjacent[low] as u16);
            }

            let mut squares_done = 0u64;

            for squares in 0u64..1 << nsq {
                // We don't do set analysis on the same square of the grid
                // more than once in this loop. Otherwise you generate
                // pointlessly overcomplicated diagnostics for simpler
                // follow-up deductions.
                if squares & squares_done != 0 {
                    continue;
                }

                // Make the set of dominoes that these squares can
                // inhabit.
                let dominoes = subset_dominoes[squares as usize] as u64;
                let nsquares = squares.count_ones() as i32;
                let got_adj_squares = subset_adjacent[squares as usize] as u64 & squares != 0;

                // Count them.
                let ndominoes = dominoes.count_ones() as i32;

                // Do the two sets have the right relative size?
                let (rule_out_nondoubles, min_nused_for_double) = if !got_adj_squares {
                    // The normal case, in which every possible domino
                    // placement involves at most _one_ of these squares.
                    //
                    // This is exactly analogous to the set analysis
                    // deductions in many other puzzles: if our N squares
                    // between them have to account for N distinct
                    // dominoes, with exactly one of those dominoes to
                    // each square, then all those dominoes correspond to
                    // all of those squares and we can rule out any
                    // placement of the same dominoes appearing elsewhere.
                    if ndominoes != nsquares {
                        continue;
                    }
                    (true, 1)
                } else {
                    if !doubles {
                        continue; // not at this difficulty level
                    }
                    // But in Dominosa, there's a special case if _two_
                    // squares in this set can possibly both be covered by
                    // the same double domino. (I.e. if they are adjacent,
                    // and moreover, the double-domino placement
                    // containing both is not yet ruled out.)
                    //
                    // In that situation, the simple argument doesn't hold
                    // up, because the N squares might be covered by N-1
                    // dominoes - or, put another way, if you list the
                    // containing domino for each of the squares, they
                    // might not be all distinct.
                    //
                    // In that situation, we can still do something, but
                    // the details vary, and there are two further cases.
                    if ndominoes == nsquares - 1 {
                        // Suppose there is one _more_ square in our set
                        // than there are dominoes it can involve. For
                        // example, suppose we had four '0' squares which
                        // between them could contain only the 0-0, 0-1
                        // and 0-2 dominoes.
                        //
                        // Then that can only work at all if the 0-0
                        // covers two of those squares - and in that
                        // situation that _must_ be what's happened.
                        //
                        // So we can rule out the 0-1 and 0-2 dominoes (in
                        // this example) in any placement that doesn't use
                        // one of the squares in this set. And we can rule
                        // out a placement of the 0-0 even if it uses
                        // _one_ square from this set: in this situation,
                        // we have to rule out the double domino unless
                        // it uses _two_ squares from our set.
                        (true, 2)
                    } else if ndominoes == nsquares {
                        // Now suppose the numbers are equal, with the
                        // same four squares and the same three dominoes
                        // plus 0-3, say. Then at least one of those
                        // squares must be used by the double, since
                        // otherwise the four squares would need four
                        // distinct non-double dominoes; so only the
                        // double can be ruled out elsewhere.
                        (false, 1)
                    } else {
                        continue;
                    }
                };

                // Skip sets of size 1, or whose complement has size 1.
                // Those can be handled by a simpler analysis, and should
                // be, for more sensible solver diagnostics.
                if ndominoes <= 1 || ndominoes >= nsq as i32 - 1 {
                    continue;
                }

                // We've found a set! That means we can rule out any
                // placement of these squares in a domino that would use
                // one of the wrong dominoes, and any placement of those
                // dominoes that doesn't use (enough of) these squares.
                if rule_out_nondoubles {
                    squares_done |= squares;
                }

                let mut reported = false;
                for bitpos in 0..nsq {
                    if dominoes >> bitpos & 1 == 0 {
                        continue;
                    }
                    let d = ds[bitpos];
                    let double = self.dominoes[d].lo == self.dominoes[d].hi;

                    for i in (0..self.dominoes[d].nplacements).rev() {
                        let p = self.dplace(d, i);

                        // Count how many of our squares this placement
                        // uses.
                        let nused = self.placements[p]
                            .squares
                            .iter()
                            .filter(|&&sq2| {
                                self.squares[sq2].number == num && squares >> self.wh_scratch[sq2] & 1 != 0
                            })
                            .count();

                        // See if that's too many to rule it out.
                        if double {
                            if nused >= min_nused_for_double {
                                continue;
                            }
                        } else if nused > 0 || !rule_out_nondoubles {
                            continue;
                        }

                        if !reported {
                            reported = true;
                            done_something = true;
                            // In case we didn't do this above.
                            squares_done |= squares;
                        }
                        self.rule_out_placement(p);
                    }
                }
            }

            self.subset_dominoes = subset_dominoes;
            self.subset_adjacent = subset_adjacent;
        }

        self.squares_by_number = by_number;
        done_something
    }

    /// Forcing chains: a square with exactly two placements left links
    /// them, so that ruling one out forces the other. Chains of such
    /// links divide placements into classes that stand or fall together,
    /// each with an opposite class of which exactly the reverse is true.
    fn deduce_forcing_chain(&mut self) -> bool {
        let pc = self.pc;
        let mut done_something = false;

        // Start by identifying chains of placements which must all occur
        // together if any of them occurs. We do this by making
        // dsf_scratch a flip dsf binding the placements into an
        // equivalence class for each entire forcing chain, with the two
        // possible sets of dominoes for the chain listed as inverses.
        self.dsf_scratch.reinit();
        for sq in &self.squares {
            if sq.nplacements == 2 {
                self.dsf_scratch.merge_flip(sq.placements[0], sq.placements[1], true);
            }
        }

        // Now read out the whole dsf into pc_scratch, flattening its
        // structured data into a simple integer id per chain of dominoes
        // that must occur together.
        //
        // The integer ids have the property that any two that differ only
        // in the lowest bit (i.e. of the form {2n,2n+1}) represent
        // complementary chains, each of which rules out the other.
        for pi in 0..pc {
            let (c, inv) = self.dsf_scratch.canonify_flip(pi);
            self.pc_scratch[pi] = c as i32 * 2 + inv as i32;
        }

        // Identify chains that contain a duplicate domino, and rule them
        // out. We do this by making a list of the placement indices in
        // pc_scratch2, sorted by (chain id, domino id), so that dupes
        // become adjacent.
        let mut order = core::mem::take(&mut self.pc_scratch2);
        for (pi, slot) in order.iter_mut().enumerate() {
            *slot = pi as i32;
        }
        {
            let (chains, placements) = (&self.pc_scratch, &self.placements);
            arraysort(&mut order, |&a, &b| {
                let (a, b) = (a as usize, b as usize);
                chains[a].cmp(&chains[b]).then(placements[a].domino.cmp(&placements[b].domino))
            });
        }

        let mut j = 0;
        while j < pc {
            let ci = self.pc_scratch[order[j] as usize];
            let cstart = j;
            while j < pc && self.pc_scratch[order[j] as usize] == ci {
                j += 1;
            }
            let climit = j;

            // Now look for a duplicate domino within that chain.
            let duplicated = (cstart..climit.saturating_sub(1)).any(|k| {
                self.placements[order[k] as usize].domino == self.placements[order[k + 1] as usize].domino
            });
            if !duplicated {
                continue;
            }

            for k in cstart..climit {
                self.rule_out_placement(order[k] as usize);
            }
            done_something = true;
        }

        if done_something {
            self.pc_scratch2 = order;
            return true;
        }

        // A second way in which a whole forcing chain can be ruled out is
        // if it contains all the dominoes that would occupy a particular
        // square: then if all those dominoes were placed (in other
        // squares), nothing would be left for that square.
        //
        // For this we re-sort the placement list by domino and then
        // chain, so that we can easily find a sorted list of chains per
        // domino.
        for (pi, slot) in order.iter_mut().enumerate() {
            *slot = pi as i32;
        }
        {
            let (chains, placements) = (&self.pc_scratch, &self.placements);
            arraysort(&mut order, |&a, &b| {
                let (a, b) = (a as usize, b as usize);
                placements[a].domino.cmp(&placements[b].domino).then(chains[a].cmp(&chains[b]))
            });
        }

        // Store a lookup table of the first entry in the list
        // corresponding to each domino.
        let mut di = 0;
        for j in 0..pc {
            while di <= self.placements[order[j] as usize].domino {
                self.dc_scratch[di] = j;
                di += 1;
            }
        }
        // Dominoes after the last one that appears in the grid at all
        // (which a description written by hand may have) have no entries.
        // Upstream asserts that there are none such.
        while di < self.dc {
            self.dc_scratch[di] = pc;
            di += 1;
        }

        for si in 0..self.wh {
            let nplacements = self.squares[si].nplacements;
            if nplacements < 2 {
                continue; // too simple to be worth trying
            }

            // Start by identifying the chains that have a placement
            // covering this square: those can never be ruled out by this
            // argument, since placing them fills the square.
            let mut exclude = [0i32; 4];
            for j in 0..nplacements {
                exclude[j] = self.pc_scratch[self.squares[si].placements[j]];
            }
            let exclude = &exclude[..nplacements];

            // Now intersect the lists of chains containing each of the
            // dominoes this square could be part of, keeping the result
            // in wh_scratch.
            let mut listsize = 0;
            for j in 0..nplacements {
                let d = self.placements[self.squares[si].placements[j]].domino;
                let mut listpos = 0;
                let mut listout = 0;

                let mut k = self.dc_scratch[d];
                while k < pc && self.placements[order[k] as usize].domino == d {
                    let placement = order[k] as usize;
                    k += 1;
                    let chain = self.pc_scratch[placement];

                    if !self.placements[placement].active {
                        continue;
                    }

                    let mut keep = if j == 0 {
                        true
                    } else {
                        while listpos < listsize && self.wh_scratch[listpos] < chain {
                            listpos += 1;
                        }
                        listpos < listsize && self.wh_scratch[listpos] == chain
                    };

                    if exclude.contains(&chain) {
                        keep = false;
                    }

                    if keep {
                        self.wh_scratch[listout] = chain;
                        listout += 1;
                    }
                }

                listsize = listout;
                if listsize == 0 {
                    break; // ruled out all chains; terminate loop early
                }
            }

            for listpos in 0..listsize {
                let chain = self.wh_scratch[listpos];
                // We've found a chain we can rule out.
                for pi in 0..pc {
                    if self.pc_scratch[pi] == chain {
                        self.rule_out_placement(pi);
                    }
                }
                done_something = true;
            }
        }

        // Another thing you can do with forcing chains, besides ruling
        // out a whole one at a time, is to look at each pair of chains
        // that overlap each other. Each such pair gives you two sets of
        // domino placements, such that if either set is not placed, then
        // the other one must be.
        //
        // This means that any domino which has a placement in _both_
        // chains of a pair must occupy one of those two placements, i.e.
        // we can rule that domino out anywhere else it might appear.
        for di in 0..self.dc {
            let nplacements = self.dominoes[di].nplacements;
            if nplacements <= 2 {
                continue; // not enough placements to rule one out
            }

            'pairs: for j in 0..nplacements - 1 {
                let cj = self.pc_scratch[self.dplace(di, j)];
                for k in j + 1..nplacements {
                    let ck = self.pc_scratch[self.dplace(di, k)];
                    if cj ^ ck == 1 {
                        for i in (0..self.dominoes[di].nplacements).rev() {
                            if i != j && i != k {
                                let p = self.dplace(di, i);
                                self.rule_out_placement(p);
                            }
                        }
                        done_something = true;
                        break 'pairs;
                    }
                }
            }
        }

        self.pc_scratch2 = order;
        done_something
    }

    /// Returns 0, 1, 2 for impossible, uniquely soluble, ambiguous.
    fn run(&mut self, max_diff_allowed: i32) -> i32 {
        loop {
            let mut done_something = false;

            for di in 0..self.dc {
                done_something |= self.deduce_domino_single_placement(di);
            }
            if done_something {
                self.max_diff_used = self.max_diff_used.max(DIFF_TRIVIAL);
                continue;
            }

            for si in 0..self.wh {
                done_something |= self.deduce_square_single_placement(si);
            }
            if done_something {
                self.max_diff_used = self.max_diff_used.max(DIFF_TRIVIAL);
                continue;
            }

            if max_diff_allowed <= DIFF_TRIVIAL {
                break;
            }

            for si in 0..self.wh {
                done_something |= self.deduce_square_single_domino(si);
            }
            if done_something {
                self.max_diff_used = self.max_diff_used.max(DIFF_BASIC);
                continue;
            }

            for di in 0..self.dc {
                done_something |= self.deduce_domino_must_overlap(di);
            }
            if done_something {
                self.max_diff_used = self.max_diff_used.max(DIFF_BASIC);
                continue;
            }

            for pi in 0..self.pc {
                done_something |= self.deduce_local_duplicate(pi);
            }
            if done_something {
                self.max_diff_used = self.max_diff_used.max(DIFF_BASIC);
                continue;
            }

            for pi in 0..self.pc {
                done_something |= self.deduce_local_duplicate_2(pi);
            }
            if done_something {
                self.max_diff_used = self.max_diff_used.max(DIFF_BASIC);
                continue;
            }

            if self.deduce_parity() {
                self.max_diff_used = self.max_diff_used.max(DIFF_BASIC);
                continue;
            }

            if max_diff_allowed <= DIFF_BASIC {
                break;
            }

            if self.deduce_set(false) {
                self.max_diff_used = self.max_diff_used.max(DIFF_HARD);
                continue;
            }

            if max_diff_allowed <= DIFF_HARD {
                break;
            }

            if self.deduce_set(true) {
                self.max_diff_used = self.max_diff_used.max(DIFF_EXTREME);
                continue;
            }

            if self.deduce_forcing_chain() {
                self.max_diff_used = self.max_diff_used.max(DIFF_EXTREME);
                continue;
            }

            break;
        }

        if self.dominoes.iter().any(|d| d.nplacements == 0) {
            return 0;
        }
        if self.dominoes.iter().any(|d| d.nplacements > 1) {
            return 2;
        }
        1
    }

    /// What the solver has worked out, as a move: a barrier wherever a
    /// placement is ruled out, and a domino wherever one is certain.
    fn solution_move_string(&self) -> String {
        let mut ret = String::from("S");
        for pass in 0..2 {
            for p in &self.placements {
                if pass == 0 {
                    // Emit a barrier if this placement is ruled out for
                    // the domino.
                    if p.active {
                        continue;
                    }
                } else {
                    // Emit a domino if this placement is the only one not
                    // ruled out.
                    if !p.active || self.dominoes[p.domino].nplacements > 1 {
                        continue;
                    }
                }
                let _ =
                    write!(ret, ";{}{},{}", if pass == 0 { 'E' } else { 'D' }, p.squares[0], p.squares[1]);
            }
        }
        ret
    }
}

// ----------------------------------------------------------------------
// Generator.

/// A domino value (i.e. number pair), indexed by `dindex`.
#[derive(Clone, Copy)]
struct AllocVal {
    lo: i32,
    hi: i32,
    /// Whether this pair of numbers already appears side by side
    /// somewhere other than on its own domino.
    confounder: bool,
}

struct Alloc {
    n: i32,
    w: i32,
    h: i32,
    dc: usize,
    /// The domino layout: `layout[i]` gives the index of the other square
    /// in the same domino as square i.
    layout: Vec<i32>,
    /// The output array, containing a number in every square.
    numbers: Vec<i32>,
    vals: Vec<AllocVal>,
    /// Domino locations, in order of their first squares.
    locs: Vec<[i32; 2]>,
    wh_scratch: Vec<i32>,
    wh2_scratch: Vec<i32>,
}

impl Alloc {
    fn new(n: i32) -> Alloc {
        let (w, h) = (n + 2, n + 1);
        let wh = (w * h) as usize;
        let dc = dcount(n) as usize;
        let mut vals = Vec::with_capacity(dc);
        for hi in 0..=n {
            for lo in 0..=hi {
                vals.push(AllocVal { lo, hi, confounder: false });
            }
        }
        Alloc {
            n,
            w,
            h,
            dc,
            layout: Vec::new(),
            numbers: vec![0; wh],
            vals,
            locs: Vec::with_capacity(dc),
            wh_scratch: vec![0; wh],
            wh2_scratch: vec![0; wh * 2],
        }
    }

    fn make_layout(&mut self, rs: &mut RandomState) {
        self.layout = domino_layout(self.w, self.h, rs);
        self.locs.clear();
        for (i, &other) in self.layout.iter().enumerate() {
            if other > i as i32 {
                self.locs.push([i as i32, other]);
            }
        }
        assert!(self.locs.len() == self.dc);
    }

    /// Assigns the dominoes to the layout completely at random.
    fn trivial(&mut self, rs: &mut RandomState) {
        let dc = self.dc;
        for i in 0..dc {
            self.wh_scratch[i] = i as i32;
        }
        rs.shuffle(&mut self.wh_scratch[..dc]);
        for i in 0..dc {
            let val = self.vals[self.wh_scratch[i] as usize];
            let loc = self.locs[i];
            let which_lo = rs.upto(2) as usize;
            self.numbers[loc[which_lo] as usize] = val.lo;
            self.numbers[loc[1 - which_lo] as usize] = val.hi;
        }
    }

    /// Given a domino location in the form of two square indices, the
    /// next domino location along in a particular direction: the pair of
    /// squares to one side of it, if they are a domino in the layout.
    fn find_neighbour(&self, p0: i32, p1: i32) -> Option<(usize, usize)> {
        let (w, h) = (self.w, self.h);
        let (x0, y0, x1, y1) = (p0 % w, p0 / w, p1 % w, p1 / w);
        let (dy, dx) = (y1 - y0, x1 - x0);
        let (nx0, ny0, nx1, ny1) = (x0 + dy, y0 - dx, x1 + dy, y1 - dx);

        // (The lower limits on the second square are 1, not 0, in the
        // original too.)
        if !(nx0 >= 0 && nx0 < w && ny0 >= 0 && ny0 < h && nx1 >= 1 && nx1 < w && ny1 >= 1 && ny1 < h) {
            return None; // out of bounds
        }

        let (np0, np1) = (ny0 * w + nx0, ny1 * w + nx1);
        if self.layout[np0 as usize] != np1 {
            return None; // not a domino
        }
        Some((np0 as usize, np1 as usize))
    }

    /// Whether putting `val` on the squares `lo_sq` (low number) and
    /// `hi_sq` would make a 2x2 block with the domino beside it that
    /// could be tiled the other way to the same effect.
    fn blocked_by_neighbour(&self, lo_sq: i32, hi_sq: i32, val: AllocVal) -> bool {
        self.find_neighbour(lo_sq, hi_sq)
            .is_some_and(|(n0, n1)| self.numbers[n0] == val.hi || self.numbers[n1] == val.lo)
    }

    /// Assigns the dominoes at random, avoiding the commonest cause of a
    /// second solution. Fails if a domino cannot be placed either way
    /// round.
    fn try_unique(&mut self, rs: &mut RandomState) -> bool {
        let dc = self.dc;
        for i in 0..dc {
            self.wh_scratch[i] = i as i32;
        }
        rs.shuffle(&mut self.wh_scratch[..dc]);
        for i in 0..dc {
            self.wh2_scratch[i] = i as i32;
        }
        rs.shuffle(&mut self.wh2_scratch[..dc]);

        self.numbers.fill(-1);

        for i in 0..dc {
            let val = self.vals[self.wh_scratch[i] as usize];
            let loc = self.locs[self.wh2_scratch[i] as usize];

            let can_lo_0 = !self.blocked_by_neighbour(loc[0], loc[1], val);
            let can_lo_1 = !self.blocked_by_neighbour(loc[1], loc[0], val);

            let which_lo = match (can_lo_0, can_lo_1) {
                (false, false) => return false, // layout failed
                (true, true) => rs.upto(2) as usize,
                (true, false) => 0,
                (false, true) => 1,
            };

            self.numbers[loc[which_lo] as usize] = val.lo;
            self.numbers[loc[1 - which_lo] as usize] = val.hi;
        }

        true
    }

    /// The squares next to `p`, in the order the C tries them.
    fn around(&self, p: i32) -> impl Iterator<Item = i32> + '_ {
        let (x, y) = (p % self.w, p / self.w);
        [(1, 0), (0, 1), (-1, 0), (0, -1)].into_iter().filter_map(move |(dx, dy)| {
            let (x1, y1) = (x + dx, y + dy);
            (x1 >= 0 && x1 < self.w && y1 >= 0 && y1 < self.h).then_some(y1 * self.w + x1)
        })
    }

    /// Assigns the dominoes so that every pair of numbers also appears
    /// side by side somewhere it is not a domino (a "confounder"), which
    /// leaves the easy deductions nothing to start from. Fails if it
    /// cannot place everything or cannot confound everything.
    fn try_hard(&mut self, rs: &mut RandomState) -> bool {
        let (n, w, h, dc) = (self.n, self.w, self.h, self.dc);

        self.numbers.fill(-1);

        // Shuffle the location indices.
        for i in 0..dc {
            self.wh2_scratch[i] = i as i32;
        }
        rs.shuffle(&mut self.wh2_scratch[..dc]);

        // Start by randomly placing the double dominoes, to give a
        // starting instance of every number to try to put other things
        // next to. (The list of doubles shuffled here is not then used,
        // in the original either.)
        for i in 0..=n {
            self.wh_scratch[i as usize] = dindex(i, i);
        }
        rs.shuffle(&mut self.wh_scratch[..n as usize + 1]);
        for i in 0..=n {
            let loc = self.locs[self.wh2_scratch[i as usize] as usize];
            self.numbers[loc[0] as usize] = i;
            self.numbers[loc[1] as usize] = i;
        }

        // Find all the dominoes that don't yet have a _wrong_ placement
        // somewhere in the grid.
        for val in self.vals.iter_mut() {
            val.confounder = false;
        }
        for y in 0..h {
            for x in 0..w {
                let p = y * w + x;
                if self.numbers[p as usize] == -1 {
                    continue;
                }
                for (in_bounds, p1) in [(x + 1 < w, p + 1), (y + 1 < h, p + w)] {
                    if in_bounds && self.layout[p as usize] != p1 && self.numbers[p1 as usize] != -1 {
                        let di = dindex(self.numbers[p as usize], self.numbers[p1 as usize]);
                        self.vals[di as usize].confounder = true;
                    }
                }
            }
        }
        let mut confounders_needed = self.vals.iter().filter(|val| !val.confounder).count();

        // Make a shuffled list of all the unplaced dominoes.
        let mut vals = 0;
        for hi in 0..=n {
            for lo in 0..hi {
                self.wh_scratch[vals] = dindex(hi, lo);
                vals += 1;
            }
        }
        rs.shuffle(&mut self.wh_scratch[..vals]);

        // Repeatedly try to place each domino in a position where it
        // provides a confounder that is still needed.
        let locs = dc;
        while vals > 0 {
            let oldvals = vals;
            let mut valout = 0;

            for valpos in 0..vals {
                let validx = self.wh_scratch[valpos];
                let val = self.vals[validx as usize];

                let mut place = None;
                'search: for locpos in 0..locs {
                    let loc = self.locs[self.wh2_scratch[locpos] as usize];
                    if self.numbers[loc[0] as usize] != -1 {
                        continue; // this location is already filled
                    }

                    let flip = rs.upto(2) as usize;

                    // Try this location both ways round.
                    for wi in 0..2 {
                        let which_lo = wi ^ flip;

                        // First, do the same check as in try_unique, to
                        // avoid making an obviously insoluble puzzle.
                        // (If it fails, the other way round is not tried
                        // either, as in the original.)
                        if self.blocked_by_neighbour(loc[which_lo], loc[1 - which_lo], val) {
                            break; // can't place it this way round
                        }

                        if confounders_needed == 0 {
                            place = Some((loc, which_lo));
                            break 'search;
                        }

                        // Look to see if we're adding at least one
                        // previously absent confounder.
                        for si in 0..2 {
                            let number = if si == which_lo { val.lo } else { val.hi };
                            let adds = self.around(loc[si]).any(|p1| {
                                self.numbers[p1 as usize] != -1
                                    && !self.vals[dindex(number, self.numbers[p1 as usize]) as usize]
                                        .confounder
                            });
                            if adds {
                                place = Some((loc, which_lo));
                                break 'search;
                            }
                        }
                    }
                }

                let Some((loc, which_lo)) = place else {
                    // We didn't find anywhere useful to put this domino.
                    // Put it back on the list for the next pass.
                    self.wh_scratch[valout] = validx;
                    valout += 1;
                    continue;
                };

                // We've found a domino to place. Place it, and fill in
                // all the confounders it adds.
                self.numbers[loc[which_lo] as usize] = val.lo;
                self.numbers[loc[1 - which_lo] as usize] = val.hi;

                for si in 0..2 {
                    let p = loc[si];
                    let number = self.numbers[p as usize];
                    let around: [Option<i32>; 4] = {
                        let mut it = self.around(p);
                        [it.next(), it.next(), it.next(), it.next()]
                    };
                    for p1 in around.into_iter().flatten() {
                        if p1 != loc[1 - si] && self.numbers[p1 as usize] != -1 {
                            let di = dindex(number, self.numbers[p1 as usize]) as usize;
                            if !self.vals[di].confounder {
                                confounders_needed -= 1;
                            }
                            self.vals[di].confounder = true;
                        }
                    }
                }
            }

            vals = valout;
            if oldvals == vals {
                break;
            }
        }

        self.vals.iter().all(|val| val.confounder) && self.numbers.iter().all(|&number| number != -1)
    }
}

// ----------------------------------------------------------------------
// The game.

impl State {
    fn wh(&self) -> usize {
        (self.w * self.h) as usize
    }

    /// The two squares either side of a cursor position that sits on a
    /// boundary.
    fn cursor_squares(&self, ui: &Ui) -> (i32, i32) {
        let d1 = (ui.cur_y / 2) * self.w + (ui.cur_x / 2);
        let d2 = ((ui.cur_y + 1) / 2) * self.w + ((ui.cur_x + 1) / 2);
        (d1, d2)
    }

    fn is_free(&self, d: i32) -> bool {
        self.grid[d as usize] == d
    }

    /// How many dominoes of each kind are placed (stopping at `cap`).
    fn domino_counts(&self, cap: u8) -> Vec<u8> {
        let mut used = vec![0u8; tri(self.params.n + 1) as usize];
        for (i, &other) in self.grid.iter().enumerate() {
            if other > i as i32 {
                let di = dindex(self.numbers[i], self.numbers[other as usize]) as usize;
                if used[di] < cap {
                    used[di] += 1;
                }
            }
        }
        used
    }
}

/// Reads one number of a description: a digit, or more in brackets.
/// Returns the number and how many bytes it took.
fn desc_number(desc: &[u8]) -> (i32, usize) {
    if desc[0].is_ascii_digit() {
        ((desc[0] - b'0') as i32, 1)
    } else {
        assert!(desc[0] == b'[');
        let len = digits(&desc[1..]);
        assert!(desc.get(1 + len) == Some(&b']'));
        (atoi(&desc[1..]), len + 2)
    }
}

/// Draws one domino's outline into the text format.
fn draw_domino(
    board: &mut [u8],
    start: usize,
    dshort: usize,
    nshort: usize,
    cshort: u8,
    dlong: usize,
    nlong: usize,
    clong: u8,
) {
    const CORNER: u8 = b'+';
    let (go_short, go_long) = (nshort * dshort, nlong * dlong);

    board[start] = CORNER;
    board[start + go_short] = CORNER;
    board[start + go_long] = CORNER;
    board[start + go_short + go_long] = CORNER;

    for i in 1..nshort {
        for j in [start + i * dshort, start + i * dshort + go_long] {
            if board[j] != CORNER {
                board[j] = cshort;
            }
        }
    }
    for i in 1..nlong {
        for j in [start + i * dlong, start + i * dlong + go_short] {
            if board[j] != CORNER {
                board[j] = clong;
            }
        }
    }
}

const TYPE_L: u64 = 0;
const TYPE_R: u64 = 1;
const TYPE_T: u64 = 2;
const TYPE_B: u64 = 3;
const TYPE_BLANK: u64 = 4;
const TYPE_MASK: u64 = 0x0F;
const DF_HIGHLIGHT_1: u64 = 0x10;
const DF_HIGHLIGHT_2: u64 = 0x20;
const DF_FLASH: u64 = 0x40;
const DF_CLASH: u64 = 0x80;
const DF_CURSOR: u64 = 0x01000;
const DF_CURSOR_USEFUL: u64 = 0x02000;
const DF_CURSOR_XBASE: u64 = 0x10000;
const DF_CURSOR_XMASK: u64 = 0x30000;
const DF_CURSOR_YBASE: u64 = 0x40000;
const DF_CURSOR_YMASK: u64 = 0xC0000;

fn draw_tile(dr: &mut Drawing, ts: i32, state: &State, x: i32, y: i32, tile: u64) {
    let border = ts * 3 / 4;
    let (cx, cy) = (x * ts + border, y * ts + border);
    let gutter = ts / 16;
    let radius = ts / 8;
    let coffset = gutter + radius;

    dr.clip(cx, cy, ts, ts);
    dr.rect(cx, cy, ts, ts, COL_BACKGROUND);

    let flags = tile & !TYPE_MASK;
    let kind = tile & TYPE_MASK;

    let mut nc;
    if kind != TYPE_BLANK {
        let mut bg = if flags & DF_CLASH != 0 { COL_DOMINOCLASH } else { COL_DOMINO };
        nc = COL_DOMINOTEXT;
        if flags & DF_FLASH != 0 {
            core::mem::swap(&mut nc, &mut bg);
        }

        if kind == TYPE_L || kind == TYPE_T {
            dr.circle(cx + coffset, cy + coffset, radius, bg, bg);
        }
        if kind == TYPE_R || kind == TYPE_T {
            dr.circle(cx + ts - 1 - coffset, cy + coffset, radius, bg, bg);
        }
        if kind == TYPE_L || kind == TYPE_B {
            dr.circle(cx + coffset, cy + ts - 1 - coffset, radius, bg, bg);
        }
        if kind == TYPE_R || kind == TYPE_B {
            dr.circle(cx + ts - 1 - coffset, cy + ts - 1 - coffset, radius, bg, bg);
        }

        for i in 0..2 {
            let (near_x, near_y) = if i != 0 { (gutter, coffset) } else { (coffset, gutter) };
            let mut x1 = cx + near_x;
            let mut y1 = cy + near_y;
            let mut x2 = cx + ts - 1 - near_x;
            let mut y2 = cy + ts - 1 - near_y;
            match kind {
                TYPE_L => x2 = cx + ts + ts / 16,
                TYPE_R => x1 = cx - ts / 16,
                TYPE_T => y2 = cy + ts + ts / 16,
                TYPE_B => y1 = cy - ts / 16,
                _ => {}
            }
            dr.rect(x1, y1, x2 - x1 + 1, y2 - y1 + 1, bg);
        }
    } else {
        if flags & EDGE_T as u64 != 0 {
            dr.rect(cx + gutter, cy, ts - 2 * gutter, 1, COL_EDGE);
        }
        if flags & EDGE_B as u64 != 0 {
            dr.rect(cx + gutter, cy + ts - 1, ts - 2 * gutter, 1, COL_EDGE);
        }
        if flags & EDGE_L as u64 != 0 {
            dr.rect(cx, cy + gutter, 1, ts - 2 * gutter, COL_EDGE);
        }
        if flags & EDGE_R as u64 != 0 {
            dr.rect(cx + ts - 1, cy + gutter, 1, ts - 2 * gutter, COL_EDGE);
        }
        nc = COL_TEXT;
    }

    if flags & DF_CURSOR != 0 {
        let curx = ((flags & DF_CURSOR_XMASK) / DF_CURSOR_XBASE) as i32 & 3;
        let cury = ((flags & DF_CURSOR_YMASK) / DF_CURSOR_YBASE) as i32 & 3;
        let ox = cx + curx * ts / 2;
        let oy = cy + cury * ts / 2;
        let cursor_radius = ts / 4;

        dr.rect_corners(ox, oy, cursor_radius, nc);
        if flags & DF_CURSOR_USEFUL != 0 {
            dr.rect_corners(ox, oy, cursor_radius + 1, nc);
        }
    }

    if flags & DF_HIGHLIGHT_1 != 0 {
        nc = COL_HIGHLIGHT_1;
    } else if flags & DF_HIGHLIGHT_2 != 0 {
        nc = COL_HIGHLIGHT_2;
    }

    dr.text_outline(
        cx + ts / 2,
        cy + ts / 2,
        ffi::FONT_VARIABLE,
        ts / 2,
        ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
        nc,
        -1,
        &format!("{}", state.numbers[(y * state.w + x) as usize]),
    );

    dr.update(cx, cy, ts, ts);
    dr.unclip();
}

pub struct Dominosa;

impl Game for Dominosa {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Dominosa";
    const WINHELP_TOPIC: &'static CStr = c"games.dominosa";
    const HTMLHELP_TOPIC: &'static CStr = c"dominosa";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILESIZE;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = 0;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { n: 6, diff: DIFF_BASIC }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        const PRESETS: [(i32, i32); 12] = [
            (3, DIFF_TRIVIAL),
            (4, DIFF_TRIVIAL),
            (5, DIFF_TRIVIAL),
            (6, DIFF_TRIVIAL),
            (4, DIFF_BASIC),
            (5, DIFF_BASIC),
            (6, DIFF_BASIC),
            (7, DIFF_BASIC),
            (8, DIFF_BASIC),
            (9, DIFF_BASIC),
            (6, DIFF_HARD),
            (6, DIFF_EXTREME),
        ];
        let &(n, diff) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("Order {n}, {}", DIFFNAMES[diff as usize]), Params { n, diff }))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.n = atoi(string);
        let mut p = &string[digits(string)..];
        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            if c == b'a' {
                // Legacy encoding from before the difficulty system.
                params.diff = DIFF_AMBIGUOUS;
            } else if c == b'd' {
                params.diff = DIFFCOUNT + 1; // ...which is invalid
                if let Some((&level, rest)) = p.split_first() {
                    if let Some(i) = DIFFCHARS.iter().position(|&ch| ch == level) {
                        params.diff = i as i32;
                    }
                    p = rest;
                }
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut buf = format!("{}", params.n);
        if full {
            buf.push('d');
            if let Some(&ch) = usize::try_from(params.diff).ok().and_then(|diff| DIFFCHARS.get(diff)) {
                buf.push(ch as char);
            }
        }
        buf
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String {
                name: c"Maximum number on dominoes",
                kw: None,
                value: format!("{}", params.n),
            },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Trivial:Basic:Hard:Extreme:Ambiguous",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { n: atoi(cfg.string(0)), diff: cfg.choice(1) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.n < 1 {
            return Some(c"Maximum face number must be at least one");
        }
        if params.n > i32::MAX - 2 || params.n + 2 > i32::MAX / (params.n + 1) {
            return Some(c"Maximum face number must not be unreasonably large");
        }
        if params.diff >= DIFFCOUNT {
            return Some(c"Unknown difficulty rating");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let n = params.n;
        let w = n + 2;
        let mut diff = params.diff;

        // Cap the difficulty level for small puzzles which would
        // otherwise become impossible to generate.
        if diff != DIFF_AMBIGUOUS {
            if n == 1 && diff > DIFF_TRIVIAL {
                diff = DIFF_TRIVIAL;
            }
            if n == 2 && diff > DIFF_BASIC {
                diff = DIFF_BASIC;
            }
        }

        let mut sc = Solver::new(n);
        let mut alloc = Alloc::new(n);

        loop {
            alloc.make_layout(rs);

            if diff == DIFF_AMBIGUOUS {
                // Just assign numbers to each domino completely at
                // random.
                alloc.trivial(rs);
            } else if diff < DIFF_HARD {
                // Try to rule out the most common case of a non-unique
                // solution.
                if !alloc.try_unique(rs) {
                    continue;
                }
            } else {
                // For Hard puzzles and above, we'd like there not to be
                // any easy toehold to start with.
                //
                // Mostly, that's arranged by try_hard, which will ensure
                // that no domino starts off with only one potential
                // placement. But a few other deductions can also get
                // started, so the Basic solver is run and must make no
                // progress on any domino.
                if !alloc.try_hard(rs) {
                    continue;
                }
                sc.setup_grid(&alloc.numbers);
                if sc.run(DIFF_BASIC) < 2 {
                    continue;
                }
                if sc.dominoes.iter().any(|d| d.nplacements <= 1) {
                    continue;
                }
            }

            if diff != DIFF_AMBIGUOUS {
                sc.setup_grid(&alloc.numbers);
                let solver_result = sc.run(diff);
                if solver_result > 1 {
                    continue; // puzzle couldn't be solved at this difficulty
                }
                if sc.max_diff_used < diff {
                    continue; // puzzle _could_ be solved at easier difficulty
                }
            }

            break;
        }

        // Encode the grid: a digit for each number, or the number in
        // square brackets if it has more than one.
        let mut desc = String::new();
        for &k in &alloc.numbers {
            if k < 10 {
                desc.push((b'0' + k as u8) as char);
            } else {
                let _ = write!(desc, "[{k}]");
            }
        }

        // Encode the solved state as an aux_info.
        let aux: String = alloc
            .layout
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                let i = i as i32;
                if v == i + 1 {
                    'L'
                } else if v == i - 1 {
                    'R'
                } else if v == i + w {
                    'T'
                } else if v == i - w {
                    'B'
                } else {
                    '.'
                }
            })
            .collect();

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let n = params.n;
        let wh = (n + 2) * (n + 1);
        let mut ret: Option<&'static CStr> = None;
        let mut occurrences = vec![0; n as usize + 1];
        let mut pos = 0;

        for _ in 0..wh {
            let Some(&c) = desc.get(pos) else {
                ret = ret.or(Some(c"Game description shorter than expected"));
                continue;
            };
            let j;
            if c.is_ascii_digit() {
                j = (c - b'0') as i32;
                pos += 1;
            } else if c == b'[' {
                pos += 1;
                j = atoi(&desc[pos..]);
                pos += digits(&desc[pos..]);
                if desc.get(pos) != Some(&b']') {
                    ret = ret.or(Some(c"Missing ']' in game description"));
                } else {
                    pos += 1;
                }
            } else {
                j = -1;
                ret = ret.or(Some(c"Invalid syntax in game description"));
            }
            if j < 0 || j > n {
                ret = ret.or(Some(c"Number out of range in game description"));
            } else {
                occurrences[j as usize] += 1;
            }
        }

        if pos < desc.len() {
            ret = ret.or(Some(c"Game description longer than expected"));
        }

        if ret.is_none() && occurrences.iter().any(|&count| count != n + 2) {
            ret = Some(c"Incorrect number balance in game description");
        }

        ret
    }

    fn request_keys(params: &Params) -> (Vec<KeyLabel>, i32) {
        let keys = (0..=params.n.min(9))
            .map(|i| KeyLabel { label: None, button: (b'0' + i as u8) as i32, needs_arrows: false })
            .collect();
        (keys, ffi::ANDROID_ARROWS_LEFT_RIGHT)
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let n = params.n;
        let (w, h) = (n + 2, n + 1);
        let wh = (w * h) as usize;
        let mut numbers = Vec::with_capacity(wh);
        let mut desc = desc;
        for _ in 0..wh {
            let (j, used) = desc_number(desc);
            assert!(j >= 0 && j <= n);
            numbers.push(j);
            desc = &desc[used..];
        }
        State {
            params: params.clone(),
            w,
            h,
            numbers: Rc::new(numbers),
            grid: (0..wh as i32).collect(),
            edges: vec![0; wh],
            completed: false,
            cheated: false,
        }
    }

    fn solve(state: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let w = state.w as usize;
        match aux {
            Some(aux) => {
                let mut ret = String::from("S");
                for (i, &c) in aux.iter().enumerate().take(state.wh()) {
                    if c == b'L' {
                        let _ = write!(ret, ";D{},{}", i, i + 1);
                    } else if c == b'T' {
                        let _ = write!(ret, ";D{},{}", i, i + w);
                    }
                }
                Ok(ret)
            }
            None => {
                let mut sc = Solver::new(state.params.n);
                sc.setup_grid(&state.numbers);
                sc.run(DIFFCOUNT);
                Ok(sc.solution_move_string())
            }
        }
    }

    fn can_format_as_text_now(params: &Params) -> bool {
        params.n < 1000
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w as usize, state.h as usize);
        let (cw, ch) = (4, 2);
        let (gw, gh) = (cw * w + 2, ch * h + 1);
        let len = gw * gh;
        let mut board = vec![b' '; len];

        for r in 0..h {
            for c in 0..w {
                let cell = r * ch * gw + cw * c;
                let center = cell + gw * ch / 2 + cw / 2;
                let i = r * w + c;
                let num = state.numbers[i];

                if num < 100 {
                    board[center] = b'0' + (num % 10) as u8;
                    if num >= 10 {
                        board[center - 1] = b'0' + (num / 10) as u8;
                    }
                } else {
                    board[center + 1] = b'0' + (num % 10) as u8;
                    board[center] = b'0' + (num / 10 % 10) as u8;
                    board[center - 1] = b'0' + (num / 100) as u8;
                }

                if state.edges[i] & EDGE_L != 0 {
                    board[center - cw / 2] = b'|';
                }
                if state.edges[i] & EDGE_R != 0 {
                    board[center + cw / 2] = b'|';
                }
                if state.edges[i] & EDGE_T != 0 {
                    board[center - gw] = b'-';
                }
                if state.edges[i] & EDGE_B != 0 {
                    board[center + gw] = b'-';
                }

                let other = state.grid[i] as usize;
                if other == i + 1 {
                    draw_domino(&mut board, cell, gw, ch, b'|', 1, 2 * cw, b'-');
                } else if other == i + w {
                    draw_domino(&mut board, cell, 1, cw, b'-', gw, 2 * ch, b'|');
                }
            }
            board[r * ch * gw + gw - 1] = b'\n';
            board[r * ch * gw + gw + gw - 1] = b'\n';
        }
        board[len - 1] = b'\n';

        String::from_utf8(board).expect("the board is ASCII")
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui { cur_x: 0, cur_y: 0, cur_visible: false, highlight_1: -1, highlight_2: -1 }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        let just_completed = new.completed && old.is_some_and(|old| !old.completed);
        if just_completed {
            ui.cur_visible = false;
        }
        just_completed && !new.cheated
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button != ffi::CURSOR_SELECT && button != ffi::CURSOR_SELECT2 {
            return c"";
        }
        if (ui.cur_x ^ ui.cur_y) & 1 == 0 {
            return c""; // must have exactly one dimension odd
        }
        let (d1, d2) = state.cursor_squares(ui);

        // We can't mark an edge next to any domino.
        if button == ffi::CURSOR_SELECT2 && (!state.is_free(d1) || !state.is_free(d2)) {
            return c"";
        }
        if button == ffi::CURSOR_SELECT {
            if state.grid[d1 as usize] == d2 {
                c"Remove"
            } else {
                c"Place"
            }
        } else {
            let edge = if d2 == d1 + 1 { EDGE_R } else { EDGE_B };
            if state.edges[d1 as usize] & edge != 0 {
                c"Remove"
            } else {
                c"Line"
            }
        }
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

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let Some(ds) = ds else { return Move::Unused };
            let ts = ds.tilesize;
            let border = ts * 3 / 4;
            let (tx, ty) = ((x - border + ts) / ts - 1, (y - border + ts) / ts - 1);
            if tx < 0 || tx >= w || ty < 0 || ty >= h {
                return Move::Unused;
            }
            let t = ty * w + tx;

            // Now we know which square the click was in, decide which
            // edge of the square it was closest to.
            let dx = 2 * (x - (tx * ts + border)) - ts;
            let dy = 2 * (y - (ty * ts + border)) - ts;

            let (d1, d2) = if dx.abs() > dy.abs() && dx < 0 && tx > 0 {
                (t - 1, t) // clicked in right side of domino
            } else if dx.abs() > dy.abs() && dx > 0 && tx + 1 < w {
                (t, t + 1) // clicked in left side of domino
            } else if dy.abs() > dx.abs() && dy < 0 && ty > 0 {
                (t - w, t) // clicked in bottom half of domino
            } else if dy.abs() > dx.abs() && dy > 0 && ty + 1 < h {
                (t, t + w) // clicked in top half of domino
            } else {
                return Move::NoEffect; // clicked precisely on a diagonal
            };

            // We can't mark an edge next to any domino.
            if button == ffi::RIGHT_BUTTON && (!state.is_free(d1) || !state.is_free(d2)) {
                return Move::NoEffect;
            }

            ui.cur_visible = false;
            Move::Make(format!("{}{d1},{d2}", if button == ffi::RIGHT_BUTTON { 'E' } else { 'D' }))
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            move_cursor(
                button,
                &mut ui.cur_x,
                &mut ui.cur_y,
                2 * w - 1,
                2 * h - 1,
                false,
                Some(&mut ui.cur_visible),
            )
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if (ui.cur_x ^ ui.cur_y) & 1 == 0 {
                return Move::NoEffect; // must have exactly one dimension odd
            }
            let (d1, d2) = state.cursor_squares(ui);

            // We can't mark an edge next to any domino.
            if button == ffi::CURSOR_SELECT2 && (!state.is_free(d1) || !state.is_free(d2)) {
                return Move::NoEffect;
            }

            Move::Make(format!("{}{d1},{d2}", if button == ffi::CURSOR_SELECT2 { 'E' } else { 'D' }))
        } else if (b'0' as i32..=b'9' as i32).contains(&(button & !ffi::MOD_NUM_KEYPAD)) {
            let num = (button & !ffi::MOD_NUM_KEYPAD) - b'0' as i32;
            if num > state.params.n {
                return Move::Unused;
            } else if ui.highlight_1 == num {
                ui.highlight_1 = -1;
            } else if ui.highlight_2 == num {
                ui.highlight_2 = -1;
            } else if ui.highlight_1 == -1 {
                ui.highlight_1 = num;
            } else if ui.highlight_2 == -1 {
                ui.highlight_2 = num;
            } else {
                return Move::NoEffect;
            }
            Move::UiUpdate
        } else {
            Move::Unused
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let w = state.w;
        let wh = state.wh() as i32;
        let mut ret = state.clone();
        let mut mv = mv;

        /// The two squares of a `D` or `E` move, if they are adjacent
        /// squares of the grid in order.
        fn pair(mv: &[u8], w: i32, wh: i32) -> Option<(i32, i32, &[u8])> {
            let (d1, rest) = scan_int(mv)?;
            let (d2, rest) = scan_int(rest.strip_prefix(b",")?)?;
            let ok = d1 >= 0 && d1 < wh && d2 >= 0 && d2 < wh && d1 < d2 && (d2 - d1 == 1 || d2 - d1 == w);
            ok.then_some((d1, d2, rest))
        }

        while let Some((&c, rest)) = mv.split_first() {
            if c == b'S' {
                ret.cheated = true;
                for (i, cell) in ret.grid.iter_mut().enumerate() {
                    *cell = i as i32;
                }
                ret.edges.fill(0);
                mv = rest;
            } else if c == b'D' {
                let (d1, d2, rest) = pair(rest, w, wh)?;

                // Toggle domino presence between d1 and d2.
                if ret.grid[d1 as usize] == d2 {
                    ret.grid[d1 as usize] = d1;
                    ret.grid[d2 as usize] = d2;
                } else {
                    // Erase any dominoes that might overlap the new one.
                    for d in [d1, d2] {
                        let d3 = ret.grid[d as usize];
                        if d3 != d {
                            ret.grid[d3 as usize] = d3;
                        }
                    }
                    // Place the new one.
                    ret.grid[d1 as usize] = d2;
                    ret.grid[d2 as usize] = d1;

                    // Destroy any edges lurking around it.
                    for d in [d1, d2] {
                        let edges = ret.edges[d as usize];
                        if edges & EDGE_L != 0 {
                            ret.edges[(d - 1) as usize] &= !EDGE_R;
                        }
                        if edges & EDGE_R != 0 {
                            ret.edges[(d + 1) as usize] &= !EDGE_L;
                        }
                        if edges & EDGE_T != 0 {
                            ret.edges[(d - w) as usize] &= !EDGE_B;
                        }
                        if edges & EDGE_B != 0 {
                            ret.edges[(d + w) as usize] &= !EDGE_T;
                        }
                        ret.edges[d as usize] = 0;
                    }
                }
                mv = rest;
            } else if c == b'E' {
                let (d1, d2, rest) = pair(rest, w, wh)?;
                if !ret.is_free(d1) || !ret.is_free(d2) {
                    return None;
                }

                // Toggle edge presence between d1 and d2.
                if d2 == d1 + 1 {
                    ret.edges[d1 as usize] ^= EDGE_R;
                    ret.edges[d2 as usize] ^= EDGE_L;
                } else {
                    ret.edges[d1 as usize] ^= EDGE_B;
                    ret.edges[d2 as usize] ^= EDGE_T;
                }
                mv = rest;
            } else {
                return None;
            }

            if !mv.is_empty() {
                mv = mv.strip_prefix(b";")?;
            }
        }

        // After modifying the grid, check completion.
        if !ret.completed {
            let placed = ret.domino_counts(1).iter().filter(|&&used| used != 0).count();
            if placed as i32 == dcount(ret.params.n) {
                ret.completed = true;
            }
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let (w, h) = (params.n + 2, params.n + 1);
        let border = tilesize * 3 / 4;
        (w * tilesize + 2 * border, h * tilesize + 2 * border)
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
        set(COL_TEXT, [0.0, 0.0, 0.0]);
        set(COL_DOMINO, [0.0, 0.0, 0.0]);
        set(COL_DOMINOCLASH, [0.5, 0.0, 0.0]);
        set(COL_DOMINOTEXT, [1.0, 1.0, 1.0]);
        set(COL_EDGE, background.map(|v| v * 2.0 / 3.0));
        // Cursors are (currently) usually reddish; however, since
        // reddish is used here for DOMINOCLASH, I'll go greenish.
        set(COL_CURSOR, [0.0, 0.5, 0.0]);
        set(COL_DOMINOCURSOR, [0.25, 1.0, 0.25]);
        set(COL_HIGHLIGHT_1, [0.85, 0.20, 0.20]);
        set(COL_HIGHLIGHT_2, [0.20, 0.65, 0.12]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState { tilesize: 0, visible: vec![0xFFFF; state.wh()] }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        _oldstate: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        _animtime: f32,
        flashtime: f32,
    ) {
        let (w, h) = (state.w, state.h);

        // See how many dominoes of each type there are, so we can
        // highlight clashes in red.
        let used = state.domino_counts(2);

        for y in 0..h {
            for x in 0..w {
                let n = y * w + x;
                let other = state.grid[n as usize];

                let mut c = if other == n - 1 {
                    TYPE_R
                } else if other == n + 1 {
                    TYPE_L
                } else if other == n - w {
                    TYPE_B
                } else if other == n + w {
                    TYPE_T
                } else {
                    TYPE_BLANK
                };

                let n1 = state.numbers[n as usize];
                if c != TYPE_BLANK {
                    let di = dindex(n1, state.numbers[other as usize]);
                    if used[di as usize] > 1 {
                        c |= DF_CLASH; // highlight a clash
                    }
                } else {
                    c |= state.edges[n as usize] as u64;
                }

                if n1 == ui.highlight_1 {
                    c |= DF_HIGHLIGHT_1;
                }
                if n1 == ui.highlight_2 {
                    c |= DF_HIGHLIGHT_2;
                }

                if flashtime != 0.0 {
                    c |= DF_FLASH; // we're flashing
                }

                if ui.cur_visible {
                    let curx = ui.cur_x.wrapping_sub(2 * x - 1) as u32;
                    let cury = ui.cur_y.wrapping_sub(2 * y - 1) as u32;
                    if curx < 3 && cury < 3 {
                        c |= DF_CURSOR | (curx as u64 * DF_CURSOR_XBASE) | (cury as u64 * DF_CURSOR_YBASE);
                        if (ui.cur_x ^ ui.cur_y) & 1 != 0 {
                            c |= DF_CURSOR_USEFUL;
                        }
                    }
                }

                if ds.visible[n as usize] != c {
                    draw_tile(dr, ds.tilesize, state, x, y, c);
                    ds.visible[n as usize] = c;
                }
            }
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !old.cheated && !new.cheated {
            ui.highlight_1 = -1;
            ui.highlight_2 = -1;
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
        let border = ts * 3 / 4;
        ui.cur_visible.then(|| {
            (
                border + ((2 * ui.cur_x + 1) * ts) / 4,
                border + ((2 * ui.cur_y + 1) * ts) / 4,
                ts / 2 + 2,
                ts / 2 + 2,
            )
        })
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, phrase};
    let (w, h) = (state.w, state.h);
    let ts = ds.tilesize;
    let border = ts * 3 / 4;
    board.grid(h, w);
    const SIDES: [(i32, i32, &str, u16); 4] =
        [(1, 0, "right", EDGE_R), (-1, 0, "left", EDGE_L), (0, 1, "below", EDGE_B), (0, -1, "above", EDGE_T)];
    for y in 0..h {
        for x in 0..w {
            let t = y * w + x;
            let partner = state.grid[t as usize];
            let mut pair = String::new();
            let mut bars = Vec::new();
            for (dx, dy, side, edge) in SIDES {
                let (nx, ny) = (x + dx, y + dy);
                if nx < 0 || nx >= w || ny < 0 || ny >= h {
                    continue;
                }
                if partner == ny * w + nx && partner != t {
                    pair = format!("domino with the {} {side}", state.numbers[partner as usize]);
                }
                if state.edges[t as usize] & edge != 0 {
                    bars.push(side);
                }
            }
            let bars = if bars.is_empty() { String::new() } else { format!("barred {}", bars.join(" and ")) };
            let text = phrase(&[&format!("{}", state.numbers[t as usize]), &pair, &bars]);
            let (left, top) = (border + x * ts, border + y * ts);
            let item = board.square(y, x, (left, top), ts, text);
            // A touch near an edge lays a domino across it, or takes it up.
            for (dx, dy, side, _) in SIDES {
                let (nx, ny) = (x + dx, y + dy);
                if nx < 0 || nx >= w || ny < 0 || ny >= h {
                    continue;
                }
                let near = (left + ts / 2 + dx * ts * 3 / 8, top + ts / 2 + dy * ts * 3 / 8);
                let name = if partner == ny * w + nx {
                    format!("Take up the domino {side}")
                } else {
                    format!("Lay a domino {side}")
                };
                item.action(name, click(near, ffi::LEFT_BUTTON).to_vec());
            }
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Dominosa", State, DrawState, Ui, describe);

crate::export_game!(dominosa, Dominosa);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_dominosa: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_dominosa) }
    }

    fn params(n: i32, diff: i32) -> Params {
        Params { n, diff }
    }

    fn game(n: i32, desc: &str) -> State {
        let p = params(n, DIFF_AMBIGUOUS);
        assert_eq!(Dominosa::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Dominosa::new_game(&p, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        Dominosa::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            _ => panic!("expected a move"),
        }
    }

    fn generate(n: i32, diff: i32, seed: &str) -> (Params, NewDesc) {
        let p = params(n, diff);
        assert_eq!(Dominosa::validate_params(&p, true), None);
        let mut rs = RandomState::new(seed.as_bytes());
        let desc = Dominosa::new_desc(&p, &mut rs, false);
        assert_eq!(Dominosa::validate_desc(&p, desc.desc.as_bytes()), None, "{}", desc.desc);
        (p, desc)
    }

    /// What the solver makes of a grid: its verdict and the hardest kind
    /// of reasoning it needed.
    fn solver(n: i32, numbers: &[i32], max_diff: i32) -> (i32, i32) {
        let mut sc = Solver::new(n);
        sc.setup_grid(numbers);
        let result = sc.run(max_diff);
        (result, sc.max_diff_used)
    }

    fn drawstate() -> DrawState {
        DrawState { tilesize: 32, visible: Vec::new() }
    }

    /// A point just inside one edge of a square in the 32 pixel layout:
    /// `side` is 0 for right and 1 for bottom.
    fn edge_px(tx: i32, ty: i32, side: i32) -> (i32, i32) {
        let (x, y) = (24 + 32 * tx, 24 + 32 * ty);
        if side == 0 {
            (x + 28, y + 16)
        } else {
            (x + 16, y + 28)
        }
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

    /// A session of either implementation showing a description written
    /// by hand, made by editing a saved game.
    fn session_with_desc(game: &'static GameTable, p: &str, desc: &str) -> Session {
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
    }

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [
            None,
            Some("3dt"),
            Some("4dt"),
            Some("5dt"),
            Some("6dt"),
            Some("4db"),
            Some("5db"),
            Some("7db"),
            Some("8db"),
            Some("9db"),
        ] {
            for seed in 0..4 {
                compare(c(), &dominosa, p, &format!("seed{seed}"), seed, 250, "0123456789");
            }
        }
    }

    #[test]
    fn matches_c_on_hard_preset() {
        for seed in 0..3 {
            compare(c(), &dominosa, Some("6dh"), &format!("seed{seed}"), seed, 250, "0123456789");
        }
    }

    #[test]
    fn matches_c_on_extreme_preset() {
        for seed in 0..2 {
            compare(c(), &dominosa, Some("6de"), &format!("seed{seed}"), seed, 250, "0123456789");
        }
    }

    #[test]
    fn matches_c_on_small_and_odd_sizes() {
        for p in ["1dt", "1de", "1da", "2dt", "2db", "2de", "2da", "3db", "3da", "4da", "5da", "6a", "7dt"] {
            for seed in 0..5 {
                compare(c(), &dominosa, Some(p), &format!("odd{seed}"), seed, 150, "0123");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (p, steps) in [("12db", 80), ("15dt", 60), ("16da", 60), ("20db", 30), ("25da", 20)] {
            compare(c(), &dominosa, Some(p), "big", 1, steps, "0123456789");
        }
    }

    #[test]
    fn matches_c_on_harder_levels_at_other_sizes() {
        for (p, seeds) in
            [("3dh", 3), ("4dh", 3), ("5dh", 3), ("7dh", 2), ("4de", 3), ("5de", 3), ("7de", 1), ("8dh", 1)]
        {
            for seed in 0..seeds {
                compare(c(), &dominosa, Some(p), &format!("hard{seed}"), seed, 100, "0123456789");
            }
        }
    }

    #[test]
    fn matches_c_with_the_keyboard() {
        for (p, seed) in [("3dt", 0u64), ("6db", 1), ("6db", 2), ("1dt", 3), ("9db", 4), ("12da", 5)] {
            let name = format!("keys{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), &name);
                let mut next = stream(seed + 11);
                const ARROWS: [i32; 4] =
                    [ffi::CURSOR_UP, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_RIGHT];
                for _ in 0..500 {
                    match next(20) {
                        0..=9 => s.key(0, 0, ARROWS[next(4) as usize]),
                        10..=13 => s.key(0, 0, ffi::CURSOR_SELECT),
                        14..=16 => s.key(0, 0, ffi::CURSOR_SELECT2),
                        17 => s.key(0, 0, b'0' as i32 + next(10) as i32),
                        18 => s.key(0, 0, (b'0' as i32 + next(10) as i32) | ffi::MOD_NUM_KEYPAD),
                        _ => s.key(0, 0, b'u' as i32),
                    }
                }
                s.transcript()
            };
            assert_same(&format!("{p} {name}"), &run(c()), &run(&dominosa));
        }
    }

    #[test]
    fn matches_c_through_solve_undo_and_saved_games() {
        for (p, seed) in [("6db", "a"), ("9db", "b"), ("1dt", "c"), ("6de", "d"), ("14da", "e"), ("6dh", "f")]
        {
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), seed);
                let (x, y) = edge_px(0, 0, 0);
                s.key(x, y, ffi::LEFT_BUTTON);
                let (x, y) = edge_px(1, 1, 1);
                s.key(x, y, ffi::RIGHT_BUTTON);
                s.solve();
                let status = s.status();
                let save = s.save();
                s.key(0, 0, b'u' as i32);
                let (x, y) = edge_px(2, 0, 1);
                s.key(x, y, ffi::LEFT_BUTTON);
                s.solve();
                s.load(&save).unwrap();
                let (x, y) = edge_px(1, 0, 0);
                s.key(x, y, ffi::LEFT_BUTTON);
                (status, s.transcript())
            };
            let (c_run, r_run) = (run(c()), run(&dominosa));
            assert_same(&format!("{p} {seed}"), &c_run.1, &r_run.1);
            assert_eq!(c_run.0, r_run.0);
            // An Ambiguous board is solved from its recorded layout.
            assert_eq!(r_run.0, 1, "Solve finishes a generated puzzle");
        }
    }

    #[test]
    fn matches_c_solving_without_the_recorded_answer() {
        // A game loaded without its recorded layout has to be solved by
        // the solver, with all its levels of reasoning; where the answer
        // is not unique, what the solver could work out is shown.
        for (p, n, diff, seeds) in [
            ("3dt", 3, DIFF_TRIVIAL, 3),
            ("6db", 6, DIFF_BASIC, 3),
            ("6dh", 6, DIFF_HARD, 3),
            ("6de", 6, DIFF_EXTREME, 3),
            ("7de", 7, DIFF_EXTREME, 1),
            ("5da", 5, DIFF_AMBIGUOUS, 6),
            ("10da", 10, DIFF_AMBIGUOUS, 3),
            ("12db", 12, DIFF_BASIC, 1),
            ("17da", 17, DIFF_AMBIGUOUS, 2),
        ] {
            for seed in 0..seeds {
                let (_, desc) = generate(n, diff, &format!("noaux{seed}"));
                let run = |game: &'static GameTable| {
                    let mut s = session_with_desc(game, p, &desc.desc);
                    s.solve();
                    let (x, y) = edge_px(1, 1, 0);
                    s.key(x, y, ffi::LEFT_BUTTON);
                    (s.status(), s.transcript())
                };
                let (c_run, r_run) = (run(c()), run(&dominosa));
                assert_same(&format!("{p} {seed}"), &c_run.1, &r_run.1);
                assert_eq!(c_run.0, r_run.0);
            }
        }
    }

    #[test]
    fn matches_c_on_descriptions_written_by_hand() {
        // Impossible and ambiguous grids, a grid where the highest
        // dominoes fit nowhere (which upstream stopped on), and numbers
        // in brackets.
        for (p, desc) in [
            ("1da", "010101"),
            ("1da", "000111"),
            ("1da", "001011"),
            ("1da", "[0]0[1]011"),
            ("2da", "012012012012"),
            ("2da", "000011112222"),
            ("3da", "01230123012301230123"),
            ("3da", "00000111112222233333"),
            ("4da", "012340123401234012340123401234"),
        ] {
            let run = |game: &'static GameTable| {
                let mut s = session_with_desc(game, p, desc);
                s.run(7, 40, "0123");
                s.solve();
                s.run(8, 40, "");
                s.transcript()
            };
            assert_same(&format!("{p} {desc}"), &run(c()), &run(&dominosa));
        }
    }

    // ---- Parameters and descriptions ----

    #[test]
    fn presets_and_defaults() {
        assert_eq!(Dominosa::default_params(), params(6, DIFF_BASIC));
        let names: Vec<String> = (0..12).map(|i| Dominosa::fetch_preset(i).unwrap().0).collect();
        assert_eq!(names[0], "Order 3, Trivial");
        assert_eq!(names[6], "Order 6, Basic");
        assert_eq!(names[10], "Order 6, Hard");
        assert_eq!(names[11], "Order 6, Extreme");
        assert_eq!(Dominosa::fetch_preset(9).unwrap().1, params(9, DIFF_BASIC));
        assert!(Dominosa::fetch_preset(12).is_none());
        assert!(Dominosa::fetch_preset(-1).is_none());
        for i in 0..12 {
            assert_eq!(Dominosa::validate_params(&Dominosa::fetch_preset(i).unwrap().1, true), None);
        }
    }

    #[test]
    fn params_encoding() {
        let decode = |text: &str| {
            let mut p = Dominosa::default_params();
            Dominosa::decode_params(&mut p, text.as_bytes());
            p
        };
        assert_eq!(decode("7"), params(7, DIFF_BASIC), "the level is left alone");
        assert_eq!(decode("7dt"), params(7, DIFF_TRIVIAL));
        assert_eq!(decode("12dh"), params(12, DIFF_HARD));
        assert_eq!(decode("9de"), params(9, DIFF_EXTREME));
        assert_eq!(decode("5da"), params(5, DIFF_AMBIGUOUS));
        assert_eq!(decode("5a"), params(5, DIFF_AMBIGUOUS), "the old way of writing it");
        assert_eq!(decode("4dz").diff, DIFFCOUNT + 1);
        assert_eq!(decode("4d").diff, DIFFCOUNT + 1);
        assert_eq!(decode("").n, 0);

        assert_eq!(Dominosa::encode_params(&params(6, DIFF_HARD), true), "6dh");
        assert_eq!(Dominosa::encode_params(&params(6, DIFF_HARD), false), "6");
        assert_eq!(Dominosa::encode_params(&params(25, DIFF_AMBIGUOUS), true), "25da");
        for diff in 0..DIFFCOUNT {
            let p = params(8, diff);
            assert_eq!(decode(&Dominosa::encode_params(&p, true)), p);
        }
    }

    #[test]
    fn params_validation() {
        let msg = |n, diff| Dominosa::validate_params(&params(n, diff), true).map(|m| m.to_str().unwrap());
        assert_eq!(msg(1, DIFF_TRIVIAL), None);
        assert_eq!(msg(40, DIFF_AMBIGUOUS), None);
        assert_eq!(msg(0, DIFF_BASIC), Some("Maximum face number must be at least one"));
        assert_eq!(msg(-3, DIFF_BASIC), Some("Maximum face number must be at least one"));
        assert_eq!(msg(i32::MAX, DIFF_BASIC), Some("Maximum face number must not be unreasonably large"));
        assert_eq!(msg(50000, DIFF_BASIC), Some("Maximum face number must not be unreasonably large"));
        assert_eq!(msg(6, DIFFCOUNT), Some("Unknown difficulty rating"));
        assert_eq!(msg(6, DIFFCOUNT + 1), Some("Unknown difficulty rating"));
    }

    #[test]
    fn description_validation() {
        let msg = |n, desc: &str| {
            Dominosa::validate_desc(&params(n, DIFF_BASIC), desc.as_bytes()).map(|m| m.to_str().unwrap())
        };
        assert_eq!(msg(1, "001011"), None);
        assert_eq!(msg(1, "[0]0[1]011"), None);
        assert_eq!(msg(1, "00101"), Some("Game description shorter than expected"));
        assert_eq!(msg(1, ""), Some("Game description shorter than expected"));
        assert_eq!(msg(1, "0010111"), Some("Game description longer than expected"));
        assert_eq!(msg(1, "00x011"), Some("Invalid syntax in game description"));
        assert_eq!(msg(1, "002011"), Some("Number out of range in game description"));
        assert_eq!(msg(1, "00[1011"), Some("Missing ']' in game description"));
        assert_eq!(msg(1, "00[1x]011"), Some("Missing ']' in game description"));
        assert_eq!(msg(1, "000011"), Some("Incorrect number balance in game description"));
        assert_eq!(msg(1, "000000"), Some("Incorrect number balance in game description"));
        // Every number appears n + 2 times.
        assert_eq!(msg(2, "012012012012"), None);
        assert_eq!(msg(2, "012012012011"), Some("Incorrect number balance in game description"));
    }

    #[test]
    fn numbers_above_nine_are_written_in_brackets() {
        let (p, desc) = generate(11, DIFF_AMBIGUOUS, "brackets");
        assert!(desc.desc.contains("[10]") && desc.desc.contains("[11]"));
        assert!(!desc.desc.contains("[9]"));
        let state = Dominosa::new_game(&p, desc.desc.as_bytes());
        assert_eq!((state.w, state.h), (13, 12));
        for num in 0..=11 {
            assert_eq!(state.numbers.iter().filter(|&&v| v == num).count(), 13);
        }
    }

    // ---- The generator and the solver ----

    #[test]
    fn generated_layouts_use_every_domino_once() {
        for (n, diff) in
            [(3, DIFF_TRIVIAL), (6, DIFF_BASIC), (6, DIFF_HARD), (5, DIFF_EXTREME), (9, DIFF_AMBIGUOUS)]
        {
            for seed in 0..4 {
                let (p, desc) = generate(n, diff, &format!("layout{seed}"));
                let state = Dominosa::new_game(&p, desc.desc.as_bytes());
                let aux = desc.aux.unwrap();
                assert_eq!(aux.len(), state.wh());
                let w = state.w as usize;
                let mut seen = vec![false; dcount(n) as usize];
                for (i, ch) in aux.bytes().enumerate() {
                    let other = match ch {
                        b'L' => i + 1,
                        b'T' => i + w,
                        b'R' => {
                            assert_eq!(aux.as_bytes()[i - 1], b'L');
                            continue;
                        }
                        b'B' => {
                            assert_eq!(aux.as_bytes()[i - w], b'T');
                            continue;
                        }
                        other => panic!("unexpected {other}"),
                    };
                    let di = dindex(state.numbers[i], state.numbers[other]) as usize;
                    assert!(!seen[di], "domino used twice");
                    seen[di] = true;
                }
                assert!(seen.iter().all(|&s| s));
            }
        }
    }

    #[test]
    fn generated_puzzles_need_exactly_their_level() {
        for (n, diff, seeds) in [
            (3, DIFF_TRIVIAL, 4),
            (6, DIFF_TRIVIAL, 3),
            (4, DIFF_BASIC, 4),
            (7, DIFF_BASIC, 3),
            (4, DIFF_HARD, 3),
            (6, DIFF_HARD, 3),
            (4, DIFF_EXTREME, 3),
            (6, DIFF_EXTREME, 3),
        ] {
            for seed in 0..seeds {
                let (p, desc) = generate(n, diff, &format!("level{seed}"));
                let state = Dominosa::new_game(&p, desc.desc.as_bytes());
                assert_eq!(solver(n, &state.numbers, DIFFCOUNT), (1, diff), "{}", desc.desc);
                assert_eq!(solver(n, &state.numbers, diff), (1, diff));
                if diff > DIFF_TRIVIAL {
                    assert_eq!(solver(n, &state.numbers, diff - 1).0, 2, "an easier solver gets stuck");
                }
            }
        }
    }

    #[test]
    fn harder_puzzles_offer_no_easy_start() {
        for diff in [DIFF_HARD, DIFF_EXTREME] {
            for seed in 0..3 {
                let (p, desc) = generate(6, diff, &format!("start{seed}"));
                let state = Dominosa::new_game(&p, desc.desc.as_bytes());
                let mut sc = Solver::new(6);
                sc.setup_grid(&state.numbers);
                assert_eq!(sc.run(DIFF_BASIC), 2);
                assert!(
                    sc.dominoes.iter().all(|d| d.nplacements > 1),
                    "no domino is placed by the easy rules"
                );
            }
        }
    }

    #[test]
    fn levels_are_capped_on_tiny_boards() {
        // Order 1 can only be Trivial and order 2 at most Basic; asking
        // for more gives those rather than searching for ever.
        for diff in [DIFF_BASIC, DIFF_HARD, DIFF_EXTREME] {
            let (p, desc) = generate(1, diff, "tiny");
            let state = Dominosa::new_game(&p, desc.desc.as_bytes());
            assert_eq!(solver(1, &state.numbers, DIFFCOUNT), (1, DIFF_TRIVIAL));
        }
        for diff in [DIFF_HARD, DIFF_EXTREME] {
            let (p, desc) = generate(2, diff, "tiny");
            let state = Dominosa::new_game(&p, desc.desc.as_bytes());
            assert_eq!(solver(2, &state.numbers, DIFFCOUNT), (1, DIFF_BASIC));
        }
    }

    #[test]
    fn solver_verdicts() {
        // No two equal numbers are adjacent, so no double fits anywhere.
        assert_eq!(solver(1, &[0, 1, 0, 1, 0, 1], DIFFCOUNT).0, 0);
        // Two solutions, one the mirror image of the other.
        assert_eq!(solver(1, &[0, 0, 0, 1, 1, 1], DIFFCOUNT).0, 2);
        assert_eq!(solver(1, &[0, 0, 1, 0, 1, 1], DIFFCOUNT).0, 2);
        // The 1-1 fits in one place only, and the rest follows.
        assert_eq!(solver(1, &[0, 1, 1, 1, 0, 0], DIFFCOUNT), (1, DIFF_TRIVIAL));
    }

    #[test]
    fn solver_can_be_reused() {
        let (p, first) = generate(6, DIFF_HARD, "reuse1");
        let (_, second) = generate(6, DIFF_BASIC, "reuse2");
        let first = Dominosa::new_game(&p, first.desc.as_bytes());
        let second = Dominosa::new_game(&p, second.desc.as_bytes());
        let mut sc = Solver::new(6);
        sc.setup_grid(&first.numbers);
        assert_eq!((sc.run(DIFFCOUNT), sc.max_diff_used), (1, DIFF_HARD));
        let first_answer = sc.solution_move_string();
        sc.setup_grid(&second.numbers);
        assert_eq!((sc.run(DIFFCOUNT), sc.max_diff_used), (1, DIFF_BASIC));
        sc.setup_grid(&first.numbers);
        assert_eq!((sc.run(DIFFCOUNT), sc.max_diff_used), (1, DIFF_HARD));
        assert_eq!(sc.solution_move_string(), first_answer);
    }

    #[test]
    fn solve_finishes_the_game_with_or_without_the_recorded_answer() {
        for (n, diff) in
            [(3, DIFF_TRIVIAL), (6, DIFF_BASIC), (6, DIFF_HARD), (6, DIFF_EXTREME), (9, DIFF_BASIC)]
        {
            let (p, desc) = generate(n, diff, "solve");
            let state = Dominosa::new_game(&p, desc.desc.as_bytes());
            let muddled = play(&state, "D0,1;E2,3");
            let with_aux = Dominosa::solve(&state, &muddled, desc.aux.as_deref().map(str::as_bytes)).unwrap();
            let without = Dominosa::solve(&state, &muddled, None).unwrap();
            assert!(with_aux.starts_with("S;D"));
            let (a, b) = (play(&muddled, &with_aux), play(&muddled, &without));
            assert_eq!(a.grid, b.grid, "the answer is unique");
            for solved in [a, b] {
                assert!(solved.completed && solved.cheated);
                assert_eq!(Dominosa::status(&solved), 1);
                assert!(solved.grid.iter().enumerate().all(|(i, &other)| other != i as i32));
            }
        }
    }

    #[test]
    fn solve_shows_what_can_be_deduced_of_an_ambiguous_grid() {
        let state = game(1, "000111");
        // The middle column cannot be a domino: it would leave the
        // doubles nowhere to go.
        assert_eq!(Dominosa::solve(&state, &state, None).unwrap(), "S;E1,4");
        let shown = play(&state, "S;E1,4");
        assert!(shown.cheated && !shown.completed);
        assert_eq!(shown.edges[1], EDGE_B);
        assert_eq!(shown.edges[4], EDGE_T);
        // Nothing at all can be said of this one.
        let state = game(1, "001011");
        assert_eq!(Dominosa::solve(&state, &state, None).unwrap(), "S");
    }

    #[test]
    fn solve_copes_with_dominoes_that_fit_nowhere() {
        // Upstream stopped on a failed assertion here.
        let state = game(1, "010101");
        assert_eq!(Dominosa::solve(&state, &state, None).unwrap(), "S;E0,3;E1,4;E2,5;E1,2;E3,4;E4,5;D0,1");
        for (n, desc) in
            [(2, "012012012012"), (3, "01230123012301230123"), (4, "012340123401234012340123401234")]
        {
            let state = game(n, desc);
            let mv = Dominosa::solve(&state, &state, None).unwrap();
            assert!(!play(&state, &mv).completed);
        }
    }

    // ---- Moves ----

    #[test]
    fn dominoes_are_placed_and_removed() {
        let state = game(1, "001011");
        let placed = play(&state, "D0,1");
        assert_eq!(placed.grid, [1, 0, 2, 3, 4, 5]);
        assert_eq!(play(&placed, "D0,1").grid, [0, 1, 2, 3, 4, 5], "the same move takes it off again");
        // A domino laid across others displaces them.
        let both = play(&placed, "D3,4");
        assert_eq!(both.grid, [1, 0, 2, 4, 3, 5]);
        let across = play(&both, "D1,4");
        assert_eq!(across.grid, [0, 4, 2, 3, 1, 5]);
        assert!(!across.completed && !across.cheated);
    }

    #[test]
    fn barriers_are_drawn_and_removed() {
        let state = game(1, "001011");
        let s = play(&state, "E0,1;E1,4");
        assert_eq!(s.edges, [EDGE_R, EDGE_L | EDGE_B, 0, 0, EDGE_T, 0]);
        assert_eq!(play(&s, "E0,1").edges, [0, EDGE_B, 0, 0, EDGE_T, 0]);
        // A domino sweeps away the barriers round both its squares, on
        // both sides of each.
        let s = play(&s, "E3,4;E2,5;D1,2");
        assert_eq!(s.edges, [0, 0, 0, EDGE_R, EDGE_L, 0]);
        // No barrier may touch a domino.
        assert!(Dominosa::execute_move(&s, b"E0,1").is_none());
        assert!(Dominosa::execute_move(&s, b"E2,5").is_none());
        assert!(Dominosa::execute_move(&s, b"E0,3").is_some());
    }

    #[test]
    fn malformed_moves_are_refused() {
        let state = game(1, "001011");
        for mv in [
            "D0,2",
            "D1,0",
            "D0,0",
            "D5,6",
            "D4,7",
            "D-1,0",
            "D0",
            "D0,",
            "D,1",
            "D0,1x",
            "D0,1D3,4",
            "X",
            "E0,2",
            "E3,0",
            "E",
            "s",
            "D0,1;;D3,4",
            "S;X",
        ] {
            assert!(Dominosa::execute_move(&state, mv.as_bytes()).is_none(), "{mv}");
        }
        for mv in ["", "D0,1", "D0,1;", "D0,3;E1,2", "S", "S;D0,1;D2,5;D3,4", "E0,3;E0,3"] {
            assert!(Dominosa::execute_move(&state, mv.as_bytes()).is_some(), "{mv}");
        }
    }

    #[test]
    fn game_is_complete_when_every_domino_is_placed() {
        let state = game(1, "001011");
        let nearly = play(&state, "D0,1;D2,5");
        assert!(!nearly.completed);
        assert_eq!(Dominosa::status(&nearly), 0);
        let done = play(&nearly, "D3,4");
        assert!(done.completed && !done.cheated);
        assert_eq!(Dominosa::status(&done), 1);
        // This grid has a second answer, which counts just the same.
        assert!(play(&state, "D0,3;D1,4;D2,5").completed);
        // Two copies of the 0-1 are not an answer.
        assert!(!play(&state, "D0,1;D1,2;D3,4").completed);
        assert!(!play(&state, "D1,2;D3,4").completed);
        // Once complete, always complete.
        assert!(play(&done, "D3,4").completed);
        assert!(play(&done, "S").completed);
    }

    #[test]
    fn completion_flashes_unless_solved_for_you() {
        let state = game(1, "001011");
        let nearly = play(&state, "D0,1;D2,5");
        let done = play(&nearly, "D3,4");
        let mut ui = Dominosa::new_ui(Some(&state));
        assert_eq!(Dominosa::flash_length(&nearly, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Dominosa::flash_length(&state, &nearly, 1, &mut ui), 0.0);
        assert_eq!(Dominosa::flash_length(&done, &play(&done, "D3,4"), 1, &mut ui), 0.0);
        let cheated = play(&nearly, "S;D0,1;D2,5;D3,4");
        assert!(cheated.completed);
        assert_eq!(Dominosa::flash_length(&nearly, &cheated, 1, &mut ui), 0.0);
        assert_eq!(Dominosa::anim_length(&nearly, &done, 1, &mut ui), 0.0);

        // Finishing hides the keyboard cursor and reports the win, but
        // not when the game was solved for the player.
        ui.cur_visible = true;
        assert!(!Dominosa::changed_state(&mut ui, Some(&state), &nearly));
        assert!(ui.cur_visible);
        assert!(Dominosa::changed_state(&mut ui, Some(&nearly), &done));
        assert!(!ui.cur_visible);
        assert!(!Dominosa::changed_state(&mut ui, Some(&nearly), &cheated));
        assert!(!Dominosa::changed_state(&mut ui, Some(&done), &done));
        ui.cur_visible = true;
        assert!(!Dominosa::changed_state(&mut ui, None, &done));
        assert!(ui.cur_visible);
    }

    // ---- The mouse and the keyboard ----

    #[test]
    fn clicks_pick_the_nearest_edge() {
        let state = game(1, "001011");
        let ds = drawstate();
        let mut ui = Dominosa::new_ui(Some(&state));
        ui.cur_visible = true;
        let mut click =
            |x: i32, y: i32, button: i32| Dominosa::interpret_move(&state, &mut ui, Some(&ds), x, y, button);
        // Square (1,0) spans 56..88 across and 24..56 down.
        assert_eq!(made(click(84, 40, ffi::LEFT_BUTTON)), "D1,2");
        assert_eq!(made(click(60, 40, ffi::LEFT_BUTTON)), "D0,1");
        assert_eq!(made(click(72, 52, ffi::LEFT_BUTTON)), "D1,4");
        assert_eq!(made(click(72, 52, ffi::RIGHT_BUTTON)), "E1,4");
        assert_eq!(made(click(72 + 32, 60, ffi::RIGHT_BUTTON)), "E2,5");
        // Towards the edge of the board there is no neighbour.
        assert!(matches!(click(72, 28, ffi::LEFT_BUTTON), Move::NoEffect));
        assert!(matches!(click(28, 40, ffi::LEFT_BUTTON), Move::NoEffect));
        // Exactly on a diagonal, or in the very middle.
        assert!(matches!(click(72, 40, ffi::LEFT_BUTTON), Move::NoEffect));
        assert!(matches!(click(80, 48, ffi::LEFT_BUTTON), Move::NoEffect));
        // Off the board.
        assert!(matches!(click(10, 40, ffi::LEFT_BUTTON), Move::Unused));
        assert!(matches!(click(24 + 96, 40, ffi::LEFT_BUTTON), Move::Unused));
        assert!(matches!(click(40, 24 + 64, ffi::RIGHT_BUTTON), Move::Unused));
        assert!(matches!(click(-40, -40, ffi::LEFT_BUTTON), Move::Unused));
        assert!(!ui.cur_visible, "a click hides the keyboard cursor");
        // Without a drawing there is no layout to click on.
        assert!(matches!(
            Dominosa::interpret_move(&state, &mut ui, None, 84, 40, ffi::LEFT_BUTTON),
            Move::Unused
        ));
    }

    #[test]
    fn barriers_cannot_be_clicked_next_to_a_domino() {
        let state = play(&game(1, "001011"), "D0,1");
        let ds = drawstate();
        let mut ui = Dominosa::new_ui(Some(&state));
        assert!(matches!(
            Dominosa::interpret_move(&state, &mut ui, Some(&ds), 84, 40, ffi::RIGHT_BUTTON),
            Move::NoEffect
        ));
        assert_eq!(
            made(Dominosa::interpret_move(&state, &mut ui, Some(&ds), 84, 40, ffi::LEFT_BUTTON)),
            "D1,2"
        );
        assert_eq!(
            made(Dominosa::interpret_move(&state, &mut ui, Some(&ds), 72 + 32, 52, ffi::RIGHT_BUTTON)),
            "E2,5"
        );
    }

    #[test]
    fn keyboard_cursor_moves_between_edges() {
        let state = game(1, "001011");
        let mut ui = Dominosa::new_ui(Some(&state));
        let key = |ui: &mut Ui, button: i32| Dominosa::interpret_move(&state, ui, None, 0, 0, button);
        // The cursor starts on a square, where there is nothing to do.
        assert!(matches!(key(&mut ui, ffi::CURSOR_SELECT), Move::NoEffect));
        assert_eq!(Dominosa::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_bytes(), b"");
        assert!(matches!(key(&mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate));
        assert!(ui.cur_visible);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 0));
        assert_eq!(Dominosa::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_bytes(), b"Place");
        assert_eq!(Dominosa::current_key_label(&ui, &state, ffi::CURSOR_SELECT2).to_bytes(), b"Line");
        assert_eq!(Dominosa::current_key_label(&ui, &state, b'x' as i32).to_bytes(), b"");
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT)), "D0,1");
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT2)), "E0,1");
        // Down and right: the corner between four squares.
        key(&mut ui, ffi::CURSOR_DOWN);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 1));
        assert!(matches!(key(&mut ui, ffi::CURSOR_SELECT), Move::NoEffect));
        key(&mut ui, ffi::CURSOR_RIGHT);
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT)), "D1,4");
        // The cursor stops at the far corner: 2w-1 by 2h-1 positions.
        for _ in 0..10 {
            key(&mut ui, ffi::CURSOR_RIGHT);
            key(&mut ui, ffi::CURSOR_DOWN);
        }
        assert_eq!((ui.cur_x, ui.cur_y), (4, 2));
        key(&mut ui, ffi::CURSOR_UP);
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT2)), "E2,5");
    }

    #[test]
    fn key_labels_follow_what_is_under_the_cursor() {
        let state = play(&game(1, "001011"), "D0,1;E2,5");
        let mut ui = Dominosa::new_ui(Some(&state));
        let label = |ui: &Ui, button: i32| Dominosa::current_key_label(ui, &state, button).to_str().unwrap();
        (ui.cur_x, ui.cur_y) = (1, 0);
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Remove");
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "", "no barrier across a domino");
        (ui.cur_x, ui.cur_y) = (3, 0);
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Place");
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "", "nor beside one");
        assert!(matches!(
            Dominosa::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_SELECT2),
            Move::NoEffect
        ));
        (ui.cur_x, ui.cur_y) = (4, 1);
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Place");
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "Remove");
        (ui.cur_x, ui.cur_y) = (3, 2);
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "Line");
    }

    #[test]
    fn digits_pick_up_to_two_numbers_to_highlight() {
        let state = game(3, "01230123012301230123");
        let mut ui = Dominosa::new_ui(Some(&state));
        let key = |ui: &mut Ui, button: i32| Dominosa::interpret_move(&state, ui, None, 0, 0, button);
        assert!(matches!(key(&mut ui, b'2' as i32), Move::UiUpdate));
        assert_eq!((ui.highlight_1, ui.highlight_2), (2, -1));
        assert!(matches!(key(&mut ui, b'0' as i32 | ffi::MOD_NUM_KEYPAD), Move::UiUpdate));
        assert_eq!((ui.highlight_1, ui.highlight_2), (2, 0));
        assert!(matches!(key(&mut ui, b'3' as i32), Move::NoEffect), "two at most");
        assert!(matches!(key(&mut ui, b'2' as i32), Move::UiUpdate));
        assert_eq!((ui.highlight_1, ui.highlight_2), (-1, 0));
        assert!(matches!(key(&mut ui, b'3' as i32), Move::UiUpdate));
        assert_eq!((ui.highlight_1, ui.highlight_2), (3, 0));
        assert!(matches!(key(&mut ui, b'0' as i32), Move::UiUpdate));
        assert_eq!((ui.highlight_1, ui.highlight_2), (3, -1));
        // Numbers not on this board, and other keys.
        assert!(matches!(key(&mut ui, b'4' as i32), Move::Unused));
        assert!(matches!(key(&mut ui, b'9' as i32), Move::Unused));
        assert!(matches!(key(&mut ui, b'a' as i32), Move::Unused));
        assert!(matches!(key(&mut ui, 0x7fff_0000), Move::Unused));
        assert!(matches!(key(&mut ui, b'/' as i32), Move::Unused));
        assert!(matches!(key(&mut ui, b':' as i32), Move::Unused));
    }

    #[test]
    fn requested_keys_are_the_digits_on_the_board() {
        let (keys, arrows) = Dominosa::request_keys(&params(3, DIFF_BASIC));
        assert_eq!(keys.iter().map(|k| k.button as u8).collect::<Vec<_>>(), b"0123");
        assert!(keys.iter().all(|k| k.label.is_none() && !k.needs_arrows));
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT_RIGHT);
        let (keys, _) = Dominosa::request_keys(&params(15, DIFF_BASIC));
        assert_eq!(keys.iter().map(|k| k.button as u8).collect::<Vec<_>>(), b"0123456789");
    }

    // ---- Text and sizes ----

    #[test]
    fn text_format_shows_dominoes_and_barriers() {
        let state = game(1, "001011");
        assert!(Dominosa::can_format_as_text_now(&state.params));
        assert!(!Dominosa::can_format_as_text_now(&params(1000, DIFF_BASIC)));
        let blank = " ".repeat(13);
        assert_eq!(
            Dominosa::text_format(&state),
            format!("{blank}\n  0   0   1  \n{blank}\n  0   1   1  \n{blank}\n")
        );
        let s = play(&state, "D0,1;E2,5;D3,4");
        assert_eq!(
            Dominosa::text_format(&s),
            concat!(
                "+-------+    \n",
                "| 0   0 | 1  \n",
                "+-------+ -  \n",
                "| 0   1 | 1  \n",
                "+-------+    \n"
            )
        );
        let s = play(&state, "D0,3;E1,2");
        assert_eq!(
            Dominosa::text_format(&s),
            concat!(
                "+---+        \n",
                "| 0 | 0 | 1  \n",
                "|   |        \n",
                "| 0 | 1   1  \n",
                "+---+        \n"
            )
        );
    }

    #[test]
    fn text_format_fits_two_and_three_digit_numbers() {
        let (p, desc) = generate(12, DIFF_AMBIGUOUS, "wide");
        let state = Dominosa::new_game(&p, desc.desc.as_bytes());
        let text = Dominosa::text_format(&state);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 2 * 13 + 1);
        assert!(lines.iter().all(|line| line.len() == 4 * 14 + 1));
        let shown: Vec<i32> = lines[1].split_whitespace().map(|v| v.parse().unwrap()).collect();
        assert_eq!(shown, state.numbers[..14]);
    }

    #[test]
    fn size_and_cursor_location() {
        let p = params(6, DIFF_BASIC);
        // Eight squares by seven, and a border of three quarters of one.
        assert_eq!(Dominosa::compute_size(&p, 32, None), (8 * 32 + 48, 7 * 32 + 48));
        assert_eq!(Dominosa::compute_size(&p, 10, None), (8 * 10 + 14, 7 * 10 + 14));
        let (p, desc) = generate(6, DIFF_BASIC, "cursor");
        let state = Dominosa::new_game(&p, desc.desc.as_bytes());
        let ds = drawstate();
        let mut ui = Dominosa::new_ui(Some(&state));
        assert_eq!(Dominosa::cursor_location(&ui, &ds, &state, &p), None);
        ui.cur_visible = true;
        (ui.cur_x, ui.cur_y) = (3, 4);
        let (x, y, w, h) = Dominosa::cursor_location(&ui, &ds, &state, &p).unwrap();
        // A box a little over half a square, centred on the edge between
        // squares (1, 2) and (2, 2).
        assert_eq!((w, h), (18, 18));
        assert_eq!((x, y), (24 + 2 * 32 - 8, 24 + 2 * 32 + 8));
    }

    #[test]
    fn game_constants() {
        assert_eq!(Dominosa::NAME.to_bytes(), b"Dominosa");
        const { assert!(Dominosa::CAN_SOLVE && Dominosa::CAN_FORMAT_AS_TEXT_EVER && !Dominosa::WANTS_STATUSBAR) };
        assert_eq!(Dominosa::PREFERRED_TILESIZE, 32);
    }
}
