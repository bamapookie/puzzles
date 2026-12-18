//! Loopy: draw a single closed loop along the edges of a grid, so that
//! each number has that many of the edges round it in the loop.
//!
//! Ported from `loopy.c` in Simon Tatham's Portable Puzzle Collection
//! (Mike Pinna, then Lambros Lambrou for grids other than squares).

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{Blitter, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc, PresetEntry};
use crate::grid::{self, Grid, OUTSIDE};
use crate::loopgen::{self, FACE_BLACK, FACE_GREY};
use crate::random::RandomState;
use crate::util::{atoi, digits};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_char, CStr};
use core::fmt::Write;

const COL_BACKGROUND: i32 = 0;
const COL_FOREGROUND: i32 = 1;
const COL_LINEUNKNOWN: i32 = 2;
const COL_HIGHLIGHT: i32 = 3;
const COL_MISTAKE: i32 = 4;
const COL_SATISFIED: i32 = 5;
const COL_CURSOR: i32 = 6;
const COL_FAINT: i32 = 7;
const NCOLOURS: usize = 8;

const PREF_DRAW_FAINT_LINES: usize = 0;
const PREF_AUTO_FOLLOW: usize = 1;

const DIFF_EASY: i32 = 0;
const DIFF_NORMAL: i32 = 1;
const DIFF_TRICKY: i32 = 2;
const DIFF_HARD: i32 = 3;
const DIFF_MAX: i32 = 4;
const DIFFNAMES: [&str; 4] = ["Easy", "Normal", "Tricky", "Hard"];
const DIFFCHARS: &[u8] = b"enth";

/// What is known of an edge.
const LINE_YES: u8 = 0;
const LINE_UNKNOWN: u8 = 1;
const LINE_NO: u8 = 2;
/// As drawn, there is one more: a line that is a mistake.
const DS_LINE_ERROR: u8 = 3;

fn opp(line: u8) -> u8 {
    2 - line
}

/// The shapes of grid on offer. Their places in this list are written
/// into game IDs, and are not the numbers `grid.c` gives them.
struct GridKind {
    name: &'static str,
    kind: i32,
    /// The least that both the width and the height may be,
    amin: i32,
    /// and the least that the larger of them may be.
    omin: i32,
}

const fn kind(name: &'static str, kind: i32, amin: i32, omin: i32) -> GridKind {
    GridKind { name, kind, amin, omin }
}

const GRIDS: [GridKind; 18] = [
    kind("Squares", grid::GRID_SQUARE, 3, 3),
    kind("Triangular", grid::GRID_TRIANGULAR, 3, 3),
    kind("Honeycomb", grid::GRID_HONEYCOMB, 3, 3),
    kind("Snub-Square", grid::GRID_SNUBSQUARE, 3, 3),
    kind("Cairo", grid::GRID_CAIRO, 3, 4),
    kind("Great-Hexagonal", grid::GRID_GREATHEXAGONAL, 3, 3),
    kind("Octagonal", grid::GRID_OCTAGONAL, 3, 3),
    kind("Kites", grid::GRID_KITE, 3, 3),
    kind("Floret", grid::GRID_FLORET, 1, 2),
    kind("Dodecagonal", grid::GRID_DODECAGONAL, 2, 2),
    kind("Great-Dodecagonal", grid::GRID_GREATDODECAGONAL, 2, 2),
    kind("Penrose (kite/dart)", grid::GRID_PENROSE_P2, 3, 3),
    kind("Penrose (rhombs)", grid::GRID_PENROSE_P3, 3, 3),
    kind("Great-Great-Dodecagonal", grid::GRID_GREATGREATDODECAGONAL, 2, 2),
    kind("Kagome", grid::GRID_KAGOME, 3, 3),
    kind("Compass-Dodecagonal", grid::GRID_COMPASSDODECAGONAL, 2, 2),
    kind("Hats", grid::GRID_HATS, 6, 6),
    kind("Spectres", grid::GRID_SPECTRES, 6, 6),
];
const GRID_CONFIGS: &CStr = c":Squares:Triangular:Honeycomb:Snub-Square:Cairo:Great-Hexagonal:Octagonal:Kites:Floret:Dodecagonal:Great-Dodecagonal:Penrose (kite/dart):Penrose (rhombs):Great-Great-Dodecagonal:Kagome:Compass-Dodecagonal:Hats:Spectres";

const LOOPY_GRID_SQUARE: i32 = 0;
const LOOPY_GRID_TRIANGULAR: i32 = 1;
const LOOPY_GRID_HONEYCOMB: i32 = 2;
const LOOPY_GRID_SNUBSQUARE: i32 = 3;
const LOOPY_GRID_CAIRO: i32 = 4;
const LOOPY_GRID_GREATHEXAGONAL: i32 = 5;
const LOOPY_GRID_OCTAGONAL: i32 = 6;
const LOOPY_GRID_KITE: i32 = 7;
const LOOPY_GRID_FLORET: i32 = 8;
const LOOPY_GRID_DODECAGONAL: i32 = 9;
const LOOPY_GRID_GREATDODECAGONAL: i32 = 10;
const LOOPY_GRID_PENROSE_P2: i32 = 11;
const LOOPY_GRID_PENROSE_P3: i32 = 12;
const LOOPY_GRID_GREATGREATDODECAGONAL: i32 = 13;
const LOOPY_GRID_KAGOME: i32 = 14;
const LOOPY_GRID_COMPASSDODECAGONAL: i32 = 15;
const LOOPY_GRID_HATS: i32 = 16;
const LOOPY_GRID_SPECTRES: i32 = 17;

const PREFERRED_TILE_SIZE: i32 = 32;
const FLASH_TIME: f32 = 0.5;

fn border(tilesize: i32) -> i32 {
    tilesize / 2
}

/// The largest face any grid has, which the solver's tables are made
/// for.
const MAX_FACE_SIZE: usize = 14;

const GRID_DESC_SEP: u8 = b'_';

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Params {
    w: i32,
    h: i32,
    diff: i32,
    /// An index into `GRIDS`.
    kind: i32,
}

const fn preset(w: i32, h: i32, diff: i32, kind: i32) -> Params {
    Params { w, h, diff, kind }
}

// (The app is built as for a small screen.)
const PRESETS_TOP: [Params; 9] = [
    preset(7, 7, DIFF_EASY, LOOPY_GRID_SQUARE),
    preset(7, 7, DIFF_NORMAL, LOOPY_GRID_SQUARE),
    preset(7, 7, DIFF_HARD, LOOPY_GRID_SQUARE),
    preset(7, 7, DIFF_HARD, LOOPY_GRID_TRIANGULAR),
    preset(5, 5, DIFF_HARD, LOOPY_GRID_SNUBSQUARE),
    preset(7, 7, DIFF_HARD, LOOPY_GRID_CAIRO),
    preset(5, 5, DIFF_HARD, LOOPY_GRID_KITE),
    preset(6, 6, DIFF_HARD, LOOPY_GRID_PENROSE_P2),
    preset(6, 6, DIFF_HARD, LOOPY_GRID_PENROSE_P3),
];

const PRESETS_MORE: [Params; 11] = [
    preset(7, 7, DIFF_HARD, LOOPY_GRID_HONEYCOMB),
    preset(5, 4, DIFF_HARD, LOOPY_GRID_GREATHEXAGONAL),
    preset(5, 4, DIFF_HARD, LOOPY_GRID_KAGOME),
    preset(5, 5, DIFF_HARD, LOOPY_GRID_OCTAGONAL),
    preset(3, 3, DIFF_HARD, LOOPY_GRID_FLORET),
    preset(3, 3, DIFF_HARD, LOOPY_GRID_DODECAGONAL),
    preset(3, 3, DIFF_HARD, LOOPY_GRID_GREATDODECAGONAL),
    preset(3, 2, DIFF_HARD, LOOPY_GRID_GREATGREATDODECAGONAL),
    preset(3, 3, DIFF_HARD, LOOPY_GRID_COMPASSDODECAGONAL),
    preset(6, 6, DIFF_HARD, LOOPY_GRID_HATS),
    preset(6, 6, DIFF_HARD, LOOPY_GRID_SPECTRES),
];

fn preset_entry(p: &Params) -> PresetEntry<Params> {
    // (Height first, as the C has it.)
    let name = format!("{}x{} {} - {}", p.h, p.w, GRIDS[p.kind as usize].name, DIFFNAMES[p.diff as usize]);
    PresetEntry::Preset(name, *p)
}

fn make_grid(params: &Params, grid_desc: Option<&[u8]>) -> Grid {
    Grid::new(GRIDS[params.kind as usize].kind, params.w, params.h, grid_desc)
}

#[derive(Clone)]
pub struct State {
    grid: Rc<Grid>,
    /// The number in each face, or -1.
    clues: Rc<[i8]>,
    lines: Vec<u8>,
    line_errors: Vec<bool>,
    /// Whether the lines drawn are one loop and nothing else.
    exactly_one_loop: bool,
    solved: bool,
    cheated: bool,
    /// An index into `GRIDS`, for the text format.
    grid_type: i32,
}

fn clue_char(c: i8) -> u8 {
    if c < 0 {
        b' '
    } else if c < 10 {
        c as u8 + b'0'
    } else {
        c as u8 - 10 + b'A'
    }
}

// ----------------------------------------------------------------------
// The solver.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    /// The only solution the solver could find.
    Solved,
    /// Definitely not a solution.
    Mistake,
    /// A solution, but perhaps not the only one.
    Ambiguous,
    /// Perhaps part of a solution.
    Incomplete,
}

/// A set of things (faces, dots or edges, by number) that a deduction
/// has yet to look at again.
struct Dirty {
    words: Vec<u64>,
}

impl Dirty {
    fn all(n: usize) -> Dirty {
        Dirty { words: vec![!0; n.div_ceil(64)] }
    }

    fn set(&mut self, i: usize) {
        self.words[i / 64] |= 1 << (i % 64);
    }

    fn clear(&mut self, i: usize) {
        self.words[i / 64] &= !(1 << (i % 64));
    }

    fn none(n: usize) -> Dirty {
        Dirty { words: vec![0; n.div_ceil(64)] }
    }

    /// Takes out the first member that is `from` or more and below
    /// `n`.
    fn take_next(&mut self, from: usize, n: usize) -> Option<usize> {
        let mut w = from / 64;
        if w >= self.words.len() {
            return None;
        }
        let mut bits = self.words[w] & (!0u64 << (from % 64));
        loop {
            if bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                let i = w * 64 + bit;
                if i >= n {
                    return None;
                }
                self.words[w] &= !(1 << bit);
                return Some(i);
            }
            w += 1;
            if w >= self.words.len() {
                return None;
            }
            bits = self.words[w];
        }
    }
}

/// The passes the deductions make, each over all the faces, dots or
/// edges: the rules of the game over faces and dots, the pairs of
/// edges over faces and dots, and the classes of edges over faces,
/// dots and edges.
const TRIVIAL_FACES: usize = 0;
const TRIVIAL_DOTS: usize = 1;
const DLINE_FACES: usize = 2;
const DLINE_DOTS: usize = 3;
const LINEDSF_FACES: usize = 4;
const LINEDSF_DOTS: usize = 5;
const LINEDSF_EDGES: usize = 6;
const PASSES: usize = 7;

/// What the solver needs to know of a grid besides the grid, worked
/// out once for all the times a generator runs it.
struct Tables {
    /// The faces (two at the most, then `OUTSIDE`) that have each pair
    /// of edges at one of their corners.
    dline_faces: Vec<[u32; 2]>,
}

/// The pair of edges that ends with the `i`th edge of a face, going
/// clockwise round the face; the dot they share is its `i`th.
fn dline_index_from_face(g: &Grid, f: usize, i: usize) -> usize {
    let e = g.face_edges(f)[i] as usize;
    let d = g.face_dots(f)[i];
    2 * e + (g.edges[e].dot1 == d) as usize
}

impl Tables {
    fn new(g: &Grid) -> Tables {
        let mut dline_faces = vec![[OUTSIDE; 2]; 2 * g.num_edges()];
        for f in 0..g.num_faces() {
            for i in 0..g.face_order(f) {
                let slots = &mut dline_faces[dline_index_from_face(g, f, i)];
                if slots[0] == OUTSIDE || slots[0] == f as u32 {
                    slots[0] = f as u32;
                } else {
                    assert!(slots[1] == OUTSIDE || slots[1] == f as u32);
                    slots[1] = f as u32;
                }
            }
        }
        Tables { dline_faces }
    }
}

/// The solver. It makes the C's deductions in the C's order: each of
/// the four kinds goes over every face, then every dot (and one of
/// them every edge), again and again until nothing comes of it. Most
/// of those visits find nothing, because nothing the visit looks at
/// has changed since the last one that found nothing. So each pass
/// keeps a set of the things something has happened near, and visits
/// only those, in the same order; everything that writes says which
/// visits read what it wrote. With `plain` set every visit is made,
/// as in the C, which the tests use to show the two never differ.
struct Solver<'a> {
    g: &'a Grid,
    tables: &'a Tables,
    plain: bool,
    dirty: [Dirty; PASSES],
    /// The edges of each class of `linedsf`, each pointing to the
    /// next, round in a ring.
    class_next: Vec<u32>,
    /// How many edges are lines, those that have become lines since
    /// loops were last looked for, the dots that have had a line, and
    /// the edges between two such dots: the only ones that can close
    /// a loop.
    edgecount: i32,
    new_yes: Vec<u32>,
    dot_has_yes: Vec<bool>,
    closable: Dirty,
    /// The face a pass is at, if it is at one, and the faces whose
    /// numbers have mattered: those whose visits have written anything,
    /// and those that were short of their lines when that was asked.
    cur_face: usize,
    used: Vec<bool>,
    /// Whether two edges were found to be both the same and opposite.
    clash: bool,
    clues: &'a [i8],
    lines: Vec<u8>,
    status: Status,
    /// For the first dot of each class of joined dots, how many dots
    /// are in it: one, for a dot with no line to it.
    looplen: Vec<i32>,
    /// The level being solved at, which some deductions look at.
    diff: i32,
    dot_yes_count: Vec<i8>,
    dot_no_count: Vec<i8>,
    face_yes_count: Vec<i8>,
    face_no_count: Vec<i8>,
    dot_solved: Vec<bool>,
    face_solved: Vec<bool>,
    dotdsf: Dsf,
    /// From Normal: for each pair of edges next to each other round a
    /// dot, bit 0 if at least one of them is a line and bit 1 if at
    /// most one is.
    dlines: Vec<u8>,
    /// At Hard: edges known to be the same as each other, or opposite.
    linedsf: Option<Dsf>,
}

/// The four deductions, in order of cost, and the level each belongs
/// to.
const SOLVER_DIFFS: [i32; 4] = [DIFF_EASY, DIFF_NORMAL, DIFF_HARD, DIFF_EASY];

fn is_atleastone(dlines: &[u8], index: usize) -> bool {
    dlines[index] & 1 != 0
}

fn is_atmostone(dlines: &[u8], index: usize) -> bool {
    dlines[index] & 2 != 0
}

/// A parity as the C keeps it, in an `int`, taken with whether two
/// edges are opposite to the first of their class: anything but nought
/// is "odd". (The parity can be -1, when a face has more lines than its
/// number, and then it is odd whatever the edges are.)
fn odd(total_parity: i32, inv1: bool, inv2: bool) -> bool {
    (total_parity ^ inv1 as i32 ^ inv2 as i32) != 0
}

impl<'a> Solver<'a> {
    fn new(
        g: &'a Grid,
        tables: &'a Tables,
        clues: &'a [i8],
        lines: &[u8],
        diff: i32,
        plain: bool,
    ) -> Solver<'a> {
        let (num_dots, num_faces, num_edges) = (g.num_dots(), g.num_faces(), g.num_edges());
        let mut solver = Solver {
            g,
            tables,
            plain,
            dirty: [
                Dirty::all(num_faces),
                Dirty::all(num_dots),
                Dirty::all(num_faces),
                Dirty::all(num_dots),
                Dirty::all(num_faces),
                Dirty::all(num_dots),
                Dirty::all(num_edges),
            ],
            class_next: if diff < DIFF_HARD { Vec::new() } else { (0..num_edges as u32).collect() },
            edgecount: 0,
            new_yes: Vec::new(),
            dot_has_yes: vec![false; num_dots],
            closable: Dirty::none(num_edges),
            cur_face: usize::MAX,
            used: vec![false; num_faces],
            clash: false,
            clues,
            lines: lines.to_vec(),
            status: Status::Incomplete,
            looplen: vec![1; num_dots],
            diff,
            dot_yes_count: vec![0; num_dots],
            dot_no_count: vec![0; num_dots],
            face_yes_count: vec![0; num_faces],
            face_no_count: vec![0; num_faces],
            dot_solved: vec![false; num_dots],
            face_solved: vec![false; num_faces],
            dotdsf: Dsf::new(num_dots),
            dlines: if diff < DIFF_NORMAL { Vec::new() } else { vec![0; 2 * num_edges] },
            linedsf: if diff < DIFF_HARD { None } else { Some(Dsf::new_flip(num_edges)) },
        };
        // (Lines there from the start are lines, though the C does not
        // count them at their dots and faces.)
        for i in 0..num_edges {
            if solver.lines[i] == LINE_YES {
                solver.now_yes(i);
            }
        }
        solver
    }

    /// Notes that an edge has become a line, for the search for loops.
    fn now_yes(&mut self, i: usize) {
        let g = self.g;
        self.edgecount += 1;
        self.new_yes.push(i as u32);
        let e = g.edges[i];
        for d in [e.dot1 as usize, e.dot2 as usize] {
            if !self.dot_has_yes[d] {
                self.dot_has_yes[d] = true;
                for &x in g.dot_edges(d) {
                    let other = g.edges[x as usize];
                    let o = if other.dot1 as usize == d { other.dot2 } else { other.dot1 } as usize;
                    if self.dot_has_yes[o] {
                        self.closable.set(x as usize);
                    }
                }
            }
        }
    }

    /// The next thing for a pass to visit, from `pos` on.
    fn next(&mut self, pass: usize, pos: usize, n: usize) -> Option<usize> {
        if self.plain {
            (pos < n).then_some(pos)
        } else {
            self.dirty[pass].take_next(pos, n)
        }
    }

    /// Notes which visits read the state of an edge. (The rules of the
    /// game look, from a face, for lines among all the edges that meet
    /// its corners.)
    fn touch_line(&mut self, i: usize, yes: bool) {
        if self.cur_face != usize::MAX {
            self.used[self.cur_face] = true;
        }
        if self.plain {
            return;
        }
        let g = self.g;
        let e = g.edges[i];
        for f in [e.face1, e.face2].into_iter().flatten() {
            self.dirty[TRIVIAL_FACES].set(f as usize);
            self.dirty[DLINE_FACES].set(f as usize);
            self.dirty[LINEDSF_FACES].set(f as usize);
        }
        for d in [e.dot1 as usize, e.dot2 as usize] {
            self.dirty[TRIVIAL_DOTS].set(d);
            self.dirty[DLINE_DOTS].set(d);
            self.dirty[LINEDSF_DOTS].set(d);
            if yes {
                for &f in g.dot_faces(d) {
                    if f != OUTSIDE {
                        self.dirty[TRIVIAL_FACES].set(f as usize);
                    }
                }
            }
        }
        if !self.class_next.is_empty() {
            // Every edge of its class is compared with the first.
            let mut m = i;
            loop {
                self.dirty[LINEDSF_EDGES].set(m);
                m = self.class_next[m] as usize;
                if m == i {
                    break;
                }
            }
        }
    }

    /// The same for the flags of a pair of edges.
    fn touch_dline(&mut self, index: usize) {
        if self.cur_face != usize::MAX {
            self.used[self.cur_face] = true;
        }
        if self.plain {
            return;
        }
        for f in self.tables.dline_faces[index] {
            if f != OUTSIDE {
                self.dirty[DLINE_FACES].set(f as usize);
            }
        }
        let e = self.g.edges[index / 2];
        let d = if index & 1 != 0 { e.dot1 } else { e.dot2 } as usize;
        self.dirty[DLINE_DOTS].set(d);
        self.dirty[LINEDSF_DOTS].set(d);
    }

    /// The same for a class of edges that has just been made of two.
    fn touch_class(&mut self, start: usize) {
        if self.cur_face != usize::MAX {
            self.used[self.cur_face] = true;
        }
        if self.plain {
            return;
        }
        let g = self.g;
        let mut m = start;
        loop {
            self.dirty[LINEDSF_EDGES].set(m);
            let e = g.edges[m];
            for f in [e.face1, e.face2].into_iter().flatten() {
                self.dirty[LINEDSF_FACES].set(f as usize);
            }
            self.dirty[LINEDSF_DOTS].set(e.dot1 as usize);
            self.dirty[LINEDSF_DOTS].set(e.dot2 as usize);
            m = self.class_next[m] as usize;
            if m == start {
                break;
            }
        }
    }

    fn set_atleastone(&mut self, index: usize) -> bool {
        if self.dlines[index] & 1 != 0 {
            return false;
        }
        self.dlines[index] |= 1;
        self.touch_dline(index);
        true
    }

    fn set_atmostone(&mut self, index: usize) -> bool {
        if self.dlines[index] & 2 != 0 {
            return false;
        }
        self.dlines[index] |= 2;
        self.touch_dline(index);
        true
    }

    /// Sets an edge, keeping the counts for its dots and faces.
    /// Returns whether that changed it.
    fn set_line(&mut self, i: usize, line_new: u8) -> bool {
        debug_assert!(line_new != LINE_UNKNOWN);
        let line_old = self.lines[i];
        if line_old == line_new {
            return false;
        }
        self.lines[i] = line_new;
        self.touch_line(i, line_old == LINE_YES || line_new == LINE_YES);
        if line_new == LINE_YES {
            self.now_yes(i);
        } else if line_old == LINE_YES {
            self.edgecount -= 1;
        }

        let e = self.g.edges[i];
        let (dots, faces) = if line_new == LINE_YES {
            (&mut self.dot_yes_count, &mut self.face_yes_count)
        } else {
            (&mut self.dot_no_count, &mut self.face_no_count)
        };
        dots[e.dot1 as usize] += 1;
        dots[e.dot2 as usize] += 1;
        if let Some(f) = e.face1 {
            faces[f as usize] += 1;
        }
        if let Some(f) = e.face2 {
            faces[f as usize] += 1;
        }
        true
    }

    /// Joins the two dots of an edge that is a line, keeping the size
    /// of the path they are in. Returns whether they were joined
    /// already, that is, whether the edge closes a loop.
    fn merge_dots(&mut self, edge_index: usize) -> bool {
        let e = self.g.edges[edge_index];
        let i = self.dotdsf.canonify(e.dot1 as usize);
        let j = self.dotdsf.canonify(e.dot2 as usize);
        if i == j {
            true
        } else {
            let len = self.looplen[i] + self.looplen[j];
            self.dotdsf.merge(i, j);
            let i = self.dotdsf.canonify(i);
            self.looplen[i] = len;
            false
        }
    }

    /// Records that two edges are the same, or opposite. Returns
    /// whether that is news.
    fn merge_lines(&mut self, i: usize, j: usize, mut inverse: bool) -> bool {
        let linedsf = self.linedsf.as_mut().expect("Hard");
        let (i, inv_tmp) = linedsf.canonify_flip(i);
        inverse ^= inv_tmp;
        let (j, inv_tmp) = linedsf.canonify_flip(j);
        inverse ^= inv_tmp;
        if i == j {
            // (Known already; or known to be the other way, which only
            // numbers that cannot all be right lead to. The C stops
            // the program there. Here it is a mistake like any other.)
            if inverse {
                self.clash = true;
                self.status = Status::Mistake;
            }
            return false;
        }
        linedsf.merge_flip(i, j, inverse);
        self.class_next.swap(i, j);
        self.touch_class(i);
        true
    }

    /// Sets every edge at a dot that is in one state to another.
    fn dot_setall(&mut self, dot: usize, old_type: u8, new_type: u8) -> bool {
        if old_type == new_type {
            return false;
        }
        let g = self.g;
        let mut retval = false;
        for &e in g.dot_edges(dot) {
            if self.lines[e as usize] == old_type {
                let r = self.set_line(e as usize, new_type);
                debug_assert!(r);
                retval = true;
            }
        }
        retval
    }

    /// The same round a face.
    fn face_setall(&mut self, face: usize, old_type: u8, new_type: u8) -> bool {
        if old_type == new_type {
            return false;
        }
        let g = self.g;
        let mut retval = false;
        for &e in g.face_edges(face) {
            if self.lines[e as usize] == old_type {
                let r = self.set_line(e as usize, new_type);
                debug_assert!(r);
                retval = true;
            }
        }
        retval
    }

    /// The pair of edges that starts with the `i`th edge of a dot and
    /// goes on clockwise round it. (An edge has two such pairs, one at
    /// each end.)
    fn dline_index_from_dot(&self, d: usize, i: usize) -> usize {
        let e = self.g.dot_edges(d)[i] as usize;
        2 * e + (self.g.edges[e].dot1 as usize == d) as usize
    }

    /// At a dot with four unknown edges where one of a pair next to
    /// each other (starting at `edge`) is the only line: the opposite
    /// pair, if those two are next to each other, has at least one.
    fn dline_set_opp_atleastone(&mut self, d: usize, edge: usize) -> bool {
        let g = self.g;
        let edges = g.dot_edges(d);
        let n = edges.len();
        for opp in 0..n {
            if opp == edge || opp == edge + 1 || opp + 1 == edge {
                continue;
            }
            if opp == 0 && edge == n - 1 {
                continue;
            }
            if opp == n - 1 && edge == 0 {
                continue;
            }
            let opp2 = if opp + 1 == n { 0 } else { opp + 1 };
            if self.lines[edges[opp] as usize] != LINE_UNKNOWN {
                continue;
            }
            if self.lines[edges[opp2] as usize] != LINE_UNKNOWN {
                continue;
            }
            let opp_dline_index = self.dline_index_from_dot(d, opp);
            return self.set_atleastone(opp_dline_index);
        }
        false
    }

    /// Sets pairs of unknown edges round a face that are known to be
    /// the same as each other. (It reports no progress, whatever it
    /// does: the C never sets its return value.)
    fn face_setall_identical(&mut self, face_index: usize, line_new: u8) -> bool {
        let g = self.g;
        let edges = g.face_edges(face_index);
        let n = edges.len();
        for i in 0..n {
            let line1_index = edges[i] as usize;
            if self.lines[line1_index] != LINE_UNKNOWN {
                continue;
            }
            for j in i + 1..n {
                let line2_index = edges[j] as usize;
                if self.lines[line2_index] != LINE_UNKNOWN {
                    continue;
                }
                let linedsf = self.linedsf.as_mut().expect("Hard");
                let (can1, inv1) = linedsf.canonify_flip(line1_index);
                let (can2, inv2) = linedsf.canonify_flip(line2_index);
                if can1 == can2 && inv1 == inv2 {
                    self.set_line(line1_index, line_new);
                    self.set_line(line2_index, line_new);
                }
            }
        }
        false
    }

    /// The first `N` unknown edges of a list.
    fn find_unknowns<const N: usize>(&self, edge_list: &[u32]) -> [usize; N] {
        let mut e = [0; N];
        let mut c = 0;
        let mut list = edge_list.iter();
        while c < N {
            let line_index = *list.next().expect("as many unknowns as counted") as usize;
            if self.lines[line_index] == LINE_UNKNOWN {
                e[c] = line_index;
                c += 1;
            }
        }
        e
    }

    /// Deductions from knowing whether the number of lines among a few
    /// unknown edges (of a face or a dot) is odd or even. Returns the
    /// level to go back to, or `DIFF_MAX` if nothing came of it.
    fn parity_deductions(&mut self, edge_list: &[u32], total_parity: i32, unknown_count: i32) -> i32 {
        let mut diff = DIFF_MAX;
        if unknown_count == 2 {
            let e: [usize; 2] = self.find_unknowns(edge_list);
            if self.merge_lines(e[0], e[1], total_parity != 0) {
                diff = diff.min(DIFF_HARD);
            }
        } else if unknown_count == 3 {
            let e: [usize; 3] = self.find_unknowns(edge_list);
            let linedsf = self.linedsf.as_mut().expect("Hard");
            let (can0, inv0) = linedsf.canonify_flip(e[0]);
            let (can1, inv1) = linedsf.canonify_flip(e[1]);
            let (can2, inv2) = linedsf.canonify_flip(e[2]);
            let line = |o: bool| if o { LINE_YES } else { LINE_NO };
            if can0 == can1 {
                if self.set_line(e[2], line(odd(total_parity, inv0, inv1))) {
                    diff = diff.min(DIFF_EASY);
                }
            }
            if can0 == can2 {
                if self.set_line(e[1], line(odd(total_parity, inv0, inv2))) {
                    diff = diff.min(DIFF_EASY);
                }
            }
            if can1 == can2 {
                if self.set_line(e[0], line(odd(total_parity, inv1, inv2))) {
                    diff = diff.min(DIFF_EASY);
                }
            }
        } else if unknown_count == 4 {
            let e: [usize; 4] = self.find_unknowns(edge_list);
            let linedsf = self.linedsf.as_mut().expect("Hard");
            let (can0, inv0) = linedsf.canonify_flip(e[0]);
            let (can1, inv1) = linedsf.canonify_flip(e[1]);
            let (can2, inv2) = linedsf.canonify_flip(e[2]);
            let (can3, inv3) = linedsf.canonify_flip(e[3]);
            let merged = if can0 == can1 {
                self.merge_lines(e[2], e[3], odd(total_parity, inv0, inv1))
            } else if can0 == can2 {
                self.merge_lines(e[1], e[3], odd(total_parity, inv0, inv2))
            } else if can0 == can3 {
                self.merge_lines(e[1], e[2], odd(total_parity, inv0, inv3))
            } else if can1 == can2 {
                self.merge_lines(e[0], e[3], odd(total_parity, inv1, inv2))
            } else if can1 == can3 {
                self.merge_lines(e[0], e[2], odd(total_parity, inv1, inv3))
            } else if can2 == can3 {
                self.merge_lines(e[0], e[1], odd(total_parity, inv2, inv3))
            } else {
                false
            };
            if merged {
                diff = diff.min(DIFF_HARD);
            }
        }
        diff
    }

    // The four deductions. Each returns the lowest level whose
    // deductions might make something of what it has just done (so one
    // that adds a line returns Easy), or `DIFF_MAX` for nothing done.

    /// The rules of the game.
    fn trivial_deductions(&mut self) -> i32 {
        let g = self.g;
        let mut diff = DIFF_MAX;

        let mut pos = 0;
        while let Some(i) = self.next(TRIVIAL_FACES, pos, g.num_faces()) {
            pos = i + 1;
            self.cur_face = i;
            if self.face_solved[i] {
                continue;
            }
            let order = g.face_order(i) as i32;
            let current_yes = self.face_yes_count[i] as i32;
            let current_no = self.face_no_count[i] as i32;

            if current_yes + current_no == order {
                self.face_solved[i] = true;
                continue;
            }

            let clue = self.clues[i] as i32;
            if clue < 0 {
                continue;
            }

            // A number so large that all the unknown edges must be
            // lines, or so small that none can be.
            if clue < current_yes {
                self.status = Status::Mistake;
                return DIFF_EASY;
            }
            if clue == current_yes {
                if self.face_setall(i, LINE_UNKNOWN, LINE_NO) {
                    diff = diff.min(DIFF_EASY);
                }
                self.face_solved[i] = true;
                continue;
            }

            if order - clue < current_no {
                self.status = Status::Mistake;
                return DIFF_EASY;
            }
            if order - clue == current_no {
                if self.face_setall(i, LINE_UNKNOWN, LINE_YES) {
                    diff = diff.min(DIFF_EASY);
                }
                self.face_solved[i] = true;
                continue;
            }

            if order - clue == current_no + 1 && order - current_yes - current_no > 2 {
                // One short of that: two unknown edges next to each
                // other, at a dot that has a line from elsewhere,
                // cannot both be lines, so all the others are.
                let edges = g.face_edges(i);
                let n = edges.len();
                let mut found = None;
                'search: for j in 0..n {
                    let e1 = edges[j] as usize;
                    let e2 = edges[if j + 1 < n { j + 1 } else { 0 }] as usize;
                    let (a, b) = (g.edges[e1], g.edges[e2]);
                    let d = if a.dot1 == b.dot1 || a.dot1 == b.dot2 {
                        a.dot1
                    } else {
                        debug_assert!(a.dot2 == b.dot1 || a.dot2 == b.dot2);
                        a.dot2
                    };
                    if self.lines[e1] == LINE_UNKNOWN && self.lines[e2] == LINE_UNKNOWN {
                        for &e in g.dot_edges(d as usize) {
                            if self.lines[e as usize] == LINE_YES {
                                found = Some((e1, e2));
                                break 'search;
                            }
                        }
                    }
                }
                let Some((e1, e2)) = found else { continue };
                for &e in edges {
                    let e = e as usize;
                    if self.lines[e] == LINE_UNKNOWN && e != e1 && e != e2 {
                        let r = self.set_line(e, LINE_YES);
                        debug_assert!(r);
                        diff = diff.min(DIFF_EASY);
                    }
                }
            }
        }

        self.cur_face = usize::MAX;
        let mut pos = 0;
        while let Some(i) = self.next(TRIVIAL_DOTS, pos, g.num_dots()) {
            pos = i + 1;
            if self.dot_solved[i] {
                continue;
            }
            let yes = self.dot_yes_count[i] as i32;
            let no = self.dot_no_count[i] as i32;
            let unknown = g.dot_order(i) as i32 - yes - no;

            if yes == 0 {
                if unknown == 0 {
                    self.dot_solved[i] = true;
                } else if unknown == 1 {
                    self.dot_setall(i, LINE_UNKNOWN, LINE_NO);
                    diff = diff.min(DIFF_EASY);
                    self.dot_solved[i] = true;
                }
            } else if yes == 1 {
                if unknown == 0 {
                    self.status = Status::Mistake;
                    return DIFF_EASY;
                } else if unknown == 1 {
                    self.dot_setall(i, LINE_UNKNOWN, LINE_YES);
                    diff = diff.min(DIFF_EASY);
                }
            } else if yes == 2 {
                if unknown > 0 {
                    self.dot_setall(i, LINE_UNKNOWN, LINE_NO);
                    diff = diff.min(DIFF_EASY);
                }
                self.dot_solved[i] = true;
            } else {
                self.status = Status::Mistake;
                return DIFF_EASY;
            }
        }

        diff
    }

    /// What follows from knowing, of two edges next to each other, that
    /// at least or at most one is a line.
    fn dline_deductions(&mut self) -> i32 {
        let g = self.g;
        let mut diff = DIFF_MAX;

        // For each face, `maxs[j][k]` and `mins[j][k]` bound the number
        // of lines among the edges from its dot j clockwise to its dot
        // k. One edge is bounded by its own state and two by the pair's
        // flags; longer runs by adding up shorter ones, split after
        // one edge and after two.
        let mut pos = 0;
        while let Some(i) = self.next(DLINE_FACES, pos, g.num_faces()) {
            pos = i + 1;
            self.cur_face = i;
            let mut maxs = [[0i32; MAX_FACE_SIZE]; MAX_FACE_SIZE];
            let mut mins = [[0i32; MAX_FACE_SIZE]; MAX_FACE_SIZE];
            let edges = g.face_edges(i);
            let n = edges.len();
            let clue = self.clues[i] as i32;
            assert!(n <= MAX_FACE_SIZE);
            if self.face_solved[i] {
                continue;
            }
            if clue < 0 {
                continue;
            }

            for j in 0..n {
                let line1 = self.lines[edges[j] as usize];
                let mut k = j + 1;
                if k >= n {
                    k = 0;
                }
                maxs[j][k] = if line1 == LINE_NO { 0 } else { 1 };
                mins[j][k] = if line1 == LINE_YES { 1 } else { 0 };
                let dline_index = dline_index_from_face(g, i, k);
                let line2 = self.lines[edges[k] as usize];
                k += 1;
                if k >= n {
                    k = 0;
                }

                let mut tmp = 2;
                if line1 == LINE_NO {
                    tmp -= 1;
                }
                if line2 == LINE_NO {
                    tmp -= 1;
                }
                if tmp == 2 && is_atmostone(&self.dlines, dline_index) {
                    tmp = 1;
                }
                maxs[j][k] = tmp;

                let mut tmp = 0;
                if line1 == LINE_YES {
                    tmp += 1;
                }
                if line2 == LINE_YES {
                    tmp += 1;
                }
                if tmp == 0 && is_atleastone(&self.dlines, dline_index) {
                    tmp = 1;
                }
                mins[j][k] = tmp;
            }

            for m in 3..n {
                for j in 0..n {
                    let mut k = j + m;
                    let mut u = j + 1;
                    let mut v = j + 2;
                    if k >= n {
                        k -= n;
                    }
                    if u >= n {
                        u -= n;
                    }
                    if v >= n {
                        v -= n;
                    }
                    maxs[j][k] = (maxs[j][u] + maxs[u][k]).min(maxs[j][v] + maxs[v][k]);
                    mins[j][k] = (mins[j][u] + mins[u][k]).max(mins[j][v] + mins[v][k]);
                }
            }

            for j in 0..n {
                let line_index = edges[j] as usize;
                if self.lines[line_index] != LINE_UNKNOWN {
                    continue;
                }
                let mut k = j + 1;
                if k >= n {
                    k = 0;
                }

                // The fewest lines there can be among the other edges:
                if mins[k][j] > clue {
                    self.status = Status::Mistake;
                    return DIFF_EASY;
                }
                if mins[k][j] == clue {
                    self.set_line(line_index, LINE_NO);
                    diff = diff.min(DIFF_EASY);
                }
                // and the most.
                if maxs[k][j] < clue - 1 {
                    self.status = Status::Mistake;
                    return DIFF_EASY;
                }
                if maxs[k][j] == clue - 1 {
                    self.set_line(line_index, LINE_YES);
                    diff = diff.min(DIFF_EASY);
                }

                // From Tricky, the same for this edge and the next
                // together, which carries deductions along diagonal
                // chains of faces (3-2-...-2-3 on squares).
                if self.diff >= DIFF_TRICKY {
                    if self.lines[edges[k] as usize] != LINE_UNKNOWN {
                        continue;
                    }
                    let dline_index = dline_index_from_face(g, i, k);
                    k += 1;
                    if k >= n {
                        k = 0;
                    }
                    if mins[k][j] > clue - 2 {
                        if self.set_atmostone(dline_index) {
                            diff = diff.min(DIFF_NORMAL);
                        }
                    }
                    if maxs[k][j] < clue {
                        if self.set_atleastone(dline_index) {
                            diff = diff.min(DIFF_NORMAL);
                        }
                    }
                }
            }
        }

        if diff < DIFF_NORMAL {
            self.cur_face = usize::MAX;
            return diff;
        }

        self.cur_face = usize::MAX;
        let mut pos = 0;
        while let Some(i) = self.next(DLINE_DOTS, pos, g.num_dots()) {
            pos = i + 1;
            let edges = g.dot_edges(i);
            let n = edges.len();
            if self.dot_solved[i] {
                continue;
            }
            // (Counted once for the dot, as the C does, though the
            // loop below sets lines at it.)
            let yes = self.dot_yes_count[i] as i32;
            let no = self.dot_no_count[i] as i32;
            let unknown = n as i32 - yes - no;

            for j in 0..n {
                let mut k = j + 1;
                if k >= n {
                    k = 0;
                }
                let dline_index = self.dline_index_from_dot(i, j);
                let line1_index = edges[j] as usize;
                let line2_index = edges[k] as usize;
                let line1 = self.lines[line1_index];
                let line2 = self.lines[line2_index];

                // The pair's flags from the edges,
                if line1 == LINE_NO || line2 == LINE_NO {
                    if self.set_atmostone(dline_index) {
                        diff = diff.min(DIFF_NORMAL);
                    }
                }
                if line1 == LINE_YES || line2 == LINE_YES {
                    if self.set_atleastone(dline_index) {
                        diff = diff.min(DIFF_NORMAL);
                    }
                }
                // and the edges from the flags.
                if is_atmostone(&self.dlines, dline_index) {
                    if line1 == LINE_YES && line2 == LINE_UNKNOWN {
                        self.set_line(line2_index, LINE_NO);
                        diff = diff.min(DIFF_EASY);
                    }
                    if line2 == LINE_YES && line1 == LINE_UNKNOWN {
                        self.set_line(line1_index, LINE_NO);
                        diff = diff.min(DIFF_EASY);
                    }
                }
                if is_atleastone(&self.dlines, dline_index) {
                    if line1 == LINE_NO && line2 == LINE_UNKNOWN {
                        self.set_line(line2_index, LINE_YES);
                        diff = diff.min(DIFF_EASY);
                    }
                    if line2 == LINE_NO && line1 == LINE_UNKNOWN {
                        self.set_line(line1_index, LINE_YES);
                        diff = diff.min(DIFF_EASY);
                    }
                }
                // The rest is for two unknown edges.
                if line1 != LINE_UNKNOWN || line2 != LINE_UNKNOWN {
                    continue;
                }

                if yes == 0 && unknown == 2 {
                    // The two are the same as each other.
                    if is_atmostone(&self.dlines, dline_index) {
                        self.set_line(line1_index, LINE_NO);
                        self.set_line(line2_index, LINE_NO);
                        diff = diff.min(DIFF_EASY);
                    }
                    if is_atleastone(&self.dlines, dline_index) {
                        self.set_line(line1_index, LINE_YES);
                        self.set_line(line2_index, LINE_YES);
                        diff = diff.min(DIFF_EASY);
                    }
                }
                if yes == 1 {
                    if self.set_atmostone(dline_index) {
                        diff = diff.min(DIFF_NORMAL);
                    }
                    if unknown == 2 {
                        if self.set_atleastone(dline_index) {
                            diff = diff.min(DIFF_NORMAL);
                        }
                    }
                }

                if self.diff >= DIFF_TRICKY {
                    // A pair with at least one line leaves at most one
                    // for every pair that shares no edge with it.
                    if is_atleastone(&self.dlines, dline_index) {
                        for opp in 0..n {
                            if opp == j || opp == j + 1 || opp + 1 == j {
                                continue;
                            }
                            if j == 0 && opp == n - 1 {
                                continue;
                            }
                            if j == n - 1 && opp == 0 {
                                continue;
                            }
                            let opp_dline_index = self.dline_index_from_dot(i, opp);
                            if self.set_atmostone(opp_dline_index) {
                                diff = diff.min(DIFF_NORMAL);
                            }
                        }
                        if yes == 0 && is_atmostone(&self.dlines, dline_index) {
                            // Exactly one line in this pair, and none
                            // elsewhere at the dot yet.
                            if unknown == 3 {
                                for opp in 0..n {
                                    if opp == j || opp == k {
                                        continue;
                                    }
                                    let opp_index = edges[opp] as usize;
                                    if self.lines[opp_index] == LINE_UNKNOWN {
                                        self.set_line(opp_index, LINE_YES);
                                        diff = diff.min(DIFF_EASY);
                                    }
                                }
                            } else if unknown == 4 {
                                if self.dline_set_opp_atleastone(i, j) {
                                    diff = diff.min(DIFF_NORMAL);
                                }
                            }
                        }
                    }
                }
            }
        }
        diff
    }

    /// What follows from knowing that edges are the same as each other
    /// or opposite.
    fn linedsf_deductions(&mut self) -> i32 {
        let g = self.g;
        let mut diff = DIFF_MAX;

        let mut pos = 0;
        while let Some(i) = self.next(LINEDSF_FACES, pos, g.num_faces()) {
            pos = i + 1;
            self.cur_face = i;
            if self.face_solved[i] {
                continue;
            }
            let clue = self.clues[i] as i32;
            if clue < 0 {
                continue;
            }

            // Two unknown edges that are the same, where both being
            // lines (or both not) would break the number.
            let n = g.face_order(i) as i32;
            let yes = self.face_yes_count[i] as i32;
            if yes + 1 == clue {
                if self.face_setall_identical(i, LINE_NO) {
                    diff = diff.min(DIFF_EASY);
                }
            }
            let no = self.face_no_count[i] as i32;
            if no + 1 == n - clue {
                if self.face_setall_identical(i, LINE_YES) {
                    diff = diff.min(DIFF_EASY);
                }
            }

            // (The count of lines may have changed. That of edges
            // ruled out may have too, but the C does not look again.)
            let yes = self.face_yes_count[i] as i32;
            let unknown = n - no - yes;

            let diff_tmp = self.parity_deductions(g.face_edges(i), (clue - yes) % 2, unknown);
            diff = diff.min(diff_tmp);
        }

        self.cur_face = usize::MAX;
        let mut pos = 0;
        while let Some(i) = self.next(LINEDSF_DOTS, pos, g.num_dots()) {
            pos = i + 1;
            let edges = g.dot_edges(i);
            let n = edges.len();
            for j in 0..n {
                let dline_index = self.dline_index_from_dot(i, j);
                let line1_index = edges[j] as usize;
                if self.lines[line1_index] != LINE_UNKNOWN {
                    continue;
                }
                let j2 = if j + 1 == n { 0 } else { j + 1 };
                let line2_index = edges[j2] as usize;
                if self.lines[line2_index] != LINE_UNKNOWN {
                    continue;
                }
                let linedsf = self.linedsf.as_mut().expect("Hard");
                let (can1, inv1) = linedsf.canonify_flip(line1_index);
                let (can2, inv2) = linedsf.canonify_flip(line2_index);
                if can1 == can2 && inv1 != inv2 {
                    // Opposites: exactly one is a line.
                    if self.set_atmostone(dline_index) {
                        diff = diff.min(DIFF_NORMAL);
                    }
                    if self.set_atleastone(dline_index) {
                        diff = diff.min(DIFF_NORMAL);
                    }
                    continue;
                }
                // And the other way: exactly one a line, so opposites.
                if is_atmostone(&self.dlines, dline_index) && is_atleastone(&self.dlines, dline_index) {
                    if self.merge_lines(line1_index, line2_index, true) {
                        diff = diff.min(DIFF_HARD);
                    }
                }
            }

            let yes = self.dot_yes_count[i] as i32;
            let no = self.dot_no_count[i] as i32;
            let unknown = n as i32 - yes - no;
            let diff_tmp = self.parity_deductions(edges, yes % 2, unknown);
            diff = diff.min(diff_tmp);
        }

        // An edge that is known settles the first of its class, and
        // the other way about.
        let mut pos = 0;
        while let Some(i) = self.next(LINEDSF_EDGES, pos, g.num_edges()) {
            pos = i + 1;
            let (can, inv) = self.linedsf.as_mut().expect("Hard").canonify_flip(i);
            if can == i {
                continue;
            }
            let s = self.lines[can];
            if s != LINE_UNKNOWN {
                if self.set_line(i, if inv { opp(s) } else { s }) {
                    diff = diff.min(DIFF_EASY);
                }
            } else {
                let s = self.lines[i];
                if s != LINE_UNKNOWN {
                    if self.set_line(can, if inv { opp(s) } else { s }) {
                        diff = diff.min(DIFF_EASY);
                    }
                }
            }
        }

        diff
    }

    /// An unknown edge between two dots already joined by lines would
    /// close a loop: it is not a line, unless that loop is the whole
    /// answer.
    fn loop_deductions(&mut self) -> i32 {
        let g = self.g;
        let (mut clues, mut satclues, mut sm1clues) = (0, 0, 0);
        let mut progress = false;

        // The lines join their dots. (The C goes over all the edges
        // for this and counts the lines as it goes; here the count is
        // kept, and so is a list of the lines not yet joined up.)
        let edgecount;
        if self.plain {
            let mut count = 0;
            for i in 0..g.num_edges() {
                if self.lines[i] == LINE_YES {
                    self.merge_dots(i);
                    count += 1;
                }
            }
            edgecount = count;
            self.new_yes.clear();
        } else {
            let new_yes = core::mem::take(&mut self.new_yes);
            for &i in &new_yes {
                if self.lines[i as usize] == LINE_YES {
                    self.merge_dots(i as usize);
                }
            }
            edgecount = self.edgecount;
        }
        debug_assert!(edgecount == self.edgecount);

        // The numbers, those that have all their lines, and those that
        // have all but one.
        for i in 0..g.num_faces() {
            let c = self.clues[i] as i32;
            if c >= 0 {
                let o = self.face_yes_count[i] as i32;
                if o == c {
                    satclues += 1;
                } else if o == c - 1 {
                    sm1clues += 1;
                }
                clues += 1;
            }
        }

        debug_assert!(self.status == Status::Incomplete);
        self.cur_face = usize::MAX;
        if clues - satclues <= 1 {
            self.mark_unsatisfied();
        }

        // Solved, if every number is right and the shortest path there
        // is has every line in it. (Only then is the shortest path
        // looked for.)
        if satclues == clues {
            let mut shortest_chainlen = g.num_dots() as i32;
            for i in 0..g.num_dots() {
                let dots_connected = self.looplen[self.dotdsf.canonify(i)];
                if dots_connected > 1 {
                    shortest_chainlen = shortest_chainlen.min(dots_connected);
                }
            }
            if shortest_chainlen == edgecount {
                self.status = Status::Solved;
                return DIFF_EASY;
            }
        }

        // The unknown edges whose two dots are joined already. (The C
        // tries every edge; an edge that passes has a line at each
        // end, and only those are tried here.)
        let mut pos = 0;
        loop {
            let i = if self.plain {
                if pos >= g.num_edges() {
                    break;
                }
                pos
            } else {
                match self.closable.take_next(pos, g.num_edges()) {
                    Some(i) => i,
                    None => break,
                }
            };
            pos = i + 1;
            if self.lines[i] != LINE_UNKNOWN {
                continue;
            }
            if !self.plain {
                // (Still one to try another time, if not settled now.)
                self.closable.set(i);
            }
            let e = g.edges[i];
            let eqclass = self.dotdsf.canonify(e.dot1 as usize);
            if eqclass != self.dotdsf.canonify(e.dot2 as usize) {
                continue;
            }

            // A loop, and a bad one until shown otherwise.
            let mut val = LINE_NO;

            // If it would take in every line there is, it is the
            // answer provided every number is then right: all have
            // their lines already but the ones beside this edge, which
            // are one short.
            if self.looplen[eqclass] == edgecount + 1 {
                self.mark_unsatisfied();
                let mut sm1_nearby = 0;
                for f in [e.face1, e.face2].into_iter().flatten() {
                    let c = self.clues[f as usize] as i32;
                    if c >= 0 && self.face_yes_count[f as usize] as i32 == c - 1 {
                        sm1_nearby += 1;
                    }
                }
                if sm1clues == sm1_nearby && sm1clues + satclues == clues {
                    val = LINE_YES;
                }
            }

            // An answer found this way is an answer, but nothing says
            // it is the only one, or the edge would have been deduced
            // before now. So Solve fills it in, and the generator does
            // not count it as something a player could work out.
            progress = self.set_line(i, val);
            debug_assert!(progress);
            self.closable.clear(i);
            if val == LINE_YES {
                self.status = Status::Ambiguous;
                break;
            }
        }

        if progress {
            DIFF_EASY
        } else {
            DIFF_MAX
        }
    }

    fn mark_unsatisfied(&mut self) {
        for i in 0..self.clues.len() {
            if self.clues[i] >= 0 && self.face_yes_count[i] != self.clues[i] {
                self.used[i] = true;
            }
        }
    }

    /// Runs the deductions until nothing more comes of them.
    fn solve(&mut self) {
        // A deduction that only helps the harder ones gives no reason
        // to run the easier ones again: one earlier in the list than
        // `threshold_index` is passed over if its level is below
        // `threshold_diff`.
        let mut threshold_diff = 0;
        let mut threshold_index = 0;
        let mut i = 0;
        while i < SOLVER_DIFFS.len() {
            if self.status == Status::Mistake {
                return;
            }
            if self.status == Status::Solved || self.status == Status::Ambiguous {
                break;
            }

            if (SOLVER_DIFFS[i] >= threshold_diff || i >= threshold_index) && SOLVER_DIFFS[i] <= self.diff {
                let next_diff = match i {
                    0 => self.trivial_deductions(),
                    1 => self.dline_deductions(),
                    2 => self.linedsf_deductions(),
                    _ => self.loop_deductions(),
                };
                if next_diff != DIFF_MAX {
                    threshold_diff = next_diff;
                    threshold_index = i;
                    i = 0;
                    continue;
                }
            }
            i += 1;
        }

        if self.status == Status::Solved || self.status == Status::Ambiguous {
            for line in &mut self.lines {
                if *line == LINE_UNKNOWN {
                    *line = LINE_NO;
                }
            }
        }
    }
}

/// Whether the solver gets all the way with these numbers at a level.
fn game_has_unique_soln(
    g: &Grid,
    tables: &Tables,
    clues: &[i8],
    lines: &[u8],
    diff: i32,
    plain: bool,
) -> bool {
    let mut solver = Solver::new(g, tables, clues, lines, diff, plain);
    solver.solve();
    assert!(solver.status != Status::Mistake);
    solver.status == Status::Solved
}

// ----------------------------------------------------------------------
// Making a puzzle.

/// A random loop, as the number of its edges round every face.
fn add_full_clues(g: &Grid, rs: &mut RandomState) -> Vec<i8> {
    let board = loopgen::generate_loop(g, rs);
    let colour = |f: Option<u32>| f.map_or(FACE_BLACK, |f| board[f as usize]);
    let mut clues = vec![0i8; g.num_faces()];
    for e in &g.edges {
        let (c1, c2) = (colour(e.face1), colour(e.face2));
        assert!(c1 != FACE_GREY && c2 != FACE_GREY);
        if c1 != c2 {
            if let Some(f) = e.face1 {
                clues[f as usize] += 1;
            }
            if let Some(f) = e.face2 {
                clues[f as usize] += 1;
            }
        }
    }
    clues
}

/// Takes numbers away, in a random order, wherever the puzzle can
/// still be solved without.
///
/// The C runs its solver for every number. A number that never mattered
/// the last time the solver got to the end can go without asking: the
/// solver would do just the same again. (`plain` is the C's way, to
/// check that against.)
fn remove_clues(
    g: &Grid,
    tables: &Tables,
    clues: &mut [i8],
    lines: &[u8],
    rs: &mut RandomState,
    diff: i32,
    plain: bool,
) {
    let mut face_list: Vec<i32> = (0..g.num_faces() as i32).collect();
    rs.shuffle(&mut face_list);
    let mut used: Option<Vec<bool>> = None;
    for &f in &face_list {
        let f = f as usize;
        let saved = clues[f];
        clues[f] = -1;
        if let Some(used) = &used {
            if !used[f] {
                continue;
            }
        }
        let mut solver = Solver::new(g, tables, clues, lines, diff, plain);
        solver.solve();
        assert!(solver.status != Status::Mistake);
        if solver.status == Status::Solved {
            if !plain {
                used = Some(core::mem::take(&mut solver.used));
            }
        } else {
            clues[f] = saved;
        }
    }
}

/// The numbers as a description: a digit (or a capital, from ten) for a
/// number, and a small letter for a run of faces without.
fn state_to_text(clues: &[i8]) -> String {
    let mut description = String::with_capacity(clues.len());
    let mut empty_count = 0u8;
    for &c in clues {
        if c < 0 {
            if empty_count > 25 {
                description.push((empty_count + b'a' - 1) as char);
                empty_count = 0;
            }
            empty_count += 1;
        } else {
            if empty_count != 0 {
                description.push((empty_count + b'a' - 1) as char);
                empty_count = 0;
            }
            description.push(clue_char(c) as char);
        }
    }
    if empty_count != 0 {
        description.push((empty_count + b'a' - 1) as char);
    }
    description
}

/// Splits a description into the grid's part (before an underscore),
/// if it has one, and the numbers.
fn extract_grid_desc(desc: &[u8]) -> (Option<&[u8]>, &[u8]) {
    match desc.iter().position(|&c| c == GRID_DESC_SEP) {
        Some(sep) => (Some(&desc[..sep]), &desc[sep + 1..]),
        None => (None, desc),
    }
}

fn generate(params: &Params, rs: &mut RandomState, plain: bool) -> String {
    let kind = GRIDS[params.kind as usize].kind;
    let grid_desc = grid::new_desc(kind, params.w, params.h, rs);
    let g = make_grid(params, grid_desc.as_deref());
    let tables = Tables::new(&g);
    let lines = vec![LINE_UNKNOWN; g.num_edges()];

    let clues = loop {
        // A random loop with every number given, until the solver can
        // do that. (This can go on for ever on a very small grid.)
        let mut clues = loop {
            let clues = add_full_clues(&g, rs);
            if game_has_unique_soln(&g, &tables, &clues, &lines, params.diff, plain) {
                break clues;
            }
        };
        remove_clues(&g, &tables, &mut clues, &lines, rs, params.diff, plain);
        // Not wanted if it turned out too easy.
        if params.diff > 0 && game_has_unique_soln(&g, &tables, &clues, &lines, params.diff - 1, plain) {
            continue;
        }
        break clues;
    };

    let game_desc = state_to_text(&clues);
    match grid_desc {
        Some(grid_desc) => {
            let mut ret = String::from_utf8_lossy(&grid_desc).into_owned();
            ret.push(GRID_DESC_SEP as char);
            ret.push_str(&game_desc);
            ret
        }
        None => game_desc,
    }
}

fn new_game(params: &Params, desc: &[u8]) -> State {
    let (grid_desc, desc) = extract_grid_desc(desc);
    let g = make_grid(params, grid_desc);
    let (num_faces, num_edges) = (g.num_faces(), g.num_edges());

    let mut clues = vec![0i8; num_faces];
    let mut empties_to_make = 0;
    let mut dp = desc.iter();
    for clue in &mut clues {
        if empties_to_make > 0 {
            empties_to_make -= 1;
            *clue = -1;
            continue;
        }
        let c = *dp.next().expect("a description as long as the grid");
        if c.is_ascii_digit() {
            *clue = (c - b'0') as i8;
        } else if c.is_ascii_uppercase() {
            *clue = (c - b'A' + 10) as i8;
        } else {
            let n = c as i32 - b'a' as i32 + 1;
            assert!(n > 0);
            *clue = -1;
            empties_to_make = n - 1;
        }
    }

    State {
        grid: Rc::new(g),
        clues: clues.into(),
        lines: vec![LINE_UNKNOWN; num_edges],
        line_errors: vec![false; num_edges],
        exactly_one_loop: false,
        solved: false,
        cheated: false,
        grid_type: params.kind,
    }
}

/// How many of the edges at a dot are in a state.
fn dot_order(state: &State, dot: usize, line_type: u8) -> i32 {
    state.grid.dot_edges(dot).iter().filter(|&&e| state.lines[e as usize] == line_type).count() as i32
}

/// How many of the edges round a face are in a state.
fn face_order(state: &State, face: usize, line_type: u8) -> i32 {
    state.grid.face_edges(face).iter().filter(|&&e| state.lines[e as usize] == line_type).count() as i32
}

const COMP_NONE: u8 = 0;
const COMP_LOOP: u8 = 1;
const COMP_PATH: u8 = 2;
const COMP_SILLY: u8 = 3;
const COMP_EMPTY: u8 = 4;

/// Marks the lines that are mistakes, and says whether the puzzle is
/// solved.
///
/// Loops are what is wanted here, so not every loop is a mistake. A dot
/// with three lines, or with one line and no edge left for another, is
/// one, and so are its lines; the pieces such dots are in are then left
/// out of account. Every other piece is a loop or a path. The paths
/// count together as one piece, since a player builds the loop from
/// many; then if there is a loop and anything besides, all but the
/// largest piece is marked.
fn check_completion(state: &mut State) -> bool {
    let g = Rc::clone(&state.grid);
    let (num_dots, num_edges) = (g.num_dots(), g.num_edges());

    state.line_errors.iter_mut().for_each(|e| *e = false);

    let mut dsf = Dsf::new(num_dots);
    for i in 0..num_edges {
        if state.lines[i] == LINE_YES {
            let e = g.edges[i];
            dsf.merge(e.dot1 as usize, e.dot2 as usize);
        }
    }

    let mut component_state: Vec<u8> =
        (0..num_dots).map(|i| if dsf.canonify(i) == i { COMP_LOOP } else { COMP_NONE }).collect();

    for i in 0..num_dots {
        let comp = dsf.canonify(i);
        let yes = dot_order(state, i, LINE_YES);
        let unknown = dot_order(state, i, LINE_UNKNOWN);
        if (yes == 1 && unknown == 0) || yes >= 3 {
            for &e in g.dot_edges(i) {
                if state.lines[e as usize] == LINE_YES {
                    state.line_errors[e as usize] = true;
                }
            }
            component_state[comp] = COMP_SILLY;
        } else if yes == 0 {
            // A dot on its own is no piece at all.
            component_state[comp] = COMP_EMPTY;
        } else if yes == 1 {
            // An end: the piece is a path, if nothing worse.
            if component_state[comp] != COMP_SILLY {
                component_state[comp] = COMP_PATH;
            }
        }
    }

    // (Among loops of the same size the first in the grid's order of
    // dots is the largest, which at least stays the same all game.)
    let (mut nsilly, mut nloop, mut npath) = (0, 0, 0);
    let mut total_pathsize = 0i32;
    let (mut largest_comp, mut largest_size) = (-1i32, -1i32);
    for i in 0..num_dots {
        if component_state[i] == COMP_SILLY {
            nsilly += 1;
        } else if component_state[i] == COMP_PATH {
            total_pathsize += dsf.size(i) as i32;
            npath = 1;
        } else if component_state[i] == COMP_LOOP {
            nloop += 1;
            let this_size = dsf.size(i) as i32;
            if this_size > largest_size {
                largest_comp = i as i32;
                largest_size = this_size;
            }
        }
    }
    if largest_size < total_pathsize {
        // The paths are.
        largest_comp = -1;
    }

    if nloop > 0 && nloop + npath > 1 {
        for i in 0..num_edges {
            if state.lines[i] == LINE_YES {
                let comp = dsf.canonify(g.edges[i].dot1 as usize);
                if (component_state[comp] == COMP_PATH && largest_comp != -1)
                    || (component_state[comp] == COMP_LOOP && comp as i32 != largest_comp)
                {
                    state.line_errors[i] = true;
                }
            }
        }
    }

    if nloop == 1 && npath == 0 && nsilly == 0 {
        // One loop and nothing else: solved if the numbers say so. And
        // whether or not, the numbers are now drawn as if every edge
        // not a line had been ruled out.
        state.exactly_one_loop = true;
        (0..g.num_faces()).all(|i| {
            let c = state.clues[i] as i32;
            c < 0 || face_order(state, i, LINE_YES) == c
        })
    } else {
        state.exactly_one_loop = false;
        false
    }
}

/// Every line and every edge ruled out, as a move.
fn encode_solve_move(lines: &[u8]) -> String {
    let mut ret = String::from("S");
    for (i, &line) in lines.iter().enumerate() {
        match line {
            LINE_YES => {
                let _ = write!(ret, "{i}y");
            }
            LINE_NO => {
                let _ = write!(ret, "{i}n");
            }
            _ => {}
        }
    }
    ret
}

// ----------------------------------------------------------------------
// The interface.

const AF_OFF: i32 = 0;
const AF_FIXED: i32 = 1;
const AF_ADAPTIVE: i32 = 2;

pub struct Ui {
    /// The cursor, in grid coordinates.
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    /// Whether edges ruled out are drawn faintly, or not at all.
    draw_faint_lines: bool,
    /// Whether a click on an edge also sets the edges that must be the
    /// same as it, because only one edge goes on from a dot: never, as
    /// the grid alone has it, or counting edges the player has ruled
    /// out as not there.
    autofollow: i32,
}

pub struct DrawState {
    started: bool,
    tilesize: i32,
    flashing: bool,
    /// Where each face's number goes, once worked out.
    textx: Vec<i32>,
    texty: Vec<i32>,
    lines: Vec<u8>,
    clue_error: Vec<bool>,
    clue_satisfied: Vec<bool>,
    cur_visible: bool,
    cur_bl_x: i32,
    cur_bl_y: i32,
    cur_bl: Option<Blitter>,
    cur_edge: Option<usize>,
}

const CUR_HSZ: i32 = 1;
const CUR_SZ: i32 = 3;

impl DrawState {
    fn blitter_hsz(&self) -> i32 {
        self.tilesize / 8 + 1
    }

    fn blitter_sz(&self) -> i32 {
        2 * self.blitter_hsz() + 1
    }

    fn grid_to_screen(&self, g: &Grid, grid_x: i32, grid_y: i32) -> (i32, i32) {
        let x = (grid_x - g.lowest_x) * self.tilesize / g.tilesize;
        let y = (grid_y - g.lowest_y) * self.tilesize / g.tilesize;
        (x + border(self.tilesize), y + border(self.tilesize))
    }

    /// Where to write a face's number.
    fn face_text_pos(&mut self, g: &Grid, face: usize) -> (i32, i32) {
        if self.textx[face] < 0 {
            let (ix, iy) = g.incentre(face);
            let (x, y) = self.grid_to_screen(g, ix, iy);
            self.textx[face] = x;
            self.texty[face] = y;
        }
        (self.textx[face], self.texty[face])
    }

    fn face_text_bbox(&mut self, g: &Grid, face: usize) -> (i32, i32, i32, i32) {
        let (xx, yy) = self.face_text_pos(g, face);
        (
            xx - self.tilesize * 5 / 4 - 1,
            yy - self.tilesize / 4 - 3,
            self.tilesize * 5 / 2 + 2,
            self.tilesize / 2 + 5,
        )
    }

    fn edge_bbox(&self, g: &Grid, e: usize) -> (i32, i32, i32, i32) {
        let e = g.edges[e];
        let (x1, y1) = g.dot_xy(e.dot1 as usize);
        let (x2, y2) = g.dot_xy(e.dot2 as usize);
        let (x1, y1) = self.grid_to_screen(g, x1, y1);
        let (x2, y2) = self.grid_to_screen(g, x2, y2);
        // (Room for the dots and the thickness of the line.)
        let margin = (self.tilesize + 15) / 16;
        let (xmin, xmax) = (x1.min(x2) - margin, x1.max(x2) + margin);
        let (ymin, ymax) = (y1.min(y2) - margin, y1.max(y2) + margin);
        (xmin, ymin, xmax - xmin + 1, ymax - ymin + 1)
    }

    fn dot_bbox(&self, g: &Grid, d: usize) -> (i32, i32, i32, i32) {
        let (x, y) = g.dot_xy(d);
        let (x1, y1) = self.grid_to_screen(g, x, y);
        let margin = (self.tilesize * 5 + 63) / 64;
        (x1 - margin, y1 - margin, 2 * margin + 1, 2 * margin + 1)
    }
}

/// The colours lines are drawn in, in the order they are drawn.
const LINE_REDRAW_PHASES: [i32; 5] = [COL_FAINT, COL_LINEUNKNOWN, COL_FOREGROUND, COL_HIGHLIGHT, COL_MISTAKE];

fn boxes_intersect(a: (i32, i32, i32, i32), b: (i32, i32, i32, i32)) -> bool {
    let ((x0, y0, w0, h0), (x1, y1, w1, h1)) = (a, b);
    x0 < x1 + w1 && x1 < x0 + w0 && y0 < y1 + h1 && y1 < y0 + h0
}

fn redraw_clue(dr: &mut Drawing, ds: &mut DrawState, state: &State, i: usize) {
    let (x, y) = ds.face_text_pos(&state.grid, i);
    let colour = if ds.clue_error[i] {
        COL_MISTAKE
    } else if ds.clue_satisfied[i] {
        COL_SATISFIED
    } else {
        COL_FOREGROUND
    };
    dr.text(
        x,
        y,
        ffi::FONT_VARIABLE,
        ds.tilesize / 2,
        ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
        colour,
        &format!("{}", state.clues[i]),
    );
}

fn redraw_line(dr: &mut Drawing, ds: &DrawState, ui: &Ui, state: &State, i: usize, phase: usize) {
    let g = &state.grid;
    let line_colour = if state.line_errors[i] {
        COL_MISTAKE
    } else if state.lines[i] == LINE_UNKNOWN {
        COL_LINEUNKNOWN
    } else if state.lines[i] == LINE_NO {
        COL_FAINT
    } else if ds.flashing {
        COL_HIGHLIGHT
    } else {
        COL_FOREGROUND
    };
    if line_colour != LINE_REDRAW_PHASES[phase] {
        return;
    }

    let e = g.edges[i];
    let (x1, y1) = g.dot_xy(e.dot1 as usize);
    let (x2, y2) = g.dot_xy(e.dot2 as usize);
    let (x1, y1) = ds.grid_to_screen(g, x1, y1);
    let (x2, y2) = ds.grid_to_screen(g, x2, y2);
    let ends = (x1 as f32 + 0.5, y1 as f32 + 0.5, x2 as f32 + 0.5, y2 as f32 + 0.5);

    if line_colour == COL_FAINT {
        if ui.draw_faint_lines {
            dr.thick_line((ds.tilesize as f64 / 24.0) as f32, ends.0, ends.1, ends.2, ends.3, line_colour);
        }
    } else {
        dr.thick_line((ds.tilesize * 3) as f32 / 32.0, ends.0, ends.1, ends.2, ends.3, line_colour);
    }
}

fn redraw_dot(dr: &mut Drawing, ds: &DrawState, state: &State, i: usize) {
    let (x, y) = state.grid.dot_xy(i);
    let (x, y) = ds.grid_to_screen(&state.grid, x, y);
    // (The C works out a colour for a dot of the edge under the cursor
    // and then does not use it.)
    dr.circle(x, y, (ds.tilesize as f64 * 2.5 / 32.0) as i32, COL_FOREGROUND, COL_FOREGROUND);
}

/// Draws everything that touches a rectangle, having cleared it.
/// Drawing a line over itself would thicken its soft edge, so nothing
/// is ever redrawn piecemeal.
fn redraw_in_rect(dr: &mut Drawing, ds: &mut DrawState, ui: &Ui, state: &State, rect: (i32, i32, i32, i32)) {
    let g = Rc::clone(&state.grid);
    let (x, y, w, h) = rect;

    dr.clip(x, y, w, h);
    dr.rect(x, y, w, h, COL_BACKGROUND);

    for i in 0..g.num_faces() {
        if state.clues[i] >= 0 {
            let bbox = ds.face_text_bbox(&g, i);
            if boxes_intersect(rect, bbox) {
                redraw_clue(dr, ds, state, i);
            }
        }
    }
    for phase in 0..LINE_REDRAW_PHASES.len() {
        for i in 0..g.num_edges() {
            if boxes_intersect(rect, ds.edge_bbox(&g, i)) {
                redraw_line(dr, ds, ui, state, i, phase);
            }
        }
    }
    for i in 0..g.num_dots() {
        if boxes_intersect(rect, ds.dot_bbox(&g, i)) {
            redraw_dot(dr, ds, state, i);
        }
    }

    dr.unclip();
    dr.update(x, y, w, h);
}

/// More than this many faces or edges changed, and everything is
/// redrawn.
const REDRAW_OBJECTS_LIMIT: usize = 16;

extern "C" {
    fn getenv(name: *const c_char) -> *const c_char;
}

/// Preferences as they used to be given, in the environment.
fn legacy_prefs_override(ui: &mut Ui) {
    let draw_faint_lines = unsafe { ffi::getenv_bool(c"LOOPY_FAINT_LINES".as_ptr(), -1) };
    if draw_faint_lines != -1 {
        ui.draw_faint_lines = draw_faint_lines != 0;
    }
    let env = unsafe { getenv(c"LOOPY_AUTOFOLLOW".as_ptr()) };
    if !env.is_null() {
        match unsafe { CStr::from_ptr(env) }.to_bytes() {
            b"off" => ui.autofollow = AF_OFF,
            b"fixed" => ui.autofollow = AF_FIXED,
            b"adaptive" => ui.autofollow = AF_ADAPTIVE,
            _ => {}
        }
    }
}

pub struct Loopy;

impl Game for Loopy {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Loopy";
    const WINHELP_TOPIC: &'static CStr = c"games.loopy";
    const HTMLHELP_TOPIC: &'static CStr = c"loopy";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const HAS_PREFS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_PRESET_MENU: bool = true;

    fn default_params() -> Params {
        Params { w: 7, h: 7, diff: DIFF_EASY, kind: 0 }
    }

    fn fetch_preset(_i: i32) -> Option<(String, Params)> {
        None
    }

    fn preset_menu() -> Vec<PresetEntry<Params>> {
        let mut top: Vec<_> = PRESETS_TOP.iter().map(preset_entry).collect();
        top.push(PresetEntry::Submenu(
            String::from("More..."),
            PRESETS_MORE.iter().map(preset_entry).collect(),
        ));
        top
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;
        params.w = atoi(p);
        params.h = params.w;
        params.diff = DIFF_EASY;
        p = &p[digits(p)..];
        if p.first() == Some(&b'x') {
            p = &p[1..];
            params.h = atoi(p);
            p = &p[digits(p)..];
        }
        if p.first() == Some(&b't') {
            p = &p[1..];
            params.kind = atoi(p);
            p = &p[digits(p)..];
        }
        if p.first() == Some(&b'd') {
            if let Some(i) = p.get(1).and_then(|c| DIFFCHARS.iter().position(|d| d == c)) {
                params.diff = i as i32;
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}t{}", params.w, params.h, params.kind);
        if full {
            ret.push('d');
            ret.push(DIFFCHARS[params.diff as usize] as char);
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Grid type",
                kw: None,
                names: GRID_CONFIGS,
                kws: None,
                selected: params.kind,
            },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Normal:Tricky:Hard",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), kind: cfg.choice(2), diff: cfg.choice(3) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.kind < 0 || params.kind as usize >= GRIDS.len() {
            return Some(c"Illegal grid type");
        }
        let limits = &GRIDS[params.kind as usize];
        if params.w < limits.amin || params.h < limits.amin {
            return Some(match limits.amin {
                1 => c"Width and height for this grid type must both be at least 1",
                2 => c"Width and height for this grid type must both be at least 2",
                3 => c"Width and height for this grid type must both be at least 3",
                _ => c"Width and height for this grid type must both be at least 6",
            });
        }
        if params.w < limits.omin && params.h < limits.omin {
            return Some(match limits.omin {
                2 => c"At least one of width and height for this grid type must be at least 2",
                3 => c"At least one of width and height for this grid type must be at least 3",
                4 => c"At least one of width and height for this grid type must be at least 4",
                _ => c"At least one of width and height for this grid type must be at least 6",
            });
        }
        if let Some(err) = grid::validate_params(limits.kind, params.w, params.h) {
            return Some(err);
        }
        assert!(params.diff < DIFF_MAX);
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let desc = generate(params, rs, false);
        debug_assert!(Self::validate_desc(params, desc.as_bytes()).is_none());
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let kind = GRIDS[params.kind as usize].kind;
        let (grid_desc, desc) = extract_grid_desc(desc);
        if let Some(err) = grid::validate_desc(kind, params.w, params.h, grid_desc) {
            return Some(err);
        }

        // (All that is wanted of the grid is how many faces it has.)
        let num_faces = make_grid(params, grid_desc).num_faces() as i64;

        let mut count = 0i64;
        for &c in desc {
            if c.is_ascii_digit() || c.is_ascii_uppercase() {
                count += 1;
            } else if (b'a'..0x80).contains(&c) {
                // (Anything from `a` up, as the C has it, and so the
                // few characters after `z` too.)
                count += (c - b'a') as i64 + 1;
            } else {
                return Some(c"Unknown character in description");
            }
        }

        match count.cmp(&num_faces) {
            core::cmp::Ordering::Less => Some(c"Description too short for board size"),
            core::cmp::Ordering::Greater => Some(c"Description too long for board size"),
            core::cmp::Ordering::Equal => None,
        }
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        new_game(params, desc)
    }

    fn solve(state: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        // Whatever the solver gets to is the answer given: all of it,
        // one of several, or as far as it could go.
        let tables = Tables::new(&state.grid);
        let mut solver = Solver::new(&state.grid, &tables, &state.clues, &state.lines, DIFF_MAX, false);
        solver.solve();
        Ok(encode_solve_move(&solver.lines))
    }

    fn can_format_as_text_now(params: &Params) -> bool {
        params.kind == 0
    }

    fn text_format(state: &State) -> String {
        let g = &state.grid;
        assert!(state.grid_type == 0);

        // The size of a square: its first and third corners are
        // opposite.
        let first = g.face_dots(0);
        assert!(first.len() == 4);
        let cell_size = (g.dot_xy(first[0] as usize).0 - g.dot_xy(first[2] as usize).0).abs();

        let w = (g.highest_x - g.lowest_x) / cell_size;
        let h = (g.highest_y - g.lowest_y) / cell_size;

        let big_w = (2 * w + 2) as usize;
        let big_h = (2 * h + 1) as usize;
        let mut ret = vec![b' '; big_w * big_h];
        for y in 0..big_h {
            ret[y * big_w + big_w - 1] = b'\n';
        }
        // A dot's place in squares, and so (the two ends of an edge or
        // two opposite corners added up) the middle of a thing in
        // characters.
        let cell = |d: u32| {
            let (x, y) = g.dot_xy(d as usize);
            (((x - g.lowest_x) / cell_size) as usize, ((y - g.lowest_y) / cell_size) as usize)
        };

        for (i, e) in g.edges.iter().enumerate() {
            let ((x1, y1), (x2, y2)) = (cell(e.dot1), cell(e.dot2));
            let (x, y) = (x1 + x2, y1 + y2);
            match state.lines[i] {
                LINE_YES => ret[y * big_w + x] = if y1 == y2 { b'-' } else { b'|' },
                LINE_NO => ret[y * big_w + x] = b'x',
                _ => {}
            }
        }

        for i in 0..g.num_faces() {
            let dots = g.face_dots(i);
            assert!(dots.len() == 4);
            let ((x1, y1), (x2, y2)) = (cell(dots[0]), cell(dots[2]));
            ret[(y1 + y2) * big_w + x1 + x2] = clue_char(state.clues[i]);
        }
        String::from_utf8(ret).expect("plain characters")
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Boolean {
                name: c"Draw excluded grid lines faintly",
                kw: Some(c"draw-faint-lines"),
                value: ui.draw_faint_lines,
            },
            ConfigItem::Choices {
                name: c"Auto-follow unique paths of edges",
                kw: Some(c"auto-follow"),
                names: c":No:Based on grid only:Based on grid and game state",
                kws: Some(c":off:fixed:adaptive"),
                selected: ui.autofollow,
            },
        ]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.draw_faint_lines = cfg.boolean(PREF_DRAW_FAINT_LINES);
        ui.autofollow = cfg.choice(PREF_AUTO_FOLLOW);
    }

    fn new_ui(state: Option<&State>) -> Ui {
        let (cur_x, cur_y) = state.map_or((0, 0), |state| {
            let g = &state.grid;
            ((g.lowest_x + g.highest_x) / 2, (g.lowest_y + g.highest_y) / 2)
        });
        let mut ui = Ui { cur_x, cur_y, cur_visible: false, draw_faint_lines: true, autofollow: AF_OFF };
        legacy_prefs_override(&mut ui);
        ui
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.solved && !new.cheated && old.is_some_and(|old| !old.solved)
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let g = &state.grid;
        let (i, button_char);

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let (dx, dy) = match button {
                ffi::CURSOR_UP => (0, -1),
                ffi::CURSOR_DOWN => (0, 1),
                ffi::CURSOR_RIGHT => (1, 0),
                _ => (-1, 0),
            };

            // The cursor goes on that way until some other edge is the
            // nearest, or stays where it is if it would leave the grid
            // first.
            let e = g.nearest_edge(ui.cur_x, ui.cur_y);
            let mut newe = e;
            let (mut x, mut y) = (ui.cur_x, ui.cur_y);
            let mut hit_edge = false;
            while newe == e || newe.is_none() {
                x += dx;
                y += dy;
                if x < g.lowest_x || x > g.highest_x || y < g.lowest_y || y > g.highest_y {
                    hit_edge = true;
                    break;
                }
                newe = g.nearest_edge(x, y);
            }
            if !hit_edge {
                ui.cur_x = x;
                ui.cur_y = y;
            }
            ui.cur_visible = true;
            return Move::UiUpdate;
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            let Some(e) = g.nearest_edge(ui.cur_x, ui.cur_y) else { return Move::Unused };
            i = e;
            let old_state = state.lines[i];
            button_char = if old_state != LINE_UNKNOWN {
                'u'
            } else if button == ffi::CURSOR_SELECT2 {
                'n'
            } else {
                'y'
            };
        } else {
            let button = button & !ffi::MOD_MASK;
            let ds = ds.expect("a drawing state for the mouse");

            // From the screen to the grid.
            let x = (x - border(ds.tilesize)) * g.tilesize / ds.tilesize + g.lowest_x;
            let y = (y - border(ds.tilesize)) * g.tilesize / ds.tilesize + g.lowest_y;

            let Some(e) = g.nearest_edge(x, y) else { return Move::Unused };
            i = e;
            let old_state = state.lines[i];

            // (The app is built as for a stylus: the one button goes
            // round all three states.)
            button_char = match button {
                ffi::LEFT_BUTTON => match old_state {
                    LINE_UNKNOWN => 'y',
                    LINE_YES => 'n',
                    _ => 'u',
                },
                ffi::MIDDLE_BUTTON => 'u',
                ffi::RIGHT_BUTTON => match old_state {
                    LINE_UNKNOWN => 'n',
                    LINE_NO => 'y',
                    _ => 'u',
                },
                _ => return Move::Unused,
            };
        }

        let mut movebuf = format!("{i}{button_char}");

        if ui.autofollow != AF_OFF {
            let e = g.edges[i];
            'autofollow: for start in [e.dot1, e.dot2] {
                let mut dot = start;
                let mut e_this = i;
                loop {
                    let mut n_found = 0;
                    let mut e_next = 0;
                    for &cand in g.dot_edges(dot as usize) {
                        let cand = cand as usize;
                        if cand != e_this
                            && (ui.autofollow == AF_FIXED
                                || state.lines[i] == LINE_NO
                                || state.lines[cand] != LINE_NO)
                        {
                            e_next = cand;
                            n_found += 1;
                        }
                    }
                    if n_found != 1 || state.lines[e_next] != state.lines[i] {
                        break;
                    }
                    if e_next == i {
                        // All the way round a loop and back: the other
                        // direction would only find the same edges.
                        break 'autofollow;
                    }
                    let next = g.edges[e_next];
                    dot = if next.dot1 != dot { next.dot1 } else { next.dot2 };
                    e_this = e_next;
                    let _ = write!(movebuf, "{e_this}{button_char}");
                }
            }
        }

        Move::Make(movebuf)
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut newstate = state.clone();
        let mut mv = mv;

        if mv.first() == Some(&b'S') {
            mv = &mv[1..];
            newstate.cheated = true;
        }

        while !mv.is_empty() {
            let i = atoi(mv);
            if i < 0 || i as usize >= newstate.lines.len() {
                return None;
            }
            mv = &mv[digits(mv)..];
            newstate.lines[i as usize] = match mv.first() {
                Some(b'y') => LINE_YES,
                Some(b'n') => LINE_NO,
                Some(b'u') => LINE_UNKNOWN,
                _ => return None,
            };
            mv = &mv[1..];
        }

        if check_completion(&mut newstate) {
            newstate.solved = true;
        }
        Some(newstate)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let (g_tilesize, grid_width, grid_height) =
            grid::compute_size(GRIDS[params.kind as usize].kind, params.w, params.h);
        // (Multiplied first, to lose less in the division.)
        let rendered_width = grid_width * tilesize / g_tilesize;
        let rendered_height = grid_height * tilesize / g_tilesize;
        (rendered_width + 2 * border(tilesize) + 1, rendered_height + 2 * border(tilesize) + 1)
    }

    fn set_size(dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
        assert!(ds.cur_bl.is_none());
        ds.cur_bl = Some(dr.blitter_new(ds.blitter_sz(), ds.blitter_sz()));
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let background = fe.default_colour();
        let mut set = |colour: i32, rgb: [f32; 3]| {
            ret[colour as usize * 3..colour as usize * 3 + 3].copy_from_slice(&rgb);
        };
        set(COL_BACKGROUND, background);
        set(COL_FOREGROUND, [0.0, 0.0, 0.0]);
        // A yellow a little darker than the background,
        set(COL_LINEUNKNOWN, [background[0] * 0.9, background[1] * 0.9, 0.0]);
        set(COL_HIGHLIGHT, [1.0, 1.0, 1.0]);
        set(COL_MISTAKE, [1.0, 0.0, 0.0]);
        set(COL_CURSOR, [0.5, 0.5, 1.0]);
        set(COL_SATISFIED, [0.0, 0.0, 0.0]);
        // and a grey that is.
        set(COL_FAINT, [background[0] * 0.9, background[1] * 0.9, background[2] * 0.9]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let (num_faces, num_edges) = (state.grid.num_faces(), state.grid.num_edges());
        DrawState {
            started: false,
            tilesize: 0,
            flashing: false,
            textx: vec![-1; num_faces],
            texty: vec![-1; num_faces],
            lines: vec![LINE_UNKNOWN; num_edges],
            clue_error: vec![false; num_faces],
            clue_satisfied: vec![false; num_faces],
            cur_visible: false,
            cur_bl_x: 0,
            cur_bl_y: 0,
            cur_bl: None,
            cur_edge: None,
        }
    }

    fn free_drawstate(dr: &mut Drawing, ds: DrawState) {
        if let Some(bl) = ds.cur_bl {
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
        let g = Rc::clone(&state.grid);
        let border = border(ds.tilesize);
        let mut redraw_everything = false;
        let mut edges: Vec<usize> = Vec::new();
        let mut faces: Vec<usize> = Vec::new();

        if ds.cur_visible {
            let bl = ds.cur_bl.as_ref().expect("a blitter");
            dr.blitter_load(bl, ds.cur_bl_x, ds.cur_bl_y);
            dr.update(ds.cur_bl_x, ds.cur_bl_y, ds.blitter_sz(), ds.blitter_sz());
        }

        let cur_edge = if ui.cur_visible { g.nearest_edge(ui.cur_x, ui.cur_y) } else { None };

        // A move can change any number of edges (closing a loop that
        // is not the answer marks all of it), but most change a few,
        // and drawing the whole grid is slow. So a first pass finds
        // what has changed, and then either each changed thing has its
        // rectangle redrawn, or if there are many, everything is.
        if !ds.started {
            // (The pass is still made, to set up what `ds` remembers.)
            redraw_everything = true;
        }

        for i in 0..g.num_faces() {
            let sides = g.face_order(i) as i32;
            let n = state.clues[i] as i32;
            if n < 0 {
                continue;
            }

            let yes_order = face_order(state, i, LINE_YES);
            // When the lines are one loop and nothing else, an edge
            // not yet ruled out counts as ruled out: someone who never
            // rules edges out is then shown the numbers their loop
            // falls short of.
            let no_order =
                if state.exactly_one_loop { sides - yes_order } else { face_order(state, i, LINE_NO) };

            let clue_mistake = yes_order > n || no_order > (sides - n);
            let clue_satisfied = yes_order == n && no_order == (sides - n);

            if clue_mistake != ds.clue_error[i] || clue_satisfied != ds.clue_satisfied[i] {
                ds.clue_error[i] = clue_mistake;
                ds.clue_satisfied[i] = clue_satisfied;
                if faces.len() == REDRAW_OBJECTS_LIMIT {
                    redraw_everything = true;
                } else {
                    faces.push(i);
                }
            }
        }

        let flash_changed;
        if flash_time > 0.0 && (flash_time <= FLASH_TIME / 3.0 || flash_time >= FLASH_TIME * 2.0 / 3.0) {
            flash_changed = !ds.flashing;
            ds.flashing = true;
        } else {
            flash_changed = ds.flashing;
            ds.flashing = false;
        }

        for i in 0..g.num_edges() {
            let new_ds = if state.line_errors[i] { DS_LINE_ERROR } else { state.lines[i] };
            if new_ds != ds.lines[i] || (flash_changed && state.lines[i] == LINE_YES) {
                ds.lines[i] = new_ds;
                if edges.len() == REDRAW_OBJECTS_LIMIT {
                    redraw_everything = true;
                } else {
                    edges.push(i);
                }
            }
        }

        if redraw_everything {
            let grid_width = g.highest_x - g.lowest_x;
            let grid_height = g.highest_y - g.lowest_y;
            let w = grid_width * ds.tilesize / g.tilesize;
            let h = grid_height * ds.tilesize / g.tilesize;
            redraw_in_rect(dr, ds, ui, state, (0, 0, w + 2 * border + 1, h + 2 * border + 1));
        } else {
            for &f in &faces {
                let rect = ds.face_text_bbox(&g, f);
                redraw_in_rect(dr, ds, ui, state, rect);
            }
            for &e in &edges {
                let rect = ds.edge_bbox(&g, e);
                redraw_in_rect(dr, ds, ui, state, rect);
            }
        }

        ds.started = true;

        // The cursor, after everything else.
        if ui.cur_visible {
            let (cx, cy) = ds.grid_to_screen(&g, ui.cur_x, ui.cur_y);
            ds.cur_bl_x = cx - ds.blitter_hsz();
            ds.cur_bl_y = cy - ds.blitter_hsz();
            dr.blitter_save(ds.cur_bl.as_ref().expect("a blitter"), ds.cur_bl_x, ds.cur_bl_y);

            dr.rect(ds.cur_bl_x + 1, cy - CUR_HSZ, ds.blitter_sz() - 2, CUR_SZ, COL_CURSOR);
            dr.rect(cx - CUR_HSZ, ds.cur_bl_y + 1, CUR_SZ, ds.blitter_sz() - 2, COL_CURSOR);

            dr.update(ds.cur_bl_x, ds.cur_bl_y, ds.blitter_sz(), ds.blitter_sz());
        }

        ds.cur_edge = cur_edge;
        ds.cur_visible = ui.cur_visible;
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.solved && new.solved && !old.cheated && !new.cheated {
            FLASH_TIME
        } else {
            0.0
        }
    }

    fn cursor_location(
        _ui: &Ui,
        _ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        None
    }

    fn status(state: &State) -> i32 {
        state.solved as i32
    }
}

mod export {
    crate::export_game!(loopy, super::Loopy);
}

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the loop is a race
// track. A car drives one lap of it, the line turning the victory
// colour behind it, and takes the chequered flag.

use crate::celebrate as party;

/// The dots the loop goes through, in order and back to the first, on
/// the screen.
fn scene_loop(ds: &DrawState, state: &State) -> Vec<(f32, f32)> {
    let g = &state.grid;
    let mut route = Vec::new();
    let Some(first) = state.lines.iter().position(|&l| l == LINE_YES) else { return route };
    let at = |dot: u32| {
        let (gx, gy) = g.dot_xy(dot as usize);
        let (x, y) = ds.grid_to_screen(g, gx, gy);
        (x as f32, y as f32)
    };
    let start = g.edges[first].dot1;
    let (mut edge, mut dot) = (first, g.edges[first].dot2);
    route.push(at(start));
    for _ in 0..g.num_edges() {
        route.push(at(dot));
        if dot == start {
            break;
        }
        let next = g
            .dot_edges(dot as usize)
            .iter()
            .map(|&e| e as usize)
            .find(|&e| e != edge && state.lines[e] == LINE_YES);
        let Some(next) = next else { break };
        dot = if g.edges[next].dot1 == dot { g.edges[next].dot2 } else { g.edges[next].dot1 };
        edge = next;
    }
    // Start from the lowest point, where a flag has room to stand.
    if route.len() > 2 && route.first() == route.last() {
        route.pop();
        let low = (0..route.len()).max_by(|&a, &b| route[a].1.total_cmp(&route[b].1)).unwrap_or(0);
        route.rotate_left(low);
        route.push(route[0]);
    }
    route
}

const SCENE_LAP: f32 = 3.4;

fn scene_length(_state: &State) -> f32 {
    SCENE_LAP + 0.8
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    let path = party::Path::new(scene_loop(ds, state));
    if path.is_empty() || ts < 6.0 {
        return;
    }
    let total = path.total();
    let p = party::phase(t, 0.0, SCENE_LAP);
    let s = total * p * p * (3.0 - 2.0 * p);

    // The line behind the car, a little wider than the board draws it.
    path.trace(dr, 0.0, s, 0.0, ts * 0.11, party::VICTORY);

    // The flag by the line, which waves once the car is home.
    let (fx, fy, _) = path.place(0.0);
    let pole = ts * 0.9;
    let home = t >= SCENE_LAP;
    dr.thick_line((ts / 16.0).max(1.0), fx, fy, fx, fy - pole, party::BLACK);
    let cell = ts * 0.16;
    for row in 0..3 {
        for col in 0..4 {
            let wave =
                if home { cell * 0.5 * party::sin(party::TURN * (t * 2.5 - col as f32 * 0.22)) } else { 0.0 };
            let colour = if (row + col) % 2 == 0 { party::BLACK } else { party::WHITE };
            let (x, y) = (fx + col as f32 * cell, fy - pole + row as f32 * cell + wave);
            dr.rect(x as i32, y as i32, cell as i32 + 1, cell as i32 + 1, colour);
        }
    }

    // Dust behind the car while it is moving.
    if !home {
        for k in 1..4 {
            let behind = s - k as f32 * ts * 0.35;
            if behind > 0.0 {
                let (x, y, _) = path.place(behind);
                party::puff(dr, x, y, ts * 0.5, k as f32 / 4.0, k + (s / ts) as u32, party::PALE);
            }
        }
    }

    // The car: wheels, body, a cockpit and a nose.
    let (x, y, a) = path.place(s);
    for (wx, wy) in [(-0.2, -0.17), (-0.2, 0.17), (0.2, -0.17), (0.2, 0.17)] {
        let wheel =
            [(wx - 0.08, wy - 0.05), (wx + 0.08, wy - 0.05), (wx + 0.08, wy + 0.05), (wx - 0.08, wy + 0.05)];
        party::shape(dr, x, y, ts, a, &wheel, party::BLACK, party::BLACK);
    }
    let body = [(-0.3, -0.11), (0.12, -0.11), (0.34, -0.04), (0.34, 0.04), (0.12, 0.11), (-0.3, 0.11)];
    party::shape(dr, x, y, ts, a, &body, party::RED, party::BLACK);
    let cockpit = [(-0.1, -0.06), (0.06, -0.06), (0.06, 0.06), (-0.1, 0.06)];
    party::shape(dr, x, y, ts, a, &cockpit, party::WHITE, party::BLACK);

    party::burst(
        dr,
        fx,
        fy - pole * 0.5,
        ts * 1.6,
        party::phase(t, SCENE_LAP, SCENE_LAP + 0.8),
        14,
        3,
        party::GOLD,
    );
    let g = &state.grid;
    let (w, h) = ds.grid_to_screen(g, g.highest_x, g.highest_y);
    dr.update(0, 0, w + border(ds.tilesize) + 1, h + border(ds.tilesize) + 1);
}

pub static SCENE: party::Scene = crate::scene!(c"Loopy", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_loopy: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_loopy) }
    }

    fn params(text: &str) -> Params {
        let mut p = Loopy::default_params();
        Loopy::decode_params(&mut p, text.as_bytes());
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

    fn rust_desc(text: &str, seed: &str) -> String {
        let p = params(text);
        assert_eq!(Loopy::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Loopy::new_desc(&p, &mut rs, false);
        assert!(made.aux.is_none());
        assert_eq!(Loopy::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        made.desc
    }

    /// Every shape of grid, small.
    const SHAPES: [&str; 18] = [
        "6x5t0", "5x4t1", "4x4t2", "3x4t3", "3x4t4", "3x3t5", "3x4t6", "3x4t7", "2x2t8", "2x3t9", "2x2t10",
        "6x6t11", "6x6t12", "2x2t13", "3x3t14", "2x2t15", "6x6t16", "6x6t17",
    ];
    const LEVELS: [char; 4] = ['e', 'n', 't', 'h'];

    #[test]
    fn descriptions_match_c() {
        for (k, shape) in SHAPES.iter().enumerate() {
            for (d, level) in LEVELS.iter().enumerate() {
                let p = format!("{shape}d{level}");
                let seed = format!("desc{}", k + d);
                assert_eq!(rust_desc(&p, &seed), c_desc(&p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn the_smallest_penrose_grids_can_be_made() {
        // Where the C has no grid at all much of the time (bug 96).
        // (Easy only: nothing this small is ever hard enough for the
        // other levels.)
        for shape in ["3x3t11", "3x3t12", "4x4t12", "3x5t11"] {
            for seed in 0..8 {
                let p = format!("{shape}de");
                let desc = rust_desc(&p, &format!("tiny{seed}"));
                assert!(desc.contains('_'), "{p} {desc}");
            }
        }
    }

    #[test]
    fn larger_descriptions_match_c() {
        for (p, seed) in [
            ("12x10t0de", "a"),
            ("12x10t0dn", "b"),
            ("10x12t0dt", "c"),
            ("12x12t0dh", "d"),
            ("9x8t1dh", "e"),
            ("8x8t2dn", "f"),
            ("6x6t7dh", "g"),
            ("8x8t11dh", "h"),
            ("8x8t12dt", "i"),
            ("5x5t14dh", "j"),
            ("8x8t16dn", "k"),
            ("8x8t17dh", "l"),
        ] {
            assert_eq!(rust_desc(p, seed), c_desc(p, seed), "{p} {seed}");
        }
    }

    /// The generator's short cuts change nothing: it makes what it
    /// would by solving everything in full every time, as the C does.
    #[test]
    fn quick_generator_is_the_plain_one() {
        for (k, shape) in SHAPES.iter().enumerate() {
            for seed in 0..3 {
                let p = params(&format!("{shape}d{}", LEVELS[(k + seed) % 4]));
                let seed = format!("plain{seed}");
                let quick = generate(&p, &mut RandomState::new(seed.as_bytes()), false);
                let plain = generate(&p, &mut RandomState::new(seed.as_bytes()), true);
                assert_eq!(quick, plain, "{shape} {seed}");
            }
        }
        for (text, seed) in [("15x15t0de", "x"), ("15x15t0dh", "y"), ("10x10t1dt", "z"), ("10x10t12dn", "w")]
        {
            let p = params(text);
            let quick = generate(&p, &mut RandomState::new(seed.as_bytes()), false);
            let plain = generate(&p, &mut RandomState::new(seed.as_bytes()), true);
            assert_eq!(quick, plain, "{text} {seed}");
        }
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, p) in PRESETS_TOP.iter().chain(&PRESETS_MORE).enumerate() {
            let p = Loopy::encode_params(p, true);
            for seed in 0..2 {
                compare(c(), &export::loopy, Some(&p), &format!("preset{i}-{seed}"), seed, 250, "");
            }
        }
    }

    #[test]
    fn matches_c_on_every_shape() {
        for (k, shape) in SHAPES.iter().enumerate() {
            for seed in 0..2u32 {
                let p = format!("{shape}d{}", LEVELS[(k + seed as usize) % 4]);
                compare(c(), &export::loopy, Some(&p), &format!("shape{seed}"), seed + 7, 300, "");
            }
        }
    }

    #[test]
    fn matches_c_on_defaults() {
        compare(c(), &export::loopy, None, "defaults", 3, 300, "");
    }

    /// Solving in a session, and playing on afterwards.
    #[test]
    fn solved_sessions_match_c() {
        for (k, shape) in SHAPES.iter().enumerate() {
            let p = format!("{shape}d{}", LEVELS[k % 4]);
            let mut a = Session::new(c(), Some(&p), "solved");
            let mut b = Session::new(&export::loopy, Some(&p), "solved");
            a.run(k as u32, 20, "");
            b.run(k as u32, 20, "");
            a.solve();
            b.solve();
            assert_eq!(a.status(), b.status(), "{p}");
            a.run(k as u32 + 50, 40, "");
            b.run(k as u32 + 50, 40, "");
            assert_same(&p, &a.transcript(), &b.transcript());
        }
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

    fn rust_validate_params(text: &str, full: bool) -> Option<String> {
        Loopy::validate_params(&params(text), full).map(|e| e.to_str().unwrap().into())
    }

    fn rust_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        Loopy::validate_desc(&params(text), desc).map(|e| e.to_str().unwrap().into())
    }

    #[test]
    fn params_are_validated_as_in_c() {
        let mut refused = 0;
        for kind in -1..19 {
            for (w, h) in [
                (0, 0),
                (1, 1),
                (1, 2),
                (2, 1),
                (2, 2),
                (2, 3),
                (3, 2),
                (3, 3),
                (3, 4),
                (4, 3),
                (5, 6),
                (6, 5),
                (6, 6),
                (1, 9),
                (-3, 5),
            ] {
                let p = format!("{w}x{h}t{kind}dn");
                for full in [false, true] {
                    let ours = rust_validate_params(&p, full);
                    assert_eq!(ours, c_validate_params(&p, full), "{p}");
                    refused += ours.is_some() as i32;
                }
            }
        }
        assert!(refused > 100);
        // Too large for the grid's own arithmetic.
        for p in ["100000x100000t0de", "50000x50000t11de", "70000x70000t1de", "60000x60000t16de"] {
            let ours = rust_validate_params(p, true);
            assert!(ours.is_some(), "{p}");
            assert_eq!(ours, c_validate_params(p, true), "{p}");
        }
    }

    #[test]
    fn params_are_read_and_written_as_in_c() {
        for text in [
            "7x7t0de", "10x8t3dh", "5", "5x9", "6t12", "4x4dt", "9x9t17dh", "8x8t99dn", "3x3de", "12x3t4",
            "x", "",
        ] {
            for full in [false, true] {
                let ours = Loopy::encode_params(&params(text), full);
                let theirs = with_c_params(text, |p| unsafe {
                    let s = c().0.encode_params.unwrap()(p, full);
                    let out: String = CStr::from_ptr(s).to_str().unwrap().into();
                    free(s as *mut c_void);
                    out
                });
                assert_eq!(ours, theirs, "{text:?}");
            }
        }
    }

    #[test]
    fn descriptions_are_validated_as_in_c() {
        let good = rust_desc("5x5t0dn", "valid");
        assert_eq!(rust_validate_desc("5x5t0dn", good.as_bytes()), None);
        let mut cases: Vec<(&str, Vec<u8>)> = vec![
            ("5x5t0dn", Vec::new()),
            ("5x5t0dn", b"y".to_vec()),
            ("5x5t0dn", b"x".to_vec()),
            ("5x5t0dn", b"z".to_vec()),
            ("5x5t0dn", b"yy".to_vec()),
            ("5x5t0dn", b"0000000000000000000000000".to_vec()),
            ("5x5t0dn", b"00000000000000000000000000".to_vec()),
            ("5x5t0dn", b"000000000000000000000000".to_vec()),
            ("5x5t0dn", b"9ABCZ00000000000000000000".to_vec()),
            ("5x5t0dn", b"x1".to_vec()),
            ("5x5t0dn", b"x 1".to_vec()),
            ("5x5t0dn", b"x-".to_vec()),
            ("5x5t0dn", b"x!".to_vec()),
            ("5x5t0dn", b"_y".to_vec()),
            ("5x5t0dn", b"G0,0,0_y".to_vec()),
            // The characters after `z` count as longer runs still.
            ("5x5t0dn", b"{".to_vec()),
            ("6x5t0dn", b"{c".to_vec()),
            ("6x5t0dn", b"~".to_vec()),
            ("6x6t0dn", b"\x7fd".to_vec()),
            ("5x5t0dn", b"`y".to_vec()),
            ("5x5t0dn", b"@y".to_vec()),
            ("5x5t0dn", b"[y".to_vec()),
            // A grid that wants a description of its own.
            ("6x6t11dn", b"y".to_vec()),
            ("6x6t11dn", b"G0,0,0".to_vec()),
            ("6x6t11dn", b"G0,0,0_".to_vec()),
            ("6x6t11dn", b"Gx_y".to_vec()),
            ("6x6t12dn", b"G1,2,30_y".to_vec()),
            ("6x6t16dn", b"y".to_vec()),
            ("6x6t16dn", b"H0_y".to_vec()),
            ("6x6t17dn", b"_".to_vec()),
        ];
        for (shape, seed) in
            [("6x6t11dn", "p2"), ("6x6t12dn", "p3"), ("6x6t16dn", "hat"), ("6x6t17dn", "spec")]
        {
            let desc = rust_desc(shape, seed);
            let (grid_part, clues) = desc.split_once('_').unwrap();
            cases.push((shape, desc.clone().into_bytes()));
            cases.push((shape, clues.as_bytes().to_vec()));
            cases.push((shape, format!("{grid_part}_{clues}0").into_bytes()));
            cases.push((shape, format!("{grid_part}_").into_bytes()));
            cases.push((shape, format!("{grid_part}_{}", &clues[1..]).into_bytes()));
            cases.push((shape, format!("{}_{clues}", &grid_part[..grid_part.len() - 1]).into_bytes()));
            cases.push((shape, format!("{grid_part}x_{clues}").into_bytes()));
            cases.push(("6x6t0dn", desc.into_bytes()));
        }
        let mut refused = 0;
        for (p, desc) in &cases {
            let ours = rust_validate_desc(p, desc);
            assert_eq!(ours, c_validate_desc(p, desc), "{p} {:?}", String::from_utf8_lossy(desc));
            refused += ours.is_some() as i32;
        }
        assert!(refused > 20 && refused < cases.len() as i32 - 8, "{refused}");
    }

    /// The C's `struct game_state`, to look inside.
    #[repr(C)]
    struct CState {
        game_grid: *const c_void,
        clues: *const i8,
        lines: *const u8,
        line_errors: *const bool,
        exactly_one_loop: bool,
        solved: bool,
        cheated: bool,
        grid_type: c_int,
    }

    /// What changes in the course of a game, with the numbers.
    type Snapshot = (Vec<i8>, Vec<u8>, Vec<bool>, bool, bool, bool, i32);

    unsafe fn c_snapshot(state: *const ffi::game_state, num_faces: usize, num_edges: usize) -> Snapshot {
        unsafe {
            let s = &*(state as *const CState);
            (
                core::slice::from_raw_parts(s.clues, num_faces).to_vec(),
                core::slice::from_raw_parts(s.lines, num_edges).to_vec(),
                core::slice::from_raw_parts(s.line_errors, num_edges).to_vec(),
                s.exactly_one_loop,
                s.solved,
                s.cheated,
                s.grid_type,
            )
        }
    }

    fn snapshot(state: &State) -> Snapshot {
        (
            state.clues.to_vec(),
            state.lines.clone(),
            state.line_errors.clone(),
            state.exactly_one_loop,
            state.solved,
            state.cheated,
            state.grid_type,
        )
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Loopy::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Loopy::new_game(&p, desc.as_bytes())
    }

    /// The game after the C has made some moves on a new one, move by
    /// move, with `None` for a move it refused (and the game then as it
    /// was).
    fn c_play(p: &str, desc: &str, moves: &[String]) -> Vec<Option<Snapshot>> {
        let ours = game(p, desc);
        let (nf, ne) = (ours.grid.num_faces(), ours.grid.num_edges());
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mut state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut out = vec![Some(c_snapshot(state, nf, ne))];
            for mv in moves {
                let mv = alloc::ffi::CString::new(mv.as_str()).unwrap();
                let next = g.execute_move.unwrap()(state, mv.as_ptr());
                if next.is_null() {
                    out.push(None);
                    continue;
                }
                g.free_game.unwrap()(state);
                state = next;
                out.push(Some(c_snapshot(state, nf, ne)));
            }
            g.free_game.unwrap()(state);
            out
        })
    }

    /// The same from the Rust.
    fn rust_play(p: &str, desc: &str, moves: &[String]) -> Vec<Option<Snapshot>> {
        let mut state = game(p, desc);
        let mut out = vec![Some(snapshot(&state))];
        for mv in moves {
            match Loopy::execute_move(&state, mv.as_bytes()) {
                Some(next) => {
                    state = next;
                    out.push(Some(snapshot(&state)));
                }
                None => out.push(None),
            }
        }
        out
    }

    /// What the C's Solve says of a game.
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
        Loopy::solve(&state, &state, None).unwrap()
    }

    /// Whether the solver finds two edges both the same and opposite,
    /// where the C stops the program.
    fn clashes(p: &str, desc: &str) -> bool {
        let state = game(p, desc);
        let tables = Tables::new(&state.grid);
        let mut solver = Solver::new(&state.grid, &tables, &state.clues, &state.lines, DIFF_MAX, false);
        solver.solve();
        assert!(!solver.clash || solver.status == Status::Mistake);
        solver.clash
    }

    /// A small generator of numbers for the tests, the same every run.
    struct Lcg(u64);

    impl Lcg {
        fn upto(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((self.0 >> 33) as usize) % n
        }
    }

    /// The numbers of a description, and a description of numbers.
    fn clues_of(p: &str, desc: &str) -> Vec<i8> {
        game(p, desc).clues.to_vec()
    }

    fn with_clues(desc: &str, clues: &[i8]) -> String {
        match desc.split_once('_') {
            Some((grid_part, _)) => format!("{grid_part}_{}", state_to_text(clues)),
            None => state_to_text(clues),
        }
    }

    /// Games to try a solver on: made ones, the same with some numbers
    /// gone (so that there is more than one answer, or the solver
    /// cannot finish), and with every number there (which the easier
    /// deductions get further with).
    fn solver_cases() -> Vec<(String, String)> {
        let mut out = Vec::new();
        let mut r = Lcg(99);
        for (k, shape) in SHAPES.iter().enumerate() {
            for (d, level) in LEVELS.iter().enumerate() {
                let p = format!("{shape}d{level}");
                let desc = rust_desc(&p, &format!("solve{}", k * 4 + d));
                let clues = clues_of(&p, &desc);
                for gone in [1, 2, 4, clues.len() / 2] {
                    let mut fewer = clues.clone();
                    for _ in 0..gone {
                        fewer[r.upto(clues.len())] = -1;
                    }
                    out.push((p.clone(), with_clues(&desc, &fewer)));
                }
                out.push((p, desc));
            }
        }
        out
    }

    #[test]
    fn solve_matches_c() {
        let (mut whole, mut partial) = (0, 0);
        for (p, desc) in solver_cases() {
            let ours = rust_solve(&p, &desc);
            assert_eq!(ours, c_solve(&p, &desc), "{p} {desc}");
            let done = Loopy::execute_move(&game(&p, &desc), ours.as_bytes()).unwrap();
            assert!(done.cheated);
            if done.solved {
                whole += 1;
            } else {
                partial += 1;
            }
        }
        assert!(whole > 70 && partial > 30, "{whole} {partial}");
    }

    /// Numbers that cannot all be right: changed here and there, or
    /// made up altogether.
    #[test]
    fn solve_matches_c_on_bad_numbers() {
        let mut r = Lcg(7);
        let (mut clashed, mut compared) = (0, 0);
        for (k, shape) in SHAPES.iter().enumerate() {
            let p = format!("{shape}dn");
            let desc = rust_desc(&p, &format!("bad{k}"));
            let clues = clues_of(&p, &desc);
            let orders: Vec<usize> = {
                let state = game(&p, &desc);
                (0..clues.len()).map(|f| state.grid.face_order(f)).collect()
            };
            for round in 0..12 {
                let mut bad = clues.clone();
                if round < 8 {
                    for _ in 0..1 + round / 2 {
                        let f = r.upto(bad.len());
                        bad[f] = r.upto(orders[f] + 1) as i8;
                    }
                } else {
                    for (f, clue) in bad.iter_mut().enumerate() {
                        *clue = if r.upto(round - 6) == 0 { r.upto(orders[f] + 1) as i8 } else { -1 };
                    }
                }
                let desc = with_clues(&desc, &bad);
                let ours = rust_solve(&p, &desc);
                if clashes(&p, &desc) {
                    clashed += 1;
                } else {
                    assert_eq!(ours, c_solve(&p, &desc), "{p} {desc}");
                    compared += 1;
                }
            }
        }
        // Numbers larger than a face has edges, and a grid of noughts.
        for (p, desc) in [
            ("3x3t0de", "9a0a0a0c".to_string()),
            ("3x3t0de", "A8".to_string()),
            ("3x3t0de", "000000000".to_string()),
            ("3x3t0de", "444444444".to_string()),
            ("3x3t0de", "4h".to_string()),
            ("3x3t0de", "i".to_string()),
            ("4x4t0de", "3a3a3a3a3a3a3a3a".to_string()),
            ("3x3t1de", "r".to_string()),
            ("3x3t1de", "3q".to_string()),
        ] {
            assert_eq!(
                rust_validate_desc(p, desc.as_bytes()),
                c_validate_desc(p, desc.as_bytes()),
                "{p} {desc}"
            );
            if rust_validate_desc(p, desc.as_bytes()).is_none() {
                let ours = rust_solve(p, &desc);
                if clashes(p, &desc) {
                    clashed += 1;
                } else {
                    assert_eq!(ours, c_solve(p, &desc), "{p} {desc}");
                    compared += 1;
                }
            }
        }
        assert!(clashed > 0 && compared > 200, "{clashed} {compared}");
    }

    /// The solver that goes only where something has changed gets to
    /// what the one that goes everywhere, as the C's does, gets to, at
    /// every level. (Always from no lines at all, as the C's always
    /// is: Solve works from the start of the game.)
    #[test]
    fn quick_solver_is_the_plain_one() {
        let mut statuses = [0; 4];
        for (p, desc) in solver_cases() {
            let state = game(&p, &desc);
            let tables = Tables::new(&state.grid);
            for diff in 0..=DIFF_MAX {
                let mut plain = Solver::new(&state.grid, &tables, &state.clues, &state.lines, diff, true);
                plain.solve();
                let mut quick = Solver::new(&state.grid, &tables, &state.clues, &state.lines, diff, false);
                quick.solve();
                assert_eq!(quick.status, plain.status, "{p} {desc} {diff}");
                assert_eq!(quick.lines, plain.lines, "{p} {desc} {diff}");
                statuses[plain.status as usize] += 1;
            }
        }
        assert!(statuses[Status::Solved as usize] > 100, "{statuses:?}");
        assert!(statuses[Status::Ambiguous as usize] > 20, "{statuses:?}");
        assert!(statuses[Status::Incomplete as usize] > 100, "{statuses:?}");
    }

    /// Moves made by hand, the odd ones too: no number is edge 0, a
    /// solution can be of any length, and anything out of range or
    /// unfinished is refused.
    #[test]
    fn moves_are_made_as_in_c() {
        let mut r = Lcg(11);
        for (k, shape) in SHAPES.iter().enumerate() {
            let p = format!("{shape}de");
            let desc = rust_desc(&p, &format!("moves{k}"));
            let ne = game(&p, &desc).lines.len();
            let answer = rust_solve(&p, &desc);
            let mut moves: Vec<String> = Vec::new();
            for _ in 0..60 {
                let i = r.upto(ne);
                let c = ['y', 'n', 'u', 'y'][r.upto(4)];
                moves.push(match r.upto(8) {
                    0 => format!("{i}{c}{}{c}", r.upto(ne)),
                    1 => format!("S{i}{c}"),
                    _ => format!("{i}{c}"),
                });
            }
            for odd in [
                "y",
                "n",
                "u",
                "S",
                "",
                "-1y",
                "0",
                "0x",
                "0yy",
                "1y2",
                " 1y",
                "+1y",
                "1 y",
                "S0y1",
                "0y,1y",
                "007n",
                "99999999999y",
                "4294967297y",
                "Sy",
                "Sx",
            ] {
                moves.push(odd.to_string());
            }
            moves.push(format!("{ne}y"));
            moves.push(format!("{}y", ne - 1));
            moves.push(format!("0y{ne}n"));
            // The answer, the answer spoiled and mended, and the answer
            // drawn a line at a time.
            moves.push(answer.clone());
            moves.push("0u".into());
            moves.push("0y".into());
            moves.push("0n".into());
            moves.push(answer[1..].to_string());
            let mut rest = &answer[1..];
            moves.push("S0u".into());
            for i in 0..ne {
                moves.push(format!("{i}u"));
            }
            while !rest.is_empty() {
                let end = rest.find(['y', 'n']).unwrap() + 1;
                if rest[..end].ends_with('y') {
                    moves.push(rest[..end].to_string());
                }
                rest = &rest[end..];
            }
            let ours = rust_play(&p, &desc, &moves);
            let theirs = c_play(&p, &desc, &moves);
            for (m, (a, b)) in ours.iter().zip(&theirs).enumerate() {
                assert_eq!(a, b, "{p} {desc} after move {m} of {moves:?}");
            }
            let last = ours.last().unwrap().as_ref().unwrap();
            assert!(last.4 && last.3, "{p}: the answer drawn by hand finishes the game");
            assert!(ours.iter().filter(|s| s.is_none()).count() >= 12);
        }
    }

    /// Mistakes are shown as the C shows them: dead ends, branches,
    /// loops that are not the whole of the lines.
    #[test]
    fn mistakes_are_marked_as_in_c() {
        let mut r = Lcg(5);
        let mut marked = 0;
        for (k, shape) in SHAPES.iter().enumerate() {
            let p = format!("{shape}de");
            let desc = rust_desc(&p, &format!("errors{k}"));
            let ne = game(&p, &desc).lines.len();
            let answer = rust_solve(&p, &desc);
            let mut moves = vec![answer];
            // From the answer, and then from nothing, lines changed at
            // random, a few at a time.
            for round in 0..80 {
                if round == 40 {
                    moves.push((0..ne).map(|i| format!("{i}u")).collect());
                }
                let mut mv = String::new();
                for _ in 0..1 + r.upto(4) {
                    mv += &format!("{}{}", r.upto(ne), ['y', 'y', 'n', 'u'][r.upto(4)]);
                }
                moves.push(mv);
            }
            let ours = rust_play(&p, &desc, &moves);
            assert_eq!(ours, c_play(&p, &desc, &moves), "{p} {desc}");
            marked += ours.iter().flatten().filter(|s| s.2.contains(&true)).count();
        }
        assert!(marked > 500, "{marked}");
    }

    /// The C's `struct game_ui`.
    #[repr(C)]
    struct CUi {
        cur_x: c_int,
        cur_y: c_int,
        cur_visible: c_int,
        draw_faint_lines: bool,
        autofollow: c_int,
    }

    /// What the C makes of the select keys with the cursor at a point
    /// of the grid, after some moves: a move, or nothing.
    fn c_select(
        p: &str,
        desc: &str,
        setup: &str,
        autofollow: i32,
        points: &[(i32, i32, i32)],
    ) -> Vec<Option<String>> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let first = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let setup = alloc::ffi::CString::new(setup).unwrap();
            let state = g.execute_move.unwrap()(first, setup.as_ptr());
            assert!(!state.is_null());
            let ui = g.new_ui.unwrap()(state);
            let mut out = Vec::new();
            for &(x, y, button) in points {
                {
                    let ui = &mut *(ui as *mut CUi);
                    (ui.cur_x, ui.cur_y, ui.cur_visible, ui.autofollow) = (x, y, 1, autofollow);
                }
                let mv = g.interpret_move.unwrap()(state, ui, core::ptr::null(), 0, 0, button);
                if mv.is_null() {
                    out.push(None);
                } else {
                    let text: String = CStr::from_ptr(mv).to_str().unwrap().into();
                    assert!(!text.is_empty());
                    free(mv as *mut c_void);
                    out.push(Some(text));
                }
            }
            g.free_ui.unwrap()(ui);
            g.free_game.unwrap()(state);
            g.free_game.unwrap()(first);
            out
        })
    }

    fn rust_select(
        p: &str,
        desc: &str,
        setup: &str,
        autofollow: i32,
        points: &[(i32, i32, i32)],
    ) -> Vec<Option<String>> {
        let state = Loopy::execute_move(&game(p, desc), setup.as_bytes()).unwrap();
        let mut ui = Loopy::new_ui(Some(&state));
        points
            .iter()
            .map(|&(x, y, button)| {
                (ui.cur_x, ui.cur_y, ui.cur_visible, ui.autofollow) = (x, y, true, autofollow);
                match Loopy::interpret_move(&state, &mut ui, None, 0, 0, button) {
                    Move::Make(mv) => Some(mv),
                    Move::Unused => None,
                    _ => panic!("neither a move nor nothing"),
                }
            })
            .collect()
    }

    /// Following a line on round corners where it has only one way to
    /// go: never, by the shape of the grid alone, or counting the edges
    /// ruled out as well.
    #[test]
    fn lines_are_followed_as_in_c() {
        let mut r = Lcg(13);
        let (mut longer, mut differs) = (0, 0);
        for (k, shape) in SHAPES.iter().enumerate() {
            let p = format!("{shape}de");
            let desc = rust_desc(&p, &format!("follow{k}"));
            let state = game(&p, &desc);
            let g = &state.grid;
            let ne = g.num_edges();
            // The middle of every edge, and some points anywhere.
            let mut points = Vec::new();
            for e in &g.edges {
                let (a, b) = (g.dot_xy(e.dot1 as usize), g.dot_xy(e.dot2 as usize));
                points.push(((a.0 + b.0) / 2, (a.1 + b.1) / 2, ffi::CURSOR_SELECT));
                points.push(((a.0 + b.0) / 2, (a.1 + b.1) / 2, ffi::CURSOR_SELECT2));
            }
            for _ in 0..40 {
                let x = g.lowest_x - 50 + r.upto((g.highest_x - g.lowest_x + 100) as usize) as i32;
                let y = g.lowest_y - 50 + r.upto((g.highest_y - g.lowest_y + 100) as usize) as i32;
                points.push((x, y, ffi::CURSOR_SELECT));
            }
            for round in 0..3 {
                let mut setup = String::new();
                for _ in 0..[0, ne / 4, ne / 2][round] {
                    setup += &format!("{}{}", r.upto(ne), ['n', 'n', 'y', 'u'][r.upto(4)]);
                }
                let mut seen = Vec::new();
                for autofollow in [AF_OFF, AF_FIXED, AF_ADAPTIVE] {
                    let ours = rust_select(&p, &desc, &setup, autofollow, &points);
                    assert_eq!(
                        ours,
                        c_select(&p, &desc, &setup, autofollow, &points),
                        "{p} {desc} {setup} {autofollow}"
                    );
                    seen.push(ours);
                }
                longer += seen[0].iter().zip(&seen[1]).filter(|(a, b)| a != b).count();
                differs += seen[1].iter().zip(&seen[2]).filter(|(a, b)| a != b).count();
            }
        }
        assert!(longer > 100 && differs > 100, "{longer} {differs}");
    }

    /// The cursor keys, from the middle of the grid: they show the
    /// cursor, and move it until another edge is the nearest.
    #[test]
    fn the_cursor_moves_to_the_next_edge() {
        let state = game("5x5t0de", &rust_desc("5x5t0de", "cursor"));
        let g = &state.grid;
        let mut ui = Loopy::new_ui(Some(&state));
        assert!(!ui.cur_visible);
        assert_eq!((ui.cur_x, ui.cur_y), ((g.lowest_x + g.highest_x) / 2, (g.lowest_y + g.highest_y) / 2));
        // The first press of select only shows it.
        assert!(matches!(
            Loopy::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_SELECT),
            Move::UiUpdate
        ));
        assert!(ui.cur_visible);
        let mut edges = alloc::collections::BTreeSet::new();
        for button in [ffi::CURSOR_RIGHT, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_UP, ffi::CURSOR_UP]
        {
            let before = g.nearest_edge(ui.cur_x, ui.cur_y);
            assert!(matches!(Loopy::interpret_move(&state, &mut ui, None, 0, 0, button), Move::UiUpdate));
            let after = g.nearest_edge(ui.cur_x, ui.cur_y);
            assert!(after.is_some() && after != before);
            edges.insert(after);
        }
        assert!(edges.len() >= 4);
        // At the side of the grid it stays where it is.
        for _ in 0..40 {
            Loopy::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_LEFT);
        }
        let at = (ui.cur_x, ui.cur_y);
        assert!(matches!(
            Loopy::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_LEFT),
            Move::UiUpdate
        ));
        assert_eq!((ui.cur_x, ui.cur_y), at);
        // Select draws a line, the other select rules one out, and
        // either takes back what is there.
        let e = g.nearest_edge(at.0, at.1).unwrap();
        let mv =
            |state: &State, ui: &mut Ui, button| match Loopy::interpret_move(state, ui, None, 0, 0, button) {
                Move::Make(mv) => mv,
                _ => panic!("not a move"),
            };
        assert_eq!(mv(&state, &mut ui, ffi::CURSOR_SELECT), format!("{e}y"));
        assert_eq!(mv(&state, &mut ui, ffi::CURSOR_SELECT2), format!("{e}n"));
        let drawn = Loopy::execute_move(&state, format!("{e}y").as_bytes()).unwrap();
        assert_eq!(mv(&drawn, &mut ui, ffi::CURSOR_SELECT), format!("{e}u"));
        assert_eq!(mv(&drawn, &mut ui, ffi::CURSOR_SELECT2), format!("{e}u"));
    }

    #[test]
    fn preferences_are_kept() {
        let state = game("5x5t0de", &rust_desc("5x5t0de", "prefs"));
        let ui = Loopy::new_ui(Some(&state));
        assert!(ui.draw_faint_lines);
        assert_eq!(ui.autofollow, AF_OFF);
        let prefs = Loopy::get_prefs(&ui);
        assert_eq!(prefs.len(), 2);
        // In a session, they are listed and saved as the C's are.
        let a = Session::new(c(), Some("5x5t0de"), "prefs");
        let b = Session::new(&export::loopy, Some("5x5t0de"), "prefs");
        let (a, b) = (a.transcript(), b.transcript());
        assert_same("prefs", &a, &b);
        assert!(
            b.contains("Draw excluded grid lines faintly") && b.contains("Auto-follow unique paths of edges")
        );
    }

    #[test]
    fn text_matches_c_only_on_squares() {
        assert!(Loopy::can_format_as_text_now(&params("5x5t0de")));
        for shape in &SHAPES[1..] {
            assert!(!Loopy::can_format_as_text_now(&params(&format!("{shape}de"))), "{shape}");
        }
        let desc = rust_desc("4x3t0de", "text");
        let state = game("4x3t0de", &desc);
        let solved = Loopy::execute_move(&state, rust_solve("4x3t0de", &desc).as_bytes()).unwrap();
        let text = Loopy::text_format(&solved);
        assert_eq!(text.lines().count(), 7);
        assert!(text.lines().all(|l| l.len() == 9));
        assert!(text.contains('-') && text.contains('|') && text.contains('x'));
    }

    #[test]
    fn the_preset_menu_is_the_c_one() {
        let menu = Loopy::preset_menu();
        assert_eq!(menu.len(), 10);
        match &menu[0] {
            PresetEntry::Preset(name, p) => {
                assert_eq!(name, "7x7 Squares - Easy");
                assert_eq!(*p, params("7x7t0de"));
            }
            _ => panic!(),
        }
        match &menu[9] {
            PresetEntry::Submenu(name, more) => {
                assert_eq!(name, "More...");
                assert_eq!(more.len(), 11);
                // (The height comes first.)
                assert!(
                    matches!(&more[1], PresetEntry::Preset(name, _) if name == "4x5 Great-Hexagonal - Hard")
                );
            }
            _ => panic!(),
        }
    }

    /// A game is finished by the last line of the one loop and not
    /// before, and Solve finishes it without the flash.
    #[test]
    fn finishing_flashes_unless_solved_for_you() {
        let p = "5x5t0de";
        let desc = rust_desc(p, "flash");
        let state = game(p, &desc);
        let answer = rust_solve(p, &desc);
        let lines: Vec<usize> = {
            let done = Loopy::execute_move(&state, answer.as_bytes()).unwrap();
            assert!(done.solved && done.cheated);
            assert_eq!(Loopy::status(&done), 1);
            assert_eq!(Loopy::flash_length(&state, &done, 1, &mut Loopy::new_ui(Some(&state))), 0.0);
            (0..done.lines.len()).filter(|&i| done.lines[i] == LINE_YES).collect()
        };
        let mut at = state.clone();
        for (n, &i) in lines.iter().enumerate() {
            let next = Loopy::execute_move(&at, format!("{i}y").as_bytes()).unwrap();
            let last = n + 1 == lines.len();
            assert_eq!(next.solved, last);
            assert_eq!(Loopy::status(&next), last as i32);
            let flash = Loopy::flash_length(&at, &next, 1, &mut Loopy::new_ui(Some(&state)));
            assert_eq!(flash, if last { FLASH_TIME } else { 0.0 });
            at = next;
        }
        // Once finished it stays finished, whatever is drawn after.
        let spoiled = Loopy::execute_move(&at, format!("{}u", lines[0]).as_bytes()).unwrap();
        assert!(spoiled.solved);
    }
}
