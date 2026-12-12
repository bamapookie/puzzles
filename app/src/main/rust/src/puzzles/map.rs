//! Map: colour the regions of a map with four colours so that no two
//! that share a border are the same.
//!
//! Ported from `map.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{
    move_cursor, Blitter, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc,
};
use crate::random::RandomState;
use crate::sys;
use crate::util::{self, atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};
use core::fmt::Write;

const FOUR: i32 = 4;
const FIVE: i32 = 5;

const DIFF_EASY: i32 = 0;
const DIFF_NORMAL: i32 = 1;
const DIFF_HARD: i32 = 2;
const DIFF_RECURSE: i32 = 3;
const DIFFCOUNT: i32 = 4;
const DIFFNAMES: [&str; 4] = ["Easy", "Normal", "Hard", "Unreasonable"];
const DIFFCHARS: &[u8] = b"enhu";

/// The quarters of a square, each of which belongs to a region: a
/// square cut across a diagonal has two regions in it.
const TE: usize = 0;
const BE: usize = 1;
const LE: usize = 2;
const RE: usize = 3;

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_0: i32 = 2;
const COL_ERROR: i32 = 6;
const COL_ERRTEXT: i32 = 7;
const COL_TEXT_ON_FILLED: i32 = 8;
const NCOLOURS: usize = 9;

const NO_LABELS: i32 = 0;
const REGION_LABELS: i32 = 1;
const COLOUR_LABELS: i32 = 2;

const PREF_FLASH_TYPE: usize = 0;
const PREF_SHOW_NUMBERS: usize = 1;
const PREF_STIPPLE_STYLE: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Params {
    w: i32,
    h: i32,
    /// How many regions.
    n: i32,
    diff: i32,
}

const PRESETS: [Params; 6] = [
    Params { w: 20, h: 15, n: 30, diff: DIFF_EASY },
    Params { w: 20, h: 15, n: 30, diff: DIFF_NORMAL },
    Params { w: 20, h: 15, n: 30, diff: DIFF_HARD },
    Params { w: 20, h: 15, n: 30, diff: DIFF_RECURSE },
    Params { w: 30, h: 25, n: 75, diff: DIFF_NORMAL },
    Params { w: 30, h: 25, n: 75, diff: DIFF_HARD },
];

// ----------------------------------------------------------------------
// A table of cumulative frequencies, for choosing a square at random
// with a weight for each.

/// Adds `count` to the weight of `sym`.
fn cf_add(table: &mut [i32], mut sym: usize, count: i32) {
    let mut bit = 1;
    while sym != 0 {
        if sym & bit != 0 {
            table[sym] += count;
            sym &= !bit;
        }
        bit <<= 1;
    }
    table[0] += count;
}

/// The total weight of the symbols below `sym`.
fn cf_clookup(table: &[i32], sym: usize) -> i32 {
    let n = table.len();
    if sym == 0 {
        return 0;
    }
    assert!(sym <= n);

    let mut count = table[0];
    let mut bit = 1;
    while bit < n {
        bit <<= 1;
    }
    let mut limit = n;
    while bit > 0 {
        // The least number with its lowest set bit here that is at
        // least `sym`.
        let index = ((sym + bit - 1) & !(bit * 2 - 1)) + bit;
        if index < limit {
            count -= table[index];
            limit = index;
        }
        bit >>= 1;
    }
    count
}

/// The weight of `sym`.
fn cf_slookup(table: &[i32], sym: usize) -> i32 {
    let n = table.len();
    assert!(sym < n);
    let mut count = table[sym];
    let mut bit = 1;
    while sym + bit < n && sym & bit == 0 {
        count -= table[sym + bit];
        bit <<= 1;
    }
    count
}

/// The largest symbol with a total weight below it of at most `count`.
fn cf_whichsym(table: &[i32], count: i32) -> usize {
    let n = table.len();
    assert!(count >= 0 && count < table[0]);
    let mut bit = 1;
    while bit < n {
        bit <<= 1;
    }
    let mut sym = 0;
    let mut top = table[0];
    while bit > 0 {
        if sym + bit < n {
            if count >= top - table[sym + bit] {
                sym += bit;
            } else {
                top -= table[sym + bit];
            }
        }
        bit >>= 1;
    }
    sym
}

// ----------------------------------------------------------------------
// Making a map.

const WEIGHT_INCREASED: i32 = 2;
const WEIGHT_DECREASED: i32 = 4;
const WEIGHT_UNCHANGED: i32 = 3;

/// The regions that could grow into a square, each with a weight by
/// what that would do to the length of its border. With a negative
/// `index`, gives the total of the weights; otherwise the region that
/// `index` falls to among them.
fn extend_options(w: i32, h: i32, map: &[i32], x: i32, y: i32, mut index: i32) -> i32 {
    if map[(y * w + x) as usize] >= 0 {
        assert!(index < 0);
        return 0;
    }

    // The eight squares round this one, in order round it.
    let mut col = [-1; 8];
    for dy in -1..=1 {
        for dx in -1..=1 {
            let i = if dy < 0 {
                6 - dx
            } else if dy > 0 {
                2 + dx
            } else {
                2 * (1 + dx)
            };
            col[i as usize] = if x + dx >= 0 && x + dx < w && y + dy >= 0 && y + dy < h {
                map[((y + dy) * w + (x + dx)) as usize]
            } else {
                -1
            };
        }
    }

    // Only a region on one of the four sides can grow into it. (The C
    // goes through every region there is to find them; in the same
    // order, this is the same.)
    let mut sides = [col[0], col[2], col[4], col[6]];
    sides.sort_unstable();
    let mut total = 0;
    for k in 0..4 {
        let c = sides[k];
        if c < 0 || (k > 0 && sides[k - 1] == c) {
            continue;
        }
        let neighbours = (0..8).step_by(2).filter(|&i| col[i] == c).count();

        // It must not close a ring: the region may appear in only one
        // run of the squares round this one.
        let runs = (0..8).filter(|&i| col[i] == c && col[(i + 1) & 7] != c).count();
        if runs > 1 {
            continue;
        }
        assert!(runs == 1);
        assert!(neighbours > 0 && neighbours < 4);
        let count = match neighbours {
            1 => WEIGHT_INCREASED,
            2 => WEIGHT_UNCHANGED,
            _ => WEIGHT_DECREASED,
        };

        total += count;
        if index >= 0 && index < count {
            return c;
        }
        index -= count;
    }
    assert!(index < 0);
    total
}

/// A random map of `n` regions, numbered in the order they are met
/// going through the grid.
fn genmap(w: i32, h: i32, n: i32, rs: &mut RandomState) -> Vec<i32> {
    let wh = (w * h) as usize;
    assert!(n as usize <= wh);
    let mut map = vec![-1; wh];
    let mut tmp: Vec<i32> = (0..wh as i32).collect();

    // A square to begin each region.
    let mut k = wh;
    for i in 0..n {
        let j = rs.upto(k as c_ulong) as usize;
        map[tmp[j] as usize] = i;
        k -= 1;
        tmp[j] = tmp[k];
    }

    // For each square, the weight of what could grow into it.
    tmp.fill(0);
    for y in 0..h {
        for x in 0..w {
            cf_add(&mut tmp, (y * w + x) as usize, extend_options(w, h, &map, x, y, -1));
        }
    }

    // Grow a region into a square, until none can.
    while tmp[0] > 0 {
        let mut k = rs.upto(tmp[0] as c_ulong) as i32;
        let sq = cf_whichsym(&tmp, k);
        k -= cf_clookup(&tmp, sq);
        let (x, y) = (sq as i32 % w, sq as i32 / w);
        map[sq] = extend_options(w, h, &map, x, y, k);

        for yy in (y - 1).max(0)..(y + 2).min(h) {
            for xx in (x - 1).max(0)..(x + 2).min(w) {
                let i = (yy * w + xx) as usize;
                let change = -cf_slookup(&tmp, i) + extend_options(w, h, &map, xx, yy, -1);
                cf_add(&mut tmp, i, change);
            }
        }
    }

    // Number the regions in order, so that maps that look the same are
    // the same.
    let mut number = vec![-1; n as usize];
    let mut k = 0;
    for m in map.iter_mut() {
        assert!(*m >= 0);
        let slot = &mut number[*m as usize];
        if *slot < 0 {
            *slot = k;
            k += 1;
        }
        *m = *slot;
    }
    map
}

// ----------------------------------------------------------------------
// The graph of which regions touch.

/// The pairs of regions that share a border, each both ways round, in
/// order. (The C keeps them as one sorted list of `i * n + j`, made
/// from a table of `n` by `n`; an edge has the same place in this list
/// as in that.)
struct Graph {
    /// Where each region's neighbours start in `adj`, and the end.
    starts: Vec<usize>,
    adj: Vec<i32>,
}

impl Graph {
    fn new(w: i32, h: i32, n: i32, map: &[i32]) -> Graph {
        let mut pairs: Vec<(i32, i32)> = Vec::new();
        for y in 0..h {
            for x in 0..w {
                let v = map[(y * w + x) as usize];
                if x + 1 < w {
                    let vx = map[(y * w + x + 1) as usize];
                    if vx != v {
                        pairs.push((v, vx));
                        pairs.push((vx, v));
                    }
                }
                if y + 1 < h {
                    let vy = map[((y + 1) * w + x) as usize];
                    if vy != v {
                        pairs.push((v, vy));
                        pairs.push((vy, v));
                    }
                }
            }
        }
        pairs.sort_unstable();
        pairs.dedup();

        let mut starts = vec![0; n as usize + 1];
        for &(i, _) in &pairs {
            starts[i as usize + 1] += 1;
        }
        for i in 0..n as usize {
            starts[i + 1] += starts[i];
        }
        Graph { starts, adj: pairs.into_iter().map(|(_, j)| j).collect() }
    }

    fn n(&self) -> usize {
        self.starts.len() - 1
    }

    fn nedges(&self) -> usize {
        self.adj.len()
    }

    /// The places in the list of a region's edges.
    fn range(&self, i: usize) -> core::ops::Range<usize> {
        self.starts[i]..self.starts[i + 1]
    }

    fn neighbours(&self, i: usize) -> &[i32] {
        &self.adj[self.range(i)]
    }

    /// The place in the list of the edge from `i` to `j`.
    fn edge_index(&self, i: usize, j: usize) -> Option<usize> {
        self.neighbours(i).binary_search(&(j as i32)).ok().map(|k| self.starts[i] + k)
    }

    fn adjacent(&self, i: usize, j: usize) -> bool {
        self.edge_index(i, j).is_some()
    }

    /// The region an edge of the list is from.
    fn from(&self, edge: usize) -> usize {
        self.starts.partition_point(|&s| s <= edge) - 1
    }
}

/// A colouring of the whole graph with four colours, at random.
fn fourcolour(graph: &Graph, rs: &mut RandomState) -> Vec<i32> {
    fourcolour_within(graph, rs, usize::MAX).expect("a colouring")
}

/// The same, given up (with nothing) after choosing a region `budget`
/// times.
fn fourcolour_within(graph: &Graph, rs: &mut RandomState, mut budget: usize) -> Option<Vec<i32>> {
    let n = graph.n();
    // For each region, how many neighbours have each colour, and how
    // many colours it is free to take.
    let mut scratch = vec![0i32; n * 5];
    for i in 0..n {
        scratch[i * 5 + 4] = FOUR;
    }
    let mut colouring = vec![-1; n];

    // (The C recurses once for every region, which is a deep stack on
    // a large map; this keeps the same choices on a list.)
    struct Frame {
        region: usize,
        cs: [i32; 4],
        ci: usize,
    }
    let mut stack: Vec<Frame> = Vec::new();

    loop {
        // The uncoloured regions with the fewest colours free.
        let mut nfree = FIVE;
        let mut nvert = 0;
        for i in 0..n {
            if colouring[i] < 0 && scratch[i * 5 + 4] <= nfree {
                if nfree > scratch[i * 5 + 4] {
                    nfree = scratch[i * 5 + 4];
                    nvert = 0;
                }
                nvert += 1;
            }
        }
        if nvert == 0 {
            return Some(colouring);
        }
        if budget == 0 {
            return None;
        }
        budget -= 1;

        // One of those at random, and its colours in a random order.
        let mut j = rs.upto(nvert as c_ulong);
        let mut region = n;
        for i in 0..n {
            if colouring[i] < 0 && scratch[i * 5 + 4] == nfree {
                if j == 0 {
                    region = i;
                    break;
                }
                j -= 1;
            }
        }
        assert!(region < n);
        let mut cs = [0; 4];
        let mut ci = 0;
        for c in 0..FOUR {
            if scratch[region * 5 + c as usize] == 0 {
                cs[ci] = c;
                ci += 1;
            }
        }
        rs.shuffle(&mut cs[..ci]);
        stack.push(Frame { region, cs, ci });

        // The next colour to try, here or (when there is none left)
        // further back.
        loop {
            let frame = stack.last_mut().expect("a colouring, by the Four Colour Theorem");
            if frame.ci == 0 {
                stack.pop();
                let back = stack.last().expect("a colouring, by the Four Colour Theorem");
                let (i, c) = (back.region, back.cs[back.ci] as usize);
                for &k in graph.neighbours(i) {
                    let k = k as usize;
                    scratch[k * 5 + c] -= 1;
                    if scratch[k * 5 + c] == 0 {
                        scratch[k * 5 + 4] += 1;
                    }
                }
                colouring[i] = -1;
                continue;
            }
            frame.ci -= 1;
            let (i, c) = (frame.region, frame.cs[frame.ci]);
            colouring[i] = c;
            for &k in graph.neighbours(i) {
                let k = k as usize;
                if scratch[k * 5 + c as usize] == 0 {
                    scratch[k * 5 + 4] -= 1;
                }
                scratch[k * 5 + c as usize] += 1;
            }
            break;
        }
    }
}

/// How much the C's search for a colouring may do (in regions looked
/// at) before another way is taken. The search either finishes almost
/// at once or has gone wrong early on and will be at it for seconds,
/// minutes or for ever: about one map in a hundred at 75 regions, one
/// in three at 300, and every one at 1250.
const COLOURING_WORK: usize = 40_000_000;

/// A colouring of a graph of any size, by a way that does not search:
/// the regions are taken off one at a time, each when it has the
/// fewest neighbours left of any (five at the most, on a map), and
/// coloured in the opposite order. A region that finds all four
/// colours round it gets one of them by swapping two colours over a
/// chain of regions that starts at a neighbour, as in Kempe's proof;
/// that can fail where his proof did, with five neighbours, and then
/// chains are swapped at random until it works.
fn fourcolour_large(graph: &Graph, rs: &mut RandomState) -> Vec<i32> {
    let n = graph.n();
    loop {
        // The order of taking off, with ties broken at random.
        let mut deg: Vec<usize> = (0..n).map(|i| graph.neighbours(i).len()).collect();
        let maxdeg = deg.iter().copied().max().unwrap_or(0);
        let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); maxdeg + 1];
        for (i, &d) in deg.iter().enumerate() {
            buckets[d].push(i);
        }
        let mut removed = vec![false; n];
        let mut order = Vec::with_capacity(n);
        let mut d = 0;
        while order.len() < n {
            if buckets[d].is_empty() {
                d += 1;
                continue;
            }
            let pick = rs.upto(buckets[d].len() as c_ulong) as usize;
            let v = buckets[d].swap_remove(pick);
            if removed[v] || deg[v] != d {
                continue; // a note that is out of date
            }
            removed[v] = true;
            order.push(v);
            for &k in graph.neighbours(v) {
                let k = k as usize;
                if !removed[k] {
                    deg[k] -= 1;
                    buckets[deg[k]].push(k);
                }
            }
            d = d.saturating_sub(1);
        }

        let mut colouring = vec![-1; n];
        let mut queue: Vec<usize> = Vec::new();
        let mut seen = vec![false; n];
        // The chain of regions of colours `a` and `b` joined to `u`,
        // left in `queue` and marked in `seen`.
        let chain =
            |colouring: &[i32], queue: &mut Vec<usize>, seen: &mut [bool], u: usize, a: i32, b: i32| {
                queue.clear();
                queue.push(u);
                seen[u] = true;
                let mut head = 0;
                while head < queue.len() {
                    let j = queue[head];
                    head += 1;
                    for &k in graph.neighbours(j) {
                        let k = k as usize;
                        if !seen[k] && (colouring[k] == a || colouring[k] == b) {
                            seen[k] = true;
                            queue.push(k);
                        }
                    }
                }
            };

        let mut stuck = false;
        'regions: for &v in order.iter().rev() {
            let mut patience = 200;
            loop {
                let mut used = 0u8;
                for &k in graph.neighbours(v) {
                    if colouring[k as usize] >= 0 {
                        used |= 1 << colouring[k as usize];
                    }
                }
                if used != 15 {
                    // One of the free colours.
                    let mut pick = rs.upto((4 - used.count_ones()) as c_ulong);
                    for c in 0..FOUR {
                        if used & (1 << c) == 0 {
                            if pick == 0 {
                                colouring[v] = c;
                                break;
                            }
                            pick -= 1;
                        }
                    }
                    continue 'regions;
                }

                // A neighbour that is the only one of its colour, and
                // a chain from it that reaches no neighbour of the
                // other colour: swapped, it leaves the first colour
                // free.
                let mut freed = false;
                'pairs: for &u in graph.neighbours(v) {
                    let u = u as usize;
                    let a = colouring[u];
                    if a < 0
                        || graph.neighbours(v).iter().filter(|&&k| colouring[k as usize] == a).count() != 1
                    {
                        continue;
                    }
                    for b in 0..FOUR {
                        if b == a {
                            continue;
                        }
                        chain(&colouring, &mut queue, &mut seen, u, a, b);
                        let clear = !graph
                            .neighbours(v)
                            .iter()
                            .any(|&k| seen[k as usize] && colouring[k as usize] == b);
                        for &j in &queue {
                            seen[j] = false;
                            if clear {
                                colouring[j] = if colouring[j] == a { b } else { a };
                            }
                        }
                        if clear {
                            freed = true;
                            break 'pairs;
                        }
                    }
                }
                if freed {
                    continue;
                }

                // None: stir, and look again.
                if patience == 0 {
                    stuck = true;
                    break 'regions;
                }
                patience -= 1;
                let coloured: Vec<usize> =
                    graph.neighbours(v).iter().map(|&k| k as usize).filter(|&k| colouring[k] >= 0).collect();
                let u = coloured[rs.upto(coloured.len() as c_ulong) as usize];
                let a = colouring[u];
                let b = (a + 1 + rs.upto(3) as i32) % FOUR;
                chain(&colouring, &mut queue, &mut seen, u, a, b);
                for &j in &queue {
                    seen[j] = false;
                    colouring[j] = if colouring[j] == a { b } else { a };
                }
            }
        }
        if !stuck {
            return colouring;
        }
    }
}

// ----------------------------------------------------------------------
// The solver.

struct Scratch {
    /// The colours each region could be, as bits.
    possible: Vec<u8>,
    bfsqueue: Vec<usize>,
    /// For a region the search has reached, the colours left to it;
    /// otherwise -1.
    bfscolour: Vec<i32>,
    depth: i32,
}

impl Scratch {
    fn new(n: usize) -> Scratch {
        Scratch { possible: vec![0; n], bfsqueue: vec![0; n], bfscolour: vec![-1; n], depth: 0 }
    }
}

fn bitcount(word: u8) -> u32 {
    word.count_ones()
}

fn place_colour(
    graph: &Graph,
    possible: &mut [u8],
    colouring: &mut [i32],
    index: usize,
    colour: i32,
) -> bool {
    if possible[index] & (1 << colour) == 0 {
        return false;
    }
    possible[index] = 1 << colour;
    colouring[index] = colour;
    for &k in graph.neighbours(index) {
        possible[k as usize] &= !(1 << colour);
    }
    true
}

/// 0 if there is no answer, 1 if there is one and it is now in
/// `colouring`, 2 if it could not be settled (more than one answer, or
/// too hard for `difficulty`).
fn map_solver(sc: &mut Scratch, graph: &Graph, colouring: &mut [i32], difficulty: i32) -> i32 {
    let n = graph.n();

    if sc.depth == 0 {
        sc.possible.fill((1 << FOUR) - 1);
        for i in 0..n {
            if colouring[i] >= 0 && !place_colour(graph, &mut sc.possible, colouring, i, colouring[i]) {
                return 0; // the clues disagree
            }
        }
    }

    loop {
        let mut done_something = false;

        if difficulty < DIFF_EASY {
            break;
        }

        // A region with one colour left.
        for i in 0..n {
            if colouring[i] >= 0 {
                continue;
            }
            let p = sc.possible[i];
            if p == 0 {
                return 0;
            }
            if p & (p - 1) == 0 {
                let c = p.trailing_zeros() as i32;
                let ret = place_colour(graph, &mut sc.possible, colouring, i, c);
                assert!(ret);
                done_something = true;
            }
        }
        if done_something {
            continue;
        }

        if difficulty < DIFF_NORMAL {
            break;
        }

        // Two regions next to each other with the same two colours
        // left take both between them, so that a third next to both
        // has neither.
        for j1 in 0..n {
            for gi in graph.range(j1) {
                let j2 = graph.adj[gi] as usize;
                if j1 > j2 {
                    continue;
                }
                if colouring[j1] >= 0 || colouring[j2] >= 0 {
                    continue;
                }
                if sc.possible[j1] != sc.possible[j2] {
                    continue;
                }
                let v = sc.possible[j1];
                if bitcount(v) != 2 {
                    continue;
                }
                for &k in graph.neighbours(j1) {
                    let k = k as usize;
                    if graph.adjacent(k, j2) && sc.possible[k] & v != 0 {
                        sc.possible[k] &= !v;
                        done_something = true;
                    }
                }
            }
        }
        if done_something {
            continue;
        }

        if difficulty < DIFF_HARD {
            break;
        }

        // Forcing chains: a path of regions with two colours left
        // each, along which taking one colour from the first region
        // settles all the rest. If that gives the last region the
        // colour taken from the first, one end or the other has it,
        // and a region next to both ends has not.
        for i in 0..n {
            if colouring[i] >= 0 || bitcount(sc.possible[i]) != 2 {
                continue;
            }
            for c in 0..FOUR {
                if sc.possible[i] & (1 << c) == 0 {
                    continue;
                }
                let origc = 1i32 << c;

                let mut head = 0;
                let mut tail = 0;
                sc.bfsqueue[tail] = i;
                tail += 1;
                sc.bfscolour[i] = sc.possible[i] as i32 & !origc;

                while head < tail {
                    let j = sc.bfsqueue[head];
                    head += 1;
                    let currc = sc.bfscolour[j];

                    for gi in graph.range(j) {
                        let k = graph.adj[gi] as usize;

                        // On to a region not yet reached that has two
                        // colours left, one of them the colour now
                        // taken.
                        if sc.bfscolour[k] < 0
                            && colouring[k] < 0
                            && bitcount(sc.possible[k]) == 2
                            && sc.possible[k] as i32 & currc != 0
                        {
                            sc.bfsqueue[tail] = k;
                            tail += 1;
                            sc.bfscolour[k] = sc.possible[k] as i32 & !currc;
                        }

                        // Or this is a region the chain says something
                        // about.
                        if currc == origc && graph.adjacent(k, i) && sc.possible[k] as i32 & currc != 0 {
                            sc.possible[k] &= !(origc as u8);
                            done_something = true;
                        }
                    }
                }
                assert!(tail <= n);

                // Nothing is marked as reached. (The C does this
                // before each search, for every region of the map.)
                for &j in &sc.bfsqueue[..tail] {
                    sc.bfscolour[j] = -1;
                }
            }
        }

        if !done_something {
            break;
        }
    }

    if colouring.iter().all(|&c| c >= 0) {
        return 1;
    }
    if difficulty < DIFF_RECURSE {
        return 2;
    }

    // Guess: each colour in turn for a region with the fewest left.
    let mut best = n;
    let mut bestc = FIVE as u32;
    for i in 0..n {
        if colouring[i] < 0 {
            let c = bitcount(sc.possible[i]);
            assert!(c > 1);
            if c < bestc {
                best = i;
                bestc = c;
            }
        }
    }
    assert!(best < n);

    let mut rsc = Scratch::new(n);
    rsc.depth = sc.depth + 1;
    let origcolouring = colouring.to_vec();
    let mut subcolouring = vec![0; n];
    let mut we_already_got_one = false;
    let mut ret = 0;

    for i in 0..FOUR {
        if sc.possible[best] & (1 << i) == 0 {
            continue;
        }
        rsc.possible.copy_from_slice(&sc.possible);
        subcolouring.copy_from_slice(&origcolouring);
        place_colour(graph, &mut rsc.possible, &mut subcolouring, best, i);
        let subret = map_solver(&mut rsc, graph, &mut subcolouring, difficulty);

        // More than one answer that way, or a second answer.
        if subret == 2 || (subret == 1 && we_already_got_one) {
            ret = 2;
            break;
        }
        if subret == 1 {
            colouring.copy_from_slice(&subcolouring);
            we_already_got_one = true;
            ret = 1;
        }
    }
    ret
}

/// Whether the clues have one answer still when the clue of region
/// `j` is taken away, given that they have one with it. That is what
/// `map_solver` says at the top level, where it tries everything, and
/// this says the same far sooner: any other answer must colour `j`
/// differently, so it is enough to look for a colouring with each of
/// the other three colours there, and that is done on one copy of the
/// possibilities with what was changed noted and put back, where the
/// solver copies everything and goes over the whole map at every step.
struct Uniqueness {
    possible: Vec<u8>,
    /// What a region's possibilities were before a change.
    trail: Vec<(usize, u8)>,
    /// Regions newly down to one colour, to take it from the
    /// neighbours.
    work: Vec<usize>,
    /// How many guesses the search may still make for this clue, how
    /// many it may make for any one clue, and how many it has made for
    /// them all.
    budget: usize,
    limit: usize,
    spent: usize,
}

/// How many guesses the search for another answer may make over one
/// clue, and over all the clues of a map before that drops to
/// `GUESSES_AFTER`, unless "Original generators" is on. A clue it
/// cannot settle within that stays. The search usually takes a few
/// guesses, a few hundred on an unlucky clue of a small map, and on a
/// large map now and then more than can be waited for.
const GUESSES_PER_CLUE: usize = 50_000;
const GUESSES_PER_MAP: usize = 2_000_000;
const GUESSES_AFTER: usize = 500;

impl Uniqueness {
    fn new(n: usize) -> Uniqueness {
        Uniqueness {
            possible: vec![0; n],
            trail: Vec::new(),
            work: Vec::new(),
            budget: 0,
            limit: if util::original_generators() { usize::MAX } else { GUESSES_PER_CLUE },
            spent: 0,
        }
    }

    /// Gives a region a colour and follows up everything that then
    /// has one colour left. False if some region is left with none.
    fn assign(&mut self, graph: &Graph, v: usize, bit: u8) -> bool {
        if self.possible[v] & bit == 0 {
            return false;
        }
        if self.possible[v] == bit {
            return true;
        }
        self.trail.push((v, self.possible[v]));
        self.possible[v] = bit;
        self.work.clear();
        self.work.push(v);
        while let Some(u) = self.work.pop() {
            let cu = self.possible[u];
            for &k in graph.neighbours(u) {
                let k = k as usize;
                if self.possible[k] & cu != 0 {
                    self.trail.push((k, self.possible[k]));
                    self.possible[k] &= !cu;
                    if self.possible[k] == 0 {
                        return false;
                    }
                    if self.possible[k].count_ones() == 1 {
                        self.work.push(k);
                    }
                }
            }
        }
        true
    }

    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (v, old) = self.trail.pop().expect("a change");
            self.possible[v] = old;
        }
    }

    /// Whether the possibilities as they stand allow a colouring,
    /// given that they did when the trail was at `base`. Only regions
    /// changed since then need a guess: once each of those has one
    /// colour, the rest can be as they were in the colouring there was
    /// before, since a region that has not changed has no neighbour
    /// with a new colour that it could have had itself.
    fn satisfiable(&mut self, graph: &Graph, base: usize) -> bool {
        let n = graph.n();
        // For each guess made: the region, the colours not yet tried
        // there, and where the trail was.
        let mut stack: Vec<(usize, u8, usize)> = Vec::new();
        loop {
            // A changed region with the fewest colours left, more than
            // one.
            let mut best = n;
            let mut bestc = 5;
            for &(i, _) in &self.trail[base..] {
                let c = self.possible[i].count_ones();
                if c > 1 && c < bestc {
                    best = i;
                    bestc = c;
                    if c == 2 {
                        break;
                    }
                }
            }
            if best == n {
                return true;
            }
            stack.push((best, self.possible[best], self.trail.len()));

            // The next colour to try, here or further back.
            loop {
                let Some(top) = stack.last_mut() else { return false };
                let (v, left, mark) = *top;
                if left == 0 {
                    stack.pop();
                    continue;
                }
                let bit = left & left.wrapping_neg();
                top.1 = left & !bit;
                self.undo(mark);
                if self.budget == 0 {
                    return true; // not known, so not known to be the only one
                }
                self.budget -= 1;
                if self.assign(graph, v, bit) {
                    break;
                }
            }
        }
    }

    fn unique_without(&mut self, graph: &Graph, colouring: &[i32], j: usize) -> bool {
        self.possible.fill(15);
        self.trail.clear();
        for (i, &c) in colouring.iter().enumerate() {
            if c >= 0 && i != j {
                let ok = self.assign(graph, i, 1 << c);
                assert!(ok);
            }
        }
        let mark = self.trail.len();
        self.budget = self.limit;
        let mut unique = true;
        for c in 0..FOUR {
            if c == colouring[j] {
                continue;
            }
            let found = self.assign(graph, j, 1 << c) && self.satisfiable(graph, mark);
            self.undo(mark);
            if found {
                unique = false;
                break;
            }
        }
        if self.limit != usize::MAX {
            self.spent += self.limit - self.budget;
            if self.spent > GUESSES_PER_MAP {
                self.limit = GUESSES_AFTER;
            }
        }
        unique
    }
}

// ----------------------------------------------------------------------
// Making a puzzle.

/// How many maps are made (in squares) in the hope of one that is as
/// hard as asked for, before any will do, unless "Original generators"
/// is on: a second or so of them.
const MAP_WORK: i64 = 2_000_000;

/// A map with its colouring, of which only the clues are left, and the
/// whole answer as a move.
fn generate(params: &Params, rs: &mut RandomState) -> (Vec<i32>, Vec<i32>, String) {
    let (w, h, n) = (params.w, params.h, params.n);
    let wh = w * h;
    let nu = n as usize;

    // The level a map must not be solvable below. On a map of very few
    // regions or very many for its size there may be no such puzzle,
    // and after some tries anything will do.
    let mut mindiff = params.diff;
    let mut tries = 50;

    let original = util::original_generators();
    let mut rounds = 0u32;
    loop {
        rounds += 1;
        let map = genmap(w, h, n, rs);
        let graph = Graph::new(w, h, n, &map);
        let mut colouring = if original {
            fourcolour(&graph, rs)
        } else {
            match fourcolour_within(&graph, rs, nu + COLOURING_WORK / nu) {
                Some(colouring) => colouring,
                None => fourcolour_large(&graph, rs),
            }
        };

        let mut aux = String::new();
        for (i, c) in colouring.iter().enumerate() {
            let _ = write!(aux, "{}{c}:{i}", if i > 0 { ";" } else { "S;" });
        }

        // Take the colours off one region at a time, in a random
        // order, wherever the puzzle can still be solved, but never
        // the last region of a colour, so that the player has every
        // colour to drag from.
        let mut cfreq = [0; 4];
        for &c in &colouring {
            cfreq[c as usize] += 1;
        }
        let mut regions: Vec<i32> = (0..n).collect();
        rs.shuffle(&mut regions);

        let mut sc = Scratch::new(nu);
        let mut colouring2 = vec![0; nu];
        let mut unique = Uniqueness::new(nu);
        for &j in &regions {
            let j = j as usize;
            if cfreq[colouring[j] as usize] == 1 {
                continue;
            }
            let solved = if params.diff == DIFF_RECURSE {
                unique.unique_without(&graph, &colouring, j)
            } else {
                colouring2.copy_from_slice(&colouring);
                colouring2[j] = -1;
                let solveret = map_solver(&mut sc, &graph, &mut colouring2, params.diff);
                assert!(solveret >= 0);
                solveret == 1
            };
            if solved {
                cfreq[colouring[j] as usize] -= 1;
                colouring[j] = -1;
            }
        }

        // It must be at least as hard as asked for, and not already
        // finished (which a solver that does nothing at all finds
        // out).
        colouring2.copy_from_slice(&colouring);
        if map_solver(&mut sc, &graph, &mut colouring2, mindiff - 1) == 1 {
            if mindiff > 0 {
                if n < 9 || n > 2 * wh / 3 {
                    if tries <= 0 {
                        mindiff = 0;
                    }
                    tries -= 1;
                } else if !original && rounds as i64 * wh as i64 > MAP_WORK {
                    // (The C gives up only on the maps above. On
                    // others, mostly small ones, a puzzle of the level
                    // asked for can be one map in a hundred thousand,
                    // or not exist.)
                    mindiff = 0;
                }
            }
            continue;
        }
        return (map, colouring, aux);
    }
}

/// The description of a map and its clues: the lengths of the runs of
/// borders and of no borders, along the edges between rows and then
/// between columns, and the clues with the gaps between them.
fn encode(params: &Params, map: &[i32], colouring: &[i32]) -> String {
    let (w, h) = (params.w, params.h);
    let mut ret = String::new();

    // (A run of no border to begin with, so that there is an `a` if
    // the first edge is a border.)
    let mut run = 1u8;
    let mut pv = false;
    for i in 0..w * (h - 1) + (w - 1) * h {
        let (x, y, dx, dy) = if i < w * (h - 1) {
            (i % w, i / w, 0, 1)
        } else {
            ((i - w * (h - 1)) / h, (i - w * (h - 1)) % h, 1, 0)
        };
        let v = map[(y * w + x) as usize] != map[((y + dy) * w + (x + dx)) as usize];
        if pv != v {
            ret.push((b'a' - 1 + run) as char);
            run = 1;
            pv = v;
        } else {
            // `z` is a run of 25 that goes on.
            if run == 25 {
                ret.push('z');
                run = 0;
            }
            run += 1;
        }
    }
    ret.push((b'a' - 1 + run) as char);
    ret.push(',');

    let mut run = 0u8;
    for &c in colouring {
        if c < 0 {
            // (Here `z` is 26.)
            if run == 26 {
                ret.push('z');
                run = 0;
            }
            run += 1;
        } else {
            if run > 0 {
                ret.push((b'a' - 1 + run) as char);
            }
            ret.push((b'0' + c as u8) as char);
            run = 0;
        }
    }
    if run > 0 {
        ret.push((b'a' - 1 + run) as char);
    }
    ret
}

/// Reads the borders of a description: the region of each square, and
/// what is left of the text.
fn parse_edge_list<'a>(params: &Params, desc: &'a [u8]) -> Result<(Vec<i32>, &'a [u8]), &'static CStr> {
    let (w, h, n) = (params.w, params.h, params.n);
    let wh = w * h;
    let mut dsf = Dsf::new(wh as usize);
    let mut pos = -1;
    let mut state = false;
    let mut p = desc;

    // Squares with no border between them are of one region.
    while let Some(&ch) = p.first() {
        if ch == b',' {
            break;
        }
        if !ch.is_ascii_lowercase() {
            return Err(c"Unexpected character in edge list");
        }
        let k = if ch == b'z' { 25 } else { (ch - b'a') as i32 + 1 };
        for _ in 0..k {
            let (x, y, dx, dy);
            if pos < 0 {
                pos += 1;
                continue;
            } else if pos < w * (h - 1) {
                (x, y, dx, dy) = (pos % w, pos / w, 0, 1);
            } else if pos < 2 * wh - w - h {
                (x, y, dx, dy) = ((pos - w * (h - 1)) / h, (pos - w * (h - 1)) % h, 1, 0);
            } else {
                return Err(c"Too much data in edge list");
            }
            if !state {
                dsf.merge((y * w + x) as usize, ((y + dy) * w + (x + dx)) as usize);
            }
            pos += 1;
        }
        if ch != b'z' {
            state = !state;
        }
        p = &p[1..];
    }
    assert!(pos <= 2 * wh - w - h);
    if pos < 2 * wh - w - h {
        return Err(c"Too little data in edge list");
    }

    // The regions are numbered in the order they are met.
    let mut map = vec![-1; wh as usize];
    let mut count = 0;
    for i in 0..wh as usize {
        let k = dsf.canonify(i);
        if map[k] < 0 {
            map[k] = count;
            count += 1;
        }
        map[i] = map[k];
    }
    if count != n {
        return Err(c"Edge list defines the wrong number of regions");
    }
    Ok((map, p))
}

// ----------------------------------------------------------------------
// The game.

/// What does not change in the course of a game.
struct Map {
    /// The region of each quarter of each square: four grids, for the
    /// top, bottom, left and right quarters.
    map: Vec<i32>,
    graph: Graph,
    immutable: Vec<bool>,
    /// A point on each border, for the mark of an error, in half
    /// squares,
    edgex: Vec<i32>,
    edgey: Vec<i32>,
    /// and one in each region, for its label.
    regionx: Vec<i32>,
    regiony: Vec<i32>,
}

#[derive(Clone)]
pub struct State {
    p: Params,
    map: Rc<Map>,
    /// The colour of each region, or -1.
    colouring: Vec<i32>,
    /// The colours pencilled on each, as bits.
    pencil: Vec<i32>,
    completed: bool,
    cheated: bool,
}

fn new_game(params: &Params, desc: &[u8]) -> State {
    let (w, h, n) = (params.w, params.h, params.n);
    let wh = (w * h) as usize;
    let nu = n as usize;

    let (first, rest) = parse_edge_list(params, desc).expect("a validated description");
    let graph = Graph::new(w, h, n, &first);
    let ngraph = graph.nedges();
    let mut map = Vec::with_capacity(wh * 4);
    for _ in 0..4 {
        map.extend_from_slice(&first);
    }

    assert!(rest.first() == Some(&b','));
    let mut colouring = vec![-1; nu];
    let mut immutable = vec![false; nu];
    let mut pos = 0;
    for &ch in &rest[1..] {
        if ch.is_ascii_digit() {
            colouring[pos] = (ch - b'0') as i32;
            immutable[pos] = true;
            pos += 1;
        } else {
            assert!(ch.is_ascii_lowercase());
            pos += (ch - b'a') as usize + 1;
        }
    }
    assert!(pos == nu);

    // Jagged borders are smoothed by cutting squares across a
    // diagonal: a square of one of two regions, with one of them on
    // two of its sides and the other on the other two.
    {
        let mut rs = RandomState::new(desc);
        let mut squares: Vec<i32> = (0..wh as i32).collect();
        rs.shuffle(&mut squares);

        loop {
            let mut done_something = false;
            for &sq in &squares {
                let (x, y) = (sq % w, sq / w);
                let at = |x: i32, y: i32| (y * w + x) as usize;
                let c = map[at(x, y)];
                if x == 0 || x == w - 1 || y == 0 || y == h - 1 {
                    continue;
                }
                if map[TE * wh + at(x, y)] != map[BE * wh + at(x, y)] {
                    continue;
                }
                let tc = map[BE * wh + at(x, y - 1)];
                let bc = map[TE * wh + at(x, y + 1)];
                let lc = map[RE * wh + at(x - 1, y)];
                let rc = map[LE * wh + at(x + 1, y)];
                if tc != bc && (tc == c || bc == c) && ((lc == tc && rc == bc) || (lc == bc && rc == tc)) {
                    map[TE * wh + at(x, y)] = tc;
                    map[BE * wh + at(x, y)] = bc;
                    map[LE * wh + at(x, y)] = lc;
                    map[RE * wh + at(x, y)] = rc;
                    done_something = true;
                }
            }
            if !done_something {
                break;
            }
        }
    }

    // A point for each border and one for each region: of the places
    // it could be, the nearest to the average of them all. (In half
    // squares, since the middle of an edge is at a half.)
    let total = ngraph + nu;
    let mut ax = vec![0.0f32; total];
    let mut ay = vec![0.0f32; total];
    let mut an = vec![0i32; total];
    let mut bestx = vec![-1; total];
    let mut besty = vec![-1; total];
    let mut best = vec![(2 * (w + h) + 1) as f32; total];

    for pass in 0..2 {
        for y in 0..h {
            for x in 0..w {
                let at = |x: i32, y: i32| (y * w + x) as usize;
                // Each is two regions (or one twice) and a place.
                let mut found: [(i32, i32, i32, i32); 5] = [(0, 0, 0, 0); 5];
                let mut en = 0;
                let mut add = |ea: i32, eb: i32, ex: i32, ey: i32| {
                    found[en] = (ea, eb, ex, ey);
                    en += 1;
                };

                if x + 1 < w {
                    // The edge on the right,
                    add(map[RE * wh + at(x, y)], map[LE * wh + at(x + 1, y)], (x + 1) * 2, y * 2 + 1);
                }
                if y + 1 < h {
                    // the one below,
                    add(map[BE * wh + at(x, y)], map[TE * wh + at(x, y + 1)], x * 2 + 1, (y + 1) * 2);
                }
                // the diagonal,
                add(map[TE * wh + at(x, y)], map[BE * wh + at(x, y)], x * 2 + 1, y * 2 + 1);

                if x + 1 < w && y + 1 < h {
                    // and the corner at the bottom right.
                    let oct = [
                        map[RE * wh + at(x, y)],
                        map[LE * wh + at(x + 1, y)],
                        map[BE * wh + at(x + 1, y)],
                        map[TE * wh + at(x + 1, y + 1)],
                        map[LE * wh + at(x + 1, y + 1)],
                        map[RE * wh + at(x, y + 1)],
                        map[TE * wh + at(x, y + 1)],
                        map[BE * wh + at(x, y)],
                    ];
                    let mut othercol = -1;
                    let mut nchanges = 0;
                    let mut i = 0;
                    while i < 8 {
                        if oct[i] != oct[0] {
                            if othercol < 0 {
                                othercol = oct[i];
                            } else if othercol != oct[i] {
                                break; // three regions meet here
                            }
                        }
                        if oct[i] != oct[(i + 1) & 7] {
                            nchanges += 1;
                        }
                        i += 1;
                    }
                    // Two regions, each in one piece round the corner:
                    // a place on their border.
                    if i == 8 && othercol >= 0 && nchanges == 2 {
                        add(oct[0], othercol, (x + 1) * 2, (y + 1) * 2);
                    }
                    // One region: a place inside it.
                    if othercol < 0 {
                        add(oct[0], oct[0], (x + 1) * 2, (y + 1) * 2);
                    }
                }

                for &(ea, eb, ex, ey) in &found[..en] {
                    let (emin, emax) = (ea.min(eb), ea.max(eb));
                    let gindex = if emin != emax {
                        graph.edge_index(emin as usize, emax as usize).expect("an edge of the graph")
                    } else {
                        ngraph + emin as usize
                    };
                    if pass == 0 {
                        ax[gindex] += ex as f32;
                        ay[gindex] += ey as f32;
                        an[gindex] += 1;
                    } else {
                        assert!(an[gindex] > 0);
                        let dx = ex as f32 - ax[gindex];
                        let dy = ey as f32 - ay[gindex];
                        let d = unsafe { sys::sqrt((dx * dx + dy * dy) as f64) } as f32;
                        if d < best[gindex] {
                            best[gindex] = d;
                            bestx[gindex] = ex;
                            besty[gindex] = ey;
                        }
                    }
                }
            }
        }
        if pass == 0 {
            for i in 0..total {
                if an[i] > 0 {
                    ax[i] /= an[i] as f32;
                    ay[i] /= an[i] as f32;
                }
            }
        }
    }

    let mut edgex = bestx[..ngraph].to_vec();
    let mut edgey = besty[..ngraph].to_vec();
    let regionx = bestx[ngraph..].to_vec();
    let regiony = besty[ngraph..].to_vec();
    // The places were found for each border one way round only.
    for i in 0..ngraph {
        if edgex[i] < 0 {
            let (from, to) = (graph.from(i), graph.adj[i] as usize);
            let iprime = graph.edge_index(to, from).expect("the edge the other way");
            assert!(edgex[iprime] >= 0);
            edgex[i] = edgex[iprime];
            edgey[i] = edgey[iprime];
        }
    }

    State {
        p: *params,
        map: Rc::new(Map { map, graph, immutable, edgex, edgey, regionx, regiony }),
        colouring,
        pencil: vec![0; nu],
        completed: false,
        cheated: false,
    }
}

const FLASH_CYCLIC: i32 = 0;
const FLASH_EACH_TO_WHITE: i32 = 1;
const FLASH_ALL_TO_WHITE: i32 = 2;

pub struct Ui {
    /// -2 with no drag going on; a colour being dragged; or -1 for a
    /// blank, which may have pencil marks with it.
    drag_colour: i32,
    drag_pencil: i32,
    dragx: i32,
    dragy: i32,
    show_labels: i32,
    large_stipples: bool,
    cur_x: i32,
    cur_y: i32,
    cur_lastmove: i32,
    cur_visible: bool,
    cur_moved: bool,
    flash_type: i32,
}

pub struct DrawState {
    tilesize: i32,
    drawn: Vec<u32>,
    todraw: Vec<u32>,
    started: bool,
    dragx: i32,
    dragy: i32,
    drag_visible: bool,
    bl: Option<Blitter>,
}

const ERR_BASE: u32 = 0x0080_0000;
const ERR_MASK: u32 = 0xFF80_0000;
const PENCIL_T_BASE: u32 = 0x0008_0000;
const PENCIL_B_BASE: u32 = 0x0000_8000;
const PENCIL_MASK: u32 = 0x007F_8000;
const SHOW_REG_LAB: u32 = 0x0000_4000;
const SHOW_COL_LAB: u32 = 0x0000_2000;
const SHOW_LAB_MASK: u32 = 0x0000_6000;

impl DrawState {
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.tilesize
    }

    fn fromcoord(&self, x: i32) -> i32 {
        x / self.tilesize - 1
    }
}

/// A nudge to the place of the keyboard cursor in its square, the way
/// it last moved, so that a small region with only a corner of the
/// square can be picked.
fn epsilon_x(button: i32) -> i32 {
    match button {
        ffi::CURSOR_RIGHT => 1,
        ffi::CURSOR_LEFT => -1,
        _ => 0,
    }
}

fn epsilon_y(button: i32) -> i32 {
    match button {
        ffi::CURSOR_DOWN => 1,
        ffi::CURSOR_UP => -1,
        _ => 0,
    }
}

/// The region at a point of a square, given from the middle of it; -1
/// off the map.
fn region_from_logical_coords(state: &State, tx: i32, ty: i32, x_eps: i32, y_eps: i32) -> i32 {
    let (w, h) = (state.p.w, state.p.h);
    if tx < 0 || tx >= w || ty < 0 || ty >= h {
        return -1;
    }
    let quadrant = match 2 * (x_eps > y_eps) as i32 + (-x_eps > y_eps) as i32 {
        0 => BE,
        1 => LE,
        2 => RE,
        _ => TE,
    };
    state.map.map[quadrant * (w * h) as usize + (ty * w + tx) as usize]
}

fn region_from_coords(state: &State, ds: &DrawState, x: i32, y: i32) -> i32 {
    let ts = ds.tilesize;
    let (tx, ty) = (ds.fromcoord(x), ds.fromcoord(y));
    region_from_logical_coords(state, tx, ty, x - ds.coord(tx) - ts / 2, y - ds.coord(ty) - ts / 2)
}

fn region_from_ui_cursor(state: &State, ui: &Ui) -> i32 {
    assert!(ui.cur_visible);
    region_from_logical_coords(
        state,
        ui.cur_x,
        ui.cur_y,
        epsilon_x(ui.cur_lastmove),
        epsilon_y(ui.cur_lastmove),
    )
}

fn is_cursor_select(button: i32) -> bool {
    button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2
}

/// The end of a drag, on a region.
fn drag_dropped(state: &State, ui: &mut Ui, r: i32, alt_button: bool) -> Move {
    let mut c = ui.drag_colour;
    let mut p = ui.drag_pencil;

    // The drag is over, whatever comes of it.
    ui.drag_colour = -2;

    if r < 0 {
        return Move::UiUpdate; // off the map
    }
    let ru = r as usize;
    if state.map.immutable[ru] {
        return Move::UiUpdate;
    }
    if state.colouring[ru] == c && state.pencil[ru] == p {
        return Move::UiUpdate; // as it is already
    }

    if alt_button {
        if state.colouring[ru] >= 0 {
            return Move::UiUpdate; // no pencil on a coloured region
        } else if c >= 0 {
            // A colour dragged with the other button turns its pencil
            // mark on or off.
            p = state.pencil[ru] ^ (1 << c);
            c = -1;
        }
        // (And a blank dragged with it is as with the first button.)
    }

    let mut buf = String::new();
    let mut oldp = state.pencil[ru];
    if c != state.colouring[ru] {
        let ch = if c < 0 { 'C' } else { (b'0' + c as u8) as char };
        let _ = write!(buf, ";{ch}:{r}");
        if c >= 0 {
            oldp = 0;
        }
    }
    if p != oldp {
        for i in 0..FOUR {
            if (oldp ^ p) & (1 << i) != 0 {
                let _ = write!(buf, ";p{i}:{r}");
            }
        }
    }
    Move::Make(buf[1..].into())
}

fn draw_error(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32) {
    let ts = ds.tilesize;
    // A diamond,
    let coords = [x - ts * 2 / 5, y, x, y - ts * 2 / 5, x + ts * 2 / 5, y, x, y + ts * 2 / 5];
    dr.polygon(&coords, COL_ERROR, COL_GRID);

    // with an exclamation mark in it, drawn by hand because text comes
    // out off centre.
    let xext = ts / 16;
    let yext = ts * 2 / 5 - (xext * 2 + 2);
    dr.rect(x - xext, y - yext, xext * 2 + 1, yext * 2 + 1 - (xext * 3), COL_ERRTEXT);
    dr.rect(x - xext, y + yext - xext * 2 + 1, xext * 2 + 1, xext * 2, COL_ERRTEXT);
}

fn draw_square(
    dr: &mut Drawing,
    ds: &DrawState,
    state: &State,
    x: i32,
    y: i32,
    mut v: u32,
    large_stipples: bool,
) {
    let (w, h) = (state.p.w, state.p.h);
    let wh = (w * h) as usize;
    let map = &state.map;
    let ts = ds.tilesize;
    let at = |x: i32, y: i32| (y * w + x) as usize;
    let here = at(x, y);
    let (cx, cy) = (ds.coord(x), ds.coord(y));

    let errs = v & ERR_MASK;
    v &= !ERR_MASK;
    let pencil = v & PENCIL_MASK;
    v &= !PENCIL_MASK;
    let show_labels = v & SHOW_LAB_MASK;
    v &= !SHOW_LAB_MASK;
    let tv = (v / FIVE as u32) as i32;
    let bv = (v % FIVE as u32) as i32;
    let colour_of = |v: i32| if v == FOUR { COL_BACKGROUND } else { COL_0 + v };

    dr.clip(cx, cy, ts, ts);

    dr.rect(cx, cy, ts, ts, colour_of(tv));
    // The other half of a square cut across.
    if map.map[TE * wh + here] != map.map[BE * wh + here] {
        let x2 =
            if map.map[LE * wh + here] == map.map[TE * wh + here] { ds.coord(x + 1) + 1 } else { cx - 1 };
        let coords = [cx - 1, ds.coord(y + 1) + 1, x2, cy - 1, ds.coord(x + 1) + 1, ds.coord(y + 1) + 1];
        dr.polygon(&coords, colour_of(bv), COL_GRID);
    }

    // Pencil marks, in a pattern of four in each half.
    for yo in 0..4 {
        for xo in 0..4 {
            let te = map.map[TE * wh + here];
            let e = if yo < xo && yo < 3 - xo {
                TE
            } else if yo > xo && yo > 3 - xo {
                BE
            } else if xo < 2 {
                LE
            } else {
                RE
            };
            let ee = map.map[e * wh + here];

            if xo != (yo * 2 + 1) % 5 {
                continue;
            }
            let c = yo;
            if pencil & ((if ee == te { PENCIL_T_BASE } else { PENCIL_B_BASE }) << c) == 0 {
                continue;
            }
            // Not on a diagonal that is drawn.
            if yo == xo && map.map[TE * wh + here] != map.map[LE * wh + here] {
                continue;
            }
            if yo == 3 - xo && map.map[TE * wh + here] != map.map[RE * wh + here] {
                continue;
            }
            dr.circle(
                cx + (xo + 1) * ts / 5,
                cy + (yo + 1) * ts / 5,
                if large_stipples { ts / 4 } else { ts / 7 },
                COL_0 + c,
                COL_0 + c,
            );
        }
    }

    // The borders on the left and the top, and the corner between.
    if x <= 0 || map.map[RE * wh + at(x - 1, y)] != map.map[LE * wh + here] {
        dr.rect(cx, cy, 1, ts, COL_GRID);
    }
    if y <= 0 || map.map[BE * wh + at(x, y - 1)] != map.map[TE * wh + here] {
        dr.rect(cx, cy, ts, 1, COL_GRID);
    }
    if x <= 0
        || y <= 0
        || map.map[RE * wh + at(x - 1, y - 1)] != map.map[TE * wh + here]
        || map.map[BE * wh + at(x - 1, y - 1)] != map.map[LE * wh + here]
    {
        dr.rect(cx, cy, 1, 1, COL_GRID);
    }

    for yo in 0..3 {
        for xo in 0..3 {
            if errs & (ERR_BASE << (yo * 3 + xo)) != 0 {
                draw_error(dr, ds, (cx * 2 + ts * xo) / 2, (cy * 2 + ts * yo) / 2);
            }
        }
    }

    // The number of a region, or the letters of its colours.
    if show_labels != 0 {
        let mut oldj = -1;
        for i in 0..2 {
            let j = map.map[(if i != 0 { BE } else { TE }) * wh + here];
            if oldj == j {
                continue;
            }
            oldj = j;

            let xo = map.regionx[j as usize] - 2 * x;
            let yo = map.regiony[j as usize] - 2 * y;
            if (0..=2).contains(&xo) && (0..=2).contains(&yo) {
                let mc = if i != 0 { bv } else { tv };
                let mut buf = String::new();
                if show_labels == SHOW_COL_LAB {
                    for c in 0..FOUR {
                        if mc == c {
                            buf.push((b'A' + c as u8) as char);
                        } else if pencil & ((if i != 0 { PENCIL_B_BASE } else { PENCIL_T_BASE }) << c) != 0 {
                            buf.push((b'a' + c as u8) as char);
                        }
                    }
                } else if show_labels == SHOW_REG_LAB {
                    let _ = write!(buf, "{j}");
                }
                let mut sz = 3 * ts / 5;
                let len = buf.len();
                if len > 2 {
                    sz = (sz as f64 * 2.0 / len as f64) as i32;
                }
                dr.text(
                    (cx * 2 + ts * xo) / 2,
                    (cy * 2 + ts * yo) / 2,
                    ffi::FONT_VARIABLE,
                    sz,
                    ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
                    if mc == FOUR { COL_GRID } else { COL_TEXT_ON_FILLED },
                    &buf,
                );
            }
        }
    }

    dr.unclip();
    dr.update(cx, cy, ts, ts);
}

fn flash_length(ui: &Ui) -> f32 {
    if ui.flash_type == FLASH_EACH_TO_WHITE {
        0.50
    } else {
        0.30
    }
}

pub struct MapGame;

impl Game for MapGame {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Map";
    const WINHELP_TOPIC: &'static CStr = c"games.map";
    const HTMLHELP_TOPIC: &'static CStr = c"map";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = 20;
    const WANTS_STATUSBAR: bool = false;
    const HAS_PREFS: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        Params { w: 20, h: 15, n: 30, diff: DIFF_NORMAL }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = *PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{}, {} regions, {}", p.w, p.h, p.n, DIFFNAMES[p.diff as usize]), p))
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
            while p.first().is_some_and(|&c| c == b'.' || c.is_ascii_digit()) {
                p = &p[1..];
            }
        } else if params.h > 0 && params.w > 0 && params.w <= i32::MAX / params.h {
            params.n = params.w * params.h / 8;
        }
        if p.first() == Some(&b'd') {
            if let Some(i) = p.get(1).and_then(|c| DIFFCHARS.iter().position(|d| d == c)) {
                params.diff = i as i32;
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}n{}", params.w, params.h, params.n);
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
            ConfigItem::String { name: c"Regions", kw: None, value: format!("{}", params.n) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Normal:Hard:Unreasonable",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), n: atoi(cfg.string(2)), diff: cfg.choice(3) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must be at least two");
        }
        if params.w > i32::MAX / 2 / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.n < 5 {
            return Some(c"Must have at least five regions");
        }
        if params.n > params.w * params.h {
            return Some(c"Too many regions to fit in grid");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (map, colouring, aux) = generate(params, rs);
        NewDesc { desc: encode(params, &map, &colouring), aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let rest = match parse_edge_list(params, desc) {
            Ok((_, rest)) => rest,
            Err(e) => return Some(e),
        };
        if rest.first() != Some(&b',') {
            return Some(c"Expected comma before clue list");
        }
        let mut area = 0i64;
        for &ch in &rest[1..] {
            if (b'0'..b'0' + FOUR as u8).contains(&ch) {
                area += 1;
            } else if ch.is_ascii_lowercase() {
                area += (ch - b'a') as i64 + 1;
            } else {
                return Some(c"Unexpected character in clue list");
            }
        }
        match area.cmp(&(params.n as i64)) {
            core::cmp::Ordering::Less => Some(c"Too little data in clue list"),
            core::cmp::Ordering::Greater => Some(c"Too much data in clue list"),
            core::cmp::Ordering::Equal => None,
        }
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        new_game(params, desc)
    }

    fn solve(state: &State, curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if let Some(aux) = aux {
            return Ok(String::from_utf8_lossy(aux).into_owned());
        }
        let n = state.map.graph.n();
        let mut colouring = state.colouring.clone();
        let mut sc = Scratch::new(n);
        match map_solver(&mut sc, &state.map.graph, &mut colouring, DIFFCOUNT - 1) {
            1 => {}
            0 => return Err(c"Puzzle is inconsistent"),
            _ => return Err(c"Unable to find a unique solution for this puzzle"),
        }
        let mut ret = String::from("S");
        for i in 0..n {
            assert!(colouring[i] >= 0);
            if colouring[i] == curr.colouring[i] {
                continue;
            }
            assert!(!state.map.immutable[i]);
            let _ = write!(ret, ";{}:{i}", colouring[i]);
        }
        Ok(ret)
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Choices {
                name: c"Victory flash effect",
                kw: Some(c"flash-type"),
                names: c":Cyclic:Each to white:All to white",
                kws: Some(c":cyclic:each-white:all-white"),
                selected: ui.flash_type,
            },
            ConfigItem::Choices {
                name: c"Label regions",
                kw: Some(c"show-labels"),
                names: c":None:Region labels:Colour labels",
                kws: Some(c":none:regions:colours"),
                selected: ui.show_labels,
            },
            ConfigItem::Choices {
                name: c"Display style for stipple marks",
                kw: Some(c"stipple-style"),
                names: c":Small:Large",
                kws: Some(c":small:large"),
                selected: ui.large_stipples as i32,
            },
        ]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.flash_type = cfg.choice(PREF_FLASH_TYPE);
        ui.show_labels = cfg.choice(PREF_SHOW_NUMBERS);
        ui.large_stipples = cfg.choice(PREF_STIPPLE_STYLE) != 0;
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // (An old way to ask for the other flash: the variable set to
        // anything.)
        let alternative = unsafe { ffi::getenv_bool(c"MAP_ALTERNATIVE_FLASH".as_ptr(), -1) } != -1;
        Ui {
            drag_colour: -2,
            drag_pencil: 0,
            dragx: -1,
            dragy: -1,
            show_labels: NO_LABELS,
            large_stipples: false,
            cur_x: 0,
            cur_y: 0,
            cur_lastmove: 0,
            cur_visible: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
            cur_moved: false,
            flash_type: if alternative { FLASH_EACH_TO_WHITE } else { FLASH_CYCLIC },
        }
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        let keys = vec![
            KeyLabel { label: Some(String::from("Regions")), button: b'L' as i32, needs_arrows: false },
            KeyLabel { label: Some(String::from("Colours")), button: b'C' as i32, needs_arrows: false },
        ];
        (keys, ffi::ANDROID_ARROWS_LEFT_RIGHT)
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if is_cursor_select(button) && ui.cur_visible {
            if ui.drag_colour == -2 {
                return c"Pick";
            }
            let r = region_from_ui_cursor(state, ui) as usize;
            if state.map.immutable[r] {
                return c"Cancel";
            }
            if !ui.cur_moved {
                return if ui.drag_pencil != 0 { c"Cancel" } else { c"Clear" };
            }
            if button == ffi::CURSOR_SELECT2 {
                if state.colouring[r] >= 0 {
                    return c"Cancel";
                }
                if ui.drag_colour >= 0 {
                    return c"Stipple";
                }
            }
            if ui.drag_pencil != 0 {
                return c"Stipple";
            }
            return if ui.drag_colour >= 0 { c"Fill" } else { c"Clear" };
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
        // The numbers of the regions, or the letters of the colours.
        if button == b'l' as i32 || button == b'L' as i32 {
            ui.show_labels = if ui.show_labels == REGION_LABELS { NO_LABELS } else { REGION_LABELS };
            return Move::UiUpdate;
        }
        if button == b'c' as i32 || button == b'C' as i32 {
            ui.show_labels = if ui.show_labels == COLOUR_LABELS { NO_LABELS } else { COLOUR_LABELS };
            return Move::UiUpdate;
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            move_cursor(button, &mut ui.cur_x, &mut ui.cur_y, state.p.w, state.p.h, false, None);
            ui.cur_visible = true;
            ui.cur_moved = true;
            ui.cur_lastmove = button;
            return Move::UiUpdate;
        }
        if is_cursor_select(button) {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            if ui.drag_colour == -2 {
                // Pick up what is under the cursor.
                let r = region_from_ui_cursor(state, ui);
                if r >= 0 {
                    ui.drag_colour = state.colouring[r as usize];
                    ui.drag_pencil = if ui.drag_colour >= 0 { 0 } else { state.pencil[r as usize] };
                } else {
                    ui.drag_colour = -1;
                    ui.drag_pencil = 0;
                }
                ui.cur_moved = false;
                return Move::UiUpdate;
            }
            // Drop it; where it was picked up, that clears the region.
            if !ui.cur_moved {
                ui.drag_colour = -1;
            }
            let r = region_from_ui_cursor(state, ui);
            return drag_dropped(state, ui, r, button == ffi::CURSOR_SELECT2);
        }

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let r = region_from_coords(state, ds.expect("a drawstate"), x, y);
            if r >= 0 {
                ui.drag_colour = state.colouring[r as usize];
                ui.drag_pencil = state.pencil[r as usize];
                if ui.drag_colour >= 0 {
                    ui.drag_pencil = 0;
                }
            } else {
                ui.drag_colour = -1;
                ui.drag_pencil = 0;
            }
            ui.dragx = x;
            ui.dragy = y;
            ui.cur_visible = false;
            return Move::UiUpdate;
        }

        if (button == ffi::LEFT_DRAG || button == ffi::RIGHT_DRAG) && ui.drag_colour > -2 {
            ui.dragx = x;
            ui.dragy = y;
            return Move::UiUpdate;
        }

        if (button == ffi::LEFT_RELEASE || button == ffi::RIGHT_RELEASE) && ui.drag_colour > -2 {
            let r = region_from_coords(state, ds.expect("a drawstate"), x, y);
            return drag_dropped(state, ui, r, button == ffi::RIGHT_RELEASE);
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let n = state.p.n;
        let mut ret = state.clone();
        let mut p = mv;

        while !p.is_empty() {
            let mut pencil = false;
            let mut c = p[0];
            if c == b'p' {
                pencil = true;
                p = &p[1..];
                c = p.first().copied().unwrap_or(0);
            }
            // A colour (or `C` for none) and the region it goes on.
            let target = if c == b'C' || (b'0'..b'0' + FOUR as u8).contains(&c) {
                p[1..].strip_prefix(b":").and_then(scan_int).filter(|&(k, _)| k >= 0 && k < n)
            } else {
                None
            };
            if let Some((k, rest)) = target {
                p = rest;
                let k = k as usize;
                if pencil {
                    if ret.colouring[k] >= 0 {
                        return None;
                    }
                    if c == b'C' {
                        ret.pencil[k] = 0;
                    } else {
                        ret.pencil[k] ^= 1 << (c - b'0');
                    }
                } else {
                    ret.colouring[k] = if c == b'C' { -1 } else { (c - b'0') as i32 };
                    ret.pencil[k] = 0;
                }
            } else if p.first() == Some(&b'S') {
                p = &p[1..];
                ret.cheated = true;
            } else {
                return None;
            }

            match p.first() {
                Some(&b';') => p = &p[1..],
                Some(_) => return None,
                None => {}
            }
        }

        if !ret.completed {
            let graph = &ret.map.graph;
            let ok = ret.colouring.iter().all(|&c| c >= 0)
                && (0..graph.n()).all(|j| {
                    graph.neighbours(j).iter().all(|&k| ret.colouring[j] != ret.colouring[k as usize])
                });
            if ok {
                ret.completed = true;
            }
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (params.w * tilesize + 2 * tilesize + 1, params.h * tilesize + 2 * tilesize + 1)
    }

    fn set_size(dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
        assert!(ds.bl.is_none());
        ds.bl = Some(dr.blitter_new(tilesize + 3, tilesize + 3));
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0; 3 * NCOLOURS];
        ret[..3].copy_from_slice(&fe.default_colour());
        // (Grid and text on a colour are black.)
        let map_colours: [[f32; 3]; 4] =
            [[0.627, 0.157, 0.133], [0.290, 0.698, 0.290], [0.322, 0.690, 0.788], [0.710, 0.698, 0.098]];
        for (i, c) in map_colours.iter().enumerate() {
            ret[(COL_0 as usize + i) * 3..][..3].copy_from_slice(c);
        }
        ret[COL_ERROR as usize * 3..][..3].copy_from_slice(&[1.0, 0.0, 0.0]);
        ret[COL_ERRTEXT as usize * 3..][..3].copy_from_slice(&[1.0, 1.0, 1.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let wh = (state.p.w * state.p.h) as usize;
        DrawState {
            tilesize: 0,
            drawn: vec![0xFFFF; wh],
            todraw: vec![0; wh],
            started: false,
            dragx: -1,
            dragy: -1,
            drag_visible: false,
            bl: None,
        }
    }

    fn free_drawstate(dr: &mut Drawing, ds: DrawState) {
        if let Some(bl) = ds.bl {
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
        let (w, h) = (state.p.w, state.p.h);
        let wh = (w * h) as usize;
        let ts = ds.tilesize;
        let map = &state.map;

        if ds.drag_visible {
            let bl = ds.bl.as_ref().expect("a blitter");
            dr.blitter_load(bl, ds.dragx, ds.dragy);
            dr.update(ds.dragx, ds.dragy, ts + 3, ts + 3);
            ds.drag_visible = false;
        }

        if !ds.started {
            dr.rect(ds.coord(0), ds.coord(0), w * ts + 1, h * ts + 1, COL_GRID);
            dr.update(ds.coord(0), ds.coord(0), w * ts + 1, h * ts + 1);
            ds.started = true;
        }

        let flash = if flash_time != 0.0 {
            if ui.flash_type == FLASH_EACH_TO_WHITE {
                (flash_time * FOUR as f32 / flash_length(ui)) as i32
            } else {
                1 + (flash_time * 3.0 / flash_length(ui)) as i32
            }
        } else {
            -1
        };

        for i in 0..wh {
            let (tr, br) = (map.map[TE * wh + i] as usize, map.map[BE * wh + i] as usize);
            let mut tv = state.colouring[tr];
            let mut bv = state.colouring[br];
            if tv < 0 {
                tv = FOUR;
            }
            if bv < 0 {
                bv = FOUR;
            }

            if flash >= 0 {
                if ui.flash_type == FLASH_EACH_TO_WHITE {
                    if tv == flash {
                        tv = FOUR;
                    }
                    if bv == flash {
                        bv = FOUR;
                    }
                } else if ui.flash_type == FLASH_ALL_TO_WHITE {
                    if flash % 2 != 0 {
                        tv = FOUR;
                        bv = FOUR;
                    }
                } else {
                    if tv != FOUR {
                        tv = (tv + flash) % FOUR;
                    }
                    if bv != FOUR {
                        bv = (bv + flash) % FOUR;
                    }
                }
            }

            let mut v = (tv * FIVE + bv) as u32;
            for c in 0..FOUR {
                if state.colouring[tr] < 0 && state.pencil[tr] & (1 << c) != 0 {
                    v |= PENCIL_T_BASE << c;
                }
                if state.colouring[br] < 0 && state.pencil[br] & (1 << c) != 0 {
                    v |= PENCIL_B_BASE << c;
                }
            }
            if ui.show_labels == REGION_LABELS {
                v |= SHOW_REG_LAB;
            } else if ui.show_labels == COLOUR_LABELS {
                v |= SHOW_COL_LAB;
            }
            ds.todraw[i] = v;
        }

        // The marks on borders with the same colour on both sides.
        let graph = &map.graph;
        for v1 in 0..graph.n() {
            for i in graph.range(v1) {
                let v2 = graph.adj[i] as usize;
                if state.colouring[v1] < 0 || state.colouring[v2] < 0 {
                    continue;
                }
                if state.colouring[v1] != state.colouring[v2] {
                    continue;
                }
                let (mut x, mut y) = (map.edgex[i], map.edgey[i]);
                let (xo, yo) = (x % 2, y % 2);
                x /= 2;
                y /= 2;
                let at = |x: i32, y: i32| (y * w + x) as usize;

                ds.todraw[at(x, y)] |= ERR_BASE << (yo * 3 + xo);
                if xo == 0 {
                    assert!(x > 0);
                    ds.todraw[at(x - 1, y)] |= ERR_BASE << (yo * 3 + 2);
                }
                if yo == 0 {
                    assert!(y > 0);
                    ds.todraw[at(x, y - 1)] |= ERR_BASE << (2 * 3 + xo);
                }
                if xo == 0 && yo == 0 {
                    assert!(x > 0 && y > 0);
                    ds.todraw[at(x - 1, y - 1)] |= ERR_BASE << (2 * 3 + 2);
                }
            }
        }

        for y in 0..h {
            for x in 0..w {
                let i = (y * w + x) as usize;
                let v = ds.todraw[i];
                if ds.drawn[i] != v {
                    draw_square(dr, ds, state, x, y, v, ui.large_stipples);
                    ds.drawn[i] = v;
                }
            }
        }

        // The colour being dragged, or the keyboard cursor.
        if ui.drag_colour > -2 || ui.cur_visible {
            let mut iscur = false;
            let bg = if ui.drag_colour >= 0 {
                COL_0 + ui.drag_colour
            } else if ui.drag_colour == -1 {
                COL_BACKGROUND
            } else {
                let r = region_from_ui_cursor(state, ui);
                let c = if r < 0 { -1 } else { state.colouring[r as usize] };
                iscur = true;
                if c < 0 {
                    COL_BACKGROUND
                } else {
                    COL_0 + c
                }
            };

            let (cursor_x, cursor_y) = if ui.cur_visible {
                (
                    ds.coord(ui.cur_x) + ts / 2 + epsilon_x(ui.cur_lastmove),
                    ds.coord(ui.cur_y) + ts / 2 + epsilon_y(ui.cur_lastmove),
                )
            } else {
                (ui.dragx, ui.dragy)
            };
            ds.dragx = cursor_x - ts / 2 - 2;
            ds.dragy = cursor_y - ts / 2 - 2;
            dr.blitter_save(ds.bl.as_ref().expect("a blitter"), ds.dragx, ds.dragy);
            dr.circle(cursor_x, cursor_y, if iscur { ts / 4 } else { ts / 2 }, bg, COL_GRID);
            for i in 0..FOUR {
                if ui.drag_pencil & (1 << i) != 0 {
                    dr.circle(
                        cursor_x + ((i * 4 + 2) % 10 - 3) * ts / 10,
                        cursor_y + (i * 2 - 3) * ts / 10,
                        ts / 8,
                        COL_0 + i,
                        COL_0 + i,
                    );
                }
            }
            dr.update(ds.dragx, ds.dragy, ts + 3, ts + 3);
            ds.drag_visible = true;
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !old.cheated && !new.cheated {
            flash_length(ui)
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

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{phrase, OFF};
    let (w, h, n) = (state.p.w, state.p.h, state.p.n as usize);
    let ts = ds.tilesize;
    let wh = (w * h) as usize;
    let letter = |c: i32| (b'A' + c as u8) as char;

    // For each region, the box round it and a point that is surely in
    // it: a quarter of the way from the middle of a square to the side
    // the region has.
    let mut boxes = vec![(i32::MAX, i32::MAX, i32::MIN, i32::MIN); n];
    let mut points: Vec<Option<(i32, i32)>> = vec![None; n];
    for y in 0..h {
        for x in 0..w {
            for (q, dx, dy) in [(TE, 0, -1), (BE, 0, 1), (LE, -1, 0), (RE, 1, 0)] {
                let r = state.map.map[q * wh + (y * w + x) as usize] as usize;
                let b = &mut boxes[r];
                *b = (b.0.min(x), b.1.min(y), b.2.max(x), b.3.max(y));
                let at = (ds.coord(x) + ts / 2 + dx * ts / 4, ds.coord(y) + ts / 2 + dy * ts / 4);
                if points[r].is_none() && region_from_coords(state, ds, at.0, at.1) == r as i32 {
                    points[r] = Some(at);
                }
            }
        }
    }
    // A colour is put on by dragging it from a region that has it.
    let source = |c: i32| (0..n).find(|&r| state.colouring[r] == c).and_then(|r| points[r]);

    for r in 0..n {
        let colour = state.colouring[r];
        let near = state.map.graph.neighbours(r);
        let touches: Vec<String> = near
            .iter()
            .map(|&j| match state.colouring[j as usize] {
                c if c >= 0 => format!("region {j} colour {}", letter(c)),
                _ => format!("region {j} empty"),
            })
            .collect();
        let notes: Vec<String> =
            (0..FOUR).filter(|c| state.pencil[r] & (1 << c) != 0).map(|c| String::from(letter(c))).collect();
        let text = phrase(&[
            &if colour >= 0 { format!("colour {}", letter(colour)) } else { String::from("empty") },
            &format!("region {r}"),
            if state.map.immutable[r] { "fixed" } else { "" },
            &if notes.is_empty() { String::new() } else { format!("notes {}", notes.join(", ")) },
            if colour >= 0 && near.iter().any(|&j| state.colouring[j as usize] == colour) {
                "wrong"
            } else {
                ""
            },
            &format!("touches {}", touches.join("; ")),
        ]);
        let b = boxes[r];
        let rect = (ds.coord(b.0), ds.coord(b.1), (b.2 - b.0 + 1) * ts, (b.3 - b.1 + 1) * ts);
        let item = board.thing(r as i32, rect, text);
        let Some(here) = points[r] else { continue };
        if state.map.immutable[r] {
            continue;
        }
        let drag = |button: i32, from: (i32, i32)| {
            alloc::vec![
                (from.0, from.1, button),
                (here.0, here.1, button + ffi::LEFT_DRAG - ffi::LEFT_BUTTON),
                (here.0, here.1, button + ffi::LEFT_RELEASE - ffi::LEFT_BUTTON),
            ]
        };
        for c in 0..FOUR {
            let Some(from) = source(c) else { continue };
            if colour != c {
                item.action(format!("Colour {}", letter(c)), drag(ffi::LEFT_BUTTON, from));
            }
            if colour < 0 {
                item.action(format!("Note {}", letter(c)), drag(ffi::RIGHT_BUTTON, from));
            }
        }
        if colour >= 0 || state.pencil[r] != 0 {
            item.action("Clear", drag(ffi::LEFT_BUTTON, OFF));
        }
    }
}

pub static DESCRIBER: crate::describe::Describer = crate::describer!(c"Map", State, DrawState, Ui, describe);

/// (Apart, because a static called `map` could not share a scope with
/// a variable of that name.)
mod export {
    crate::export_game!(map, super::MapGame);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_map: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_map) }
    }

    const KEYS: &str = "lLcC\u{8}\u{1b}";

    fn params(text: &str) -> Params {
        let mut p = MapGame::default_params();
        MapGame::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(MapGame::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = MapGame::new_desc(&p, &mut rs, false);
        assert_eq!(MapGame::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("20x15n30de", 4),
            ("20x15n30dn", 4),
            ("20x15n30dh", 4),
            ("20x15n30du", 4),
            ("30x25n75dn", 2),
            ("30x25n75dh", 2),
            ("5x5n5dn", 4),
            ("6x4n24de", 2),
            ("9x9n12dh", 4),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, p) in PRESETS.iter().enumerate() {
            let p = MapGame::encode_params(p, true);
            for seed in 0..3 {
                compare(c(), &export::map, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    /// The C's `struct game_state` and `struct map`, to look inside.
    #[repr(C)]
    struct CState {
        p: [c_int; 4],
        map: *const CMap,
        colouring: *const c_int,
        pencil: *const c_int,
        completed: bool,
        cheated: bool,
    }

    #[repr(C)]
    struct CMap {
        refcount: c_int,
        map: *const c_int,
        graph: *const c_int,
        n: c_int,
        ngraph: c_int,
        immutable: *const bool,
        edgex: *const c_int,
        edgey: *const c_int,
        regionx: *const c_int,
        regiony: *const c_int,
    }

    /// What changes in the course of a game: colours, pencil marks,
    /// finished, solved for the player.
    type Snapshot = (Vec<i32>, Vec<i32>, bool, bool);

    unsafe fn c_snapshot(state: *const ffi::game_state) -> Snapshot {
        unsafe {
            let s = &*(state as *const CState);
            let n = s.p[2] as usize;
            (
                core::slice::from_raw_parts(s.colouring, n).to_vec(),
                core::slice::from_raw_parts(s.pencil, n).to_vec(),
                s.completed,
                s.cheated,
            )
        }
    }

    fn snapshot(state: &State) -> Snapshot {
        (state.colouring.clone(), state.pencil.clone(), state.completed, state.cheated)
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
            state = MapGame::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(snapshot(&state));
        }
        Ok(out)
    }

    /// What the C's Solve says, after some moves, or why it cannot.
    fn c_solve(p: &str, desc: &str, moves: &[&str]) -> Result<String, String> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut curr = g.dup_game.unwrap()(state);
            for mv in moves {
                let mv = alloc::ffi::CString::new(*mv).unwrap();
                let next = g.execute_move.unwrap()(curr, mv.as_ptr());
                assert!(!next.is_null());
                g.free_game.unwrap()(curr);
                curr = next;
            }
            let mut err: *const c_char = core::ptr::null();
            let mv = g.solve.unwrap()(state, curr, core::ptr::null(), &mut err);
            let out = if mv.is_null() {
                Err(CStr::from_ptr(err).to_str().unwrap().into())
            } else {
                let out = CStr::from_ptr(mv).to_str().unwrap().into();
                free(mv as *mut c_void);
                Ok(out)
            };
            g.free_game.unwrap()(state);
            g.free_game.unwrap()(curr);
            out
        })
    }

    fn rust_solve(p: &str, desc: &str, moves: &[&str]) -> Result<String, String> {
        let state = game(p, desc);
        let mut curr = state.clone();
        for mv in moves {
            curr = played(&curr, mv);
        }
        MapGame::solve(&state, &curr, None).map_err(|e| e.to_str().unwrap().into())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(MapGame::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        MapGame::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        MapGame::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// What the solver makes of a game's clues at a level.
    fn grade(state: &State, difficulty: i32) -> i32 {
        let mut sc = Scratch::new(state.map.graph.n());
        map_solver(&mut sc, &state.map.graph, &mut state.colouring.clone(), difficulty)
    }

    /// Three squares by two, each a region of its own, numbered along
    /// the rows: the first is the first colour and the last the second.
    const SMALL: &str = "ag,0d1";
    const SMALL_P: &str = "3x2n6";
    /// A way to finish it.
    const SMALL_ANSWER: &str = "1:1;0:2;2:3;3:4";

    fn small() -> State {
        game(SMALL_P, SMALL)
    }

    fn drawstate(state: &State) -> DrawState {
        let wh = (state.p.w * state.p.h) as usize;
        DrawState {
            tilesize: 20,
            drawn: vec![0xFFFF; wh],
            todraw: vec![0; wh],
            started: false,
            dragx: -1,
            dragy: -1,
            drag_visible: false,
            bl: None,
        }
    }

    /// The middle of a square, at the size of `drawstate`.
    fn mid(x: i32) -> i32 {
        30 + 20 * x
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in
            ["5x5n5de", "2x3n6de", "8x8n40dh", "12x4n10dn", "9x9n12dn", "6x10n20du", "3x3n9de", "16x18n30dn"]
        {
            for seed in 0..3 {
                compare(c(), &export::map, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn params_match_c() {
        for text in [
            "20x15n30dn",
            "20x15n30de",
            "30x25n75dh",
            "16x18n30du",
            "10",
            "15x10",
            "9n12",
            "12x5n8.5dh",
            "8x8dx",
            "8x8d",
            "8x8n20d",
            "0x0",
            "",
            "5x",
            "x5",
            "50000x50000",
        ] {
            let p = params(text);
            for full in [false, true] {
                let c_text: String = with_c_params(text, |cp| unsafe {
                    let t = c().0.encode_params.unwrap()(cp, full);
                    let out = CStr::from_ptr(t).to_str().unwrap().into();
                    free(t as *mut c_void);
                    out
                });
                assert_eq!(MapGame::encode_params(&p, full), c_text, "{text} {full}");
            }
        }
        assert_eq!(params("12x5n9dh"), Params { w: 12, h: 5, n: 9, diff: DIFF_HARD });
        assert_eq!(MapGame::encode_params(&params("12x5n9dh"), false), "12x5n9");
        // With no number of regions it is an eighth of the squares, and
        // the difficulty stays as it was when none is given.
        let mut p = params("12x5n9dh");
        MapGame::decode_params(&mut p, b"16");
        assert_eq!(p, Params { w: 16, h: 16, n: 32, diff: DIFF_HARD });
    }

    #[test]
    fn params_are_validated_as_in_c() {
        for text in [
            "20x15n30",
            "2x3n5",
            "2x3n6",
            "2x3n7",
            "2x2n4",
            "1x9n5",
            "9x1n5",
            "0x0",
            "5x5n4",
            "5x5n25",
            "5x5n26",
            "50000x50000n30",
            "32768x32768n30",
            "32767x32767n30",
        ] {
            let p = params(text);
            for full in [false, true] {
                let ours = MapGame::validate_params(&p, full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(text, full), "{text} {full}");
            }
        }
        assert_eq!(
            MapGame::validate_params(&params("1x9n5"), false),
            Some(c"Width and height must be at least two")
        );
        assert_eq!(
            MapGame::validate_params(&params("5x5n4"), false),
            Some(c"Must have at least five regions")
        );
        assert_eq!(
            MapGame::validate_params(&params("5x5n26"), false),
            Some(c"Too many regions to fit in grid")
        );
        assert_eq!(
            MapGame::validate_params(&params("50000x50000n30"), false),
            Some(c"Width times height must not be unreasonably large")
        );
    }

    #[test]
    fn presets_are_the_six_of_the_c() {
        let names: Vec<String> = (0..).map_while(MapGame::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(
            names,
            [
                "20x15, 30 regions, Easy",
                "20x15, 30 regions, Normal",
                "20x15, 30 regions, Hard",
                "20x15, 30 regions, Unreasonable",
                "30x25, 75 regions, Normal",
                "30x25, 75 regions, Hard"
            ]
        );
        assert!(MapGame::fetch_preset(-1).is_none());
        assert_eq!(MapGame::default_params(), MapGame::fetch_preset(1).unwrap().1);
    }

    #[test]
    fn configuration_shows_the_parameters() {
        let items = MapGame::configure(&params("12x5n9dh"));
        assert_eq!(items.len(), 4);
        assert!(matches!(&items[0], ConfigItem::String { value, .. } if value == "12"));
        assert!(matches!(&items[1], ConfigItem::String { value, .. } if value == "5"));
        assert!(matches!(&items[2], ConfigItem::String { value, .. } if value == "9"));
        assert!(matches!(&items[3], ConfigItem::Choices { selected: 2, .. }));
    }

    #[test]
    fn descriptions_are_validated_as_in_c() {
        let (good, _) = rust_desc("5x5n6dn", "validate");
        let mut cases: Vec<(&str, Vec<u8>)> = vec![
            ("5x5n6dn", good.clone().into_bytes()),
            (SMALL_P, SMALL.into()),
            (SMALL_P, b"ag,f".to_vec()),
            (SMALL_P, b"ag,000000".to_vec()),
            (SMALL_P, b"ag,3e".to_vec()),
            (SMALL_P, b"ag,4e".to_vec()),
            (SMALL_P, b"ag,0d".to_vec()),
            (SMALL_P, b"ag,0d11".to_vec()),
            (SMALL_P, b"ag,z".to_vec()),
            (SMALL_P, b"ag,0D1".to_vec()),
            (SMALL_P, b"ag,0d1,".to_vec()),
            (SMALL_P, b"ag".to_vec()),
            (SMALL_P, b"ag,".to_vec()),
            (SMALL_P, b"af,0d1".to_vec()),
            (SMALL_P, b"ah,0d1".to_vec()),
            (SMALL_P, b"aG,0d1".to_vec()),
            (SMALL_P, b"a7,0d1".to_vec()),
            (SMALL_P, b",0d1".to_vec()),
            (SMALL_P, b"".to_vec()),
            // No borders at all, and too few.
            (SMALL_P, b"h,a".to_vec()),
            (SMALL_P, b"dae,0c1".to_vec()),
            // Borders that end in the middle of nowhere are no
            // borders.
            (SMALL_P, b"abaaac,0c1".to_vec()),
            (SMALL_P, b"abaaac,0d1".to_vec()),
            ("6x6n1", b"zzzj,a".to_vec()),
            ("6x6n1", b"zzzk,a".to_vec()),
            ("6x6n1", b"zzzi,a".to_vec()),
            ("6x6n27", b"zzzj,z".to_vec()),
            ("6x6n36", b"azzj,zj".to_vec()),
            ("6x6n36", b"azzj,zi0".to_vec()),
        ];
        let g = good.as_bytes();
        for i in 0..g.len() {
            for ch in *b"abz0,4A" {
                let mut d = g.to_vec();
                d[i] = ch;
                cases.push(("5x5n6dn", d));
            }
            let mut d = g.to_vec();
            d.remove(i);
            cases.push(("5x5n6dn", d));
            let mut d = g.to_vec();
            d.insert(i, g[i]);
            cases.push(("5x5n6dn", d));
        }
        let mut rs = RandomState::new(b"descriptions");
        for _ in 0..600 {
            let len = 2 + rs.upto(8) as usize;
            let d = (0..len).map(|_| b"aaabcdefgz,,0123A"[rs.upto(17) as usize]).collect();
            cases.push((SMALL_P, d));
        }
        let mut refused = 0;
        for (p, desc) in &cases {
            let ours = MapGame::validate_desc(&params(p), desc).map(|e| e.to_str().unwrap().to_string());
            assert_eq!(ours, c_validate_desc(p, desc), "{p} {:?}", String::from_utf8_lossy(desc));
            refused += ours.is_some() as i32;
        }
        assert!(refused > 100 && refused < cases.len() as i32 - 10, "{refused}");
        let p = params(SMALL_P);
        assert_eq!(MapGame::validate_desc(&p, b"aG,0d1"), Some(c"Unexpected character in edge list"));
        assert_eq!(MapGame::validate_desc(&p, b"ah,0d1"), Some(c"Too much data in edge list"));
        assert_eq!(MapGame::validate_desc(&p, b"af,0d1"), Some(c"Too little data in edge list"));
        assert_eq!(
            MapGame::validate_desc(&p, b"h,a"),
            Some(c"Edge list defines the wrong number of regions")
        );
        assert_eq!(MapGame::validate_desc(&p, b"ag"), Some(c"Expected comma before clue list"));
        assert_eq!(MapGame::validate_desc(&p, b"ag,0D1"), Some(c"Unexpected character in clue list"));
        assert_eq!(MapGame::validate_desc(&p, b"ag,0d"), Some(c"Too little data in clue list"));
        assert_eq!(MapGame::validate_desc(&p, b"ag,0d11"), Some(c"Too much data in clue list"));
    }

    #[test]
    fn games_are_read_as_in_c() {
        // The regions of every quarter square, the list of borders, the
        // clues, and the places chosen for error marks and labels (by
        // arithmetic in single precision, which must come out the
        // same).
        let mut cases: Vec<(String, String)> = vec![(SMALL_P.into(), SMALL.into())];
        for (p, seeds) in
            [("20x15n30dn", 4), ("30x25n75dh", 3), ("8x8n40de", 3), ("16x18n12du", 3), ("40x40n150dn", 2)]
        {
            for seed in 0..seeds {
                cases.push((p.into(), rust_desc(p, &format!("read{seed}")).0));
            }
        }
        let mut diagonals = 0;
        for (p, desc) in &cases {
            let ours = game(p, desc);
            let n = ours.p.n as usize;
            let wh = (ours.p.w * ours.p.h) as usize;
            with_c_params(p, |params| unsafe {
                let g = &c().0;
                let cdesc = alloc::ffi::CString::new(desc.as_str()).unwrap();
                let state = g.new_game.unwrap()(core::ptr::null_mut(), params, cdesc.as_ptr());
                let s = &*(state as *const CState);
                let m = &*s.map;
                let ngraph = m.ngraph as usize;
                let slice = |p: *const c_int, len: usize| core::slice::from_raw_parts(p, len);
                assert_eq!(ours.map.map, slice(m.map, wh * 4), "{p} {desc}");
                let graph = &ours.map.graph;
                let list: Vec<i32> = (0..n)
                    .flat_map(|i| graph.neighbours(i).iter().map(move |&j| (i * n) as i32 + j))
                    .collect();
                assert_eq!(list, slice(m.graph, ngraph), "{p} {desc}");
                for (k, &e) in list.iter().enumerate() {
                    assert_eq!(graph.edge_index(e as usize / n, e as usize % n), Some(k));
                    assert_eq!(graph.from(k), e as usize / n);
                }
                assert_eq!(ours.map.immutable, core::slice::from_raw_parts(m.immutable, n));
                assert_eq!(ours.map.edgex, slice(m.edgex, ngraph), "{p} {desc}");
                assert_eq!(ours.map.edgey, slice(m.edgey, ngraph), "{p} {desc}");
                assert_eq!(ours.map.regionx, slice(m.regionx, n), "{p} {desc}");
                assert_eq!(ours.map.regiony, slice(m.regiony, n), "{p} {desc}");
                assert_eq!(snapshot(&ours), c_snapshot(state));
                g.free_game.unwrap()(state);
            });
            diagonals += (0..wh).filter(|&i| ours.map.map[TE * wh + i] != ours.map.map[BE * wh + i]).count();
        }
        // (Squares cut across a diagonal were among them.)
        assert!(diagonals > 50, "{diagonals}");
        let s = small();
        assert_eq!(s.colouring, [0, -1, -1, -1, -1, 1]);
        assert_eq!(s.map.immutable, [true, false, false, false, false, true]);
        assert_eq!(s.map.graph.neighbours(4), [1, 3, 5]);
        assert!(s.map.graph.adjacent(0, 3) && !s.map.graph.adjacent(0, 4));
    }

    #[test]
    fn moves_play_as_in_c() {
        let mut rs = RandomState::new(b"moves");
        let (mut ntaken, mut nrefused) = (0, 0);
        for round in 0..30 {
            let (p, desc) = match round % 3 {
                0 => (SMALL_P.to_string(), SMALL.to_string()),
                1 => ("20x15n30dn".to_string(), rust_desc("20x15n30dn", &format!("moves{round}")).0),
                _ => ("6x6n9de".to_string(), rust_desc("6x6n9de", &format!("moves{round}")).0),
            };
            let state = game(&p, &desc);
            let n = state.p.n;
            let mut moves: Vec<String> = Vec::new();
            for _ in 0..60 {
                let k = if rs.upto(15) == 0 {
                    rs.upto(n as c_ulong + 4) as i32 - 2
                } else {
                    rs.upto(n as c_ulong) as i32
                };
                let span = if rs.upto(10) == 0 { 6 } else { 5 };
                let col = b"0123C4"[rs.upto(span) as usize] as char;
                let one = match rs.upto(12) {
                    0..=5 => format!("{col}:{k}"),
                    6..=9 => format!("p{col}:{k}"),
                    10 => "S".to_string(),
                    _ => format!("S;{col}:{k};p{col}:{k}"),
                };
                match moves.last_mut() {
                    Some(last) if rs.upto(6) == 0 => *last = format!("{last};{one}"),
                    _ => moves.push(one),
                }
            }
            let mut taken = Vec::new();
            let mut at = state.clone();
            for mv in &moves {
                let ours = MapGame::execute_move(&at, mv.as_bytes());
                let mut all: Vec<&str> = taken.clone();
                all.push(mv);
                let theirs = c_play(&p, &desc, &all);
                match ours {
                    Some(next) => {
                        let theirs =
                            theirs.unwrap_or_else(|k| panic!("{p} {desc}: the C refuses {}", all[k]));
                        assert_eq!(snapshot(&next), *theirs.last().unwrap(), "{p} {desc} {mv}");
                        taken.push(mv.as_str());
                        at = next;
                    }
                    None => assert_eq!(theirs.err(), Some(taken.len()), "{p} {desc} {mv}"),
                }
            }
            ntaken += taken.len();
            nrefused += moves.len() - taken.len();
        }
        assert!(ntaken > 500 && nrefused > 200, "{ntaken} {nrefused}");
    }

    #[test]
    fn bad_moves_are_refused_as_in_c() {
        for mv in [
            "",
            "1:1",
            "1:1;",
            "1:1;;",
            "1:1x",
            "1:1;2:2",
            "4:1",
            "C:1",
            "c:1",
            "1:6",
            "1:-1",
            "1:-0",
            "1:+1",
            "1: 1",
            "1 :1",
            "1:1 ",
            "1:01",
            "1:",
            "1",
            ":1",
            "1;1",
            "p1:1",
            "p1:1;p1:1",
            "p1:1;p2:1;pC:1",
            "p4:1",
            "p:1",
            "p",
            "pp1:1",
            "P1:1",
            // No pencil on a coloured region, but a clue can be
            // coloured again by a move (the keys and mouse never ask).
            "p1:0",
            "2:0",
            "C:0",
            "1:1;p2:1",
            "p2:1;1:1",
            "S",
            "S;",
            "pS",
            "S1:1",
            "S;1:1",
            "s",
            SMALL_ANSWER,
            "1:1;0:2;2:3;0:4",
            "S;1:1;0:2;2:3;3:4",
        ] {
            let ours = rust_play(SMALL_P, SMALL, &[mv]);
            assert_eq!(ours, c_play(SMALL_P, SMALL, &[mv]), "{mv:?}");
        }
        let s = small();
        assert!(MapGame::execute_move(&s, b"4:1").is_none());
        assert!(MapGame::execute_move(&s, b"1:6").is_none());
        assert!(MapGame::execute_move(&s, b"p1:0").is_none());
        assert!(MapGame::execute_move(&s, b"1:1;").is_some());
        assert_eq!(played(&s, "p1:1;p3:1").pencil[1], 0b1010);
        assert_eq!(played(&s, "p1:1;p3:1;p1:1").pencil[1], 0b1000);
        assert_eq!(played(&s, "p1:1;pC:1").pencil[1], 0);
        // A colour wipes the pencil marks under it.
        let coloured = played(&s, "p1:1;2:1");
        assert_eq!((coloured.colouring[1], coloured.pencil[1]), (2, 0));
        assert_eq!(played(&coloured, "C:1").colouring[1], -1);
    }

    #[test]
    fn solve_matches_c() {
        // One region left to find, and one colour left for it.
        const ONE_LEFT: &str = "ag,0a1120";
        for moves in [&[][..], &["2:1"], &["p3:1;p1:1"], &["3:1"]] {
            let ours = rust_solve(SMALL_P, ONE_LEFT, moves);
            assert_eq!(ours, c_solve(SMALL_P, ONE_LEFT, moves), "{moves:?}");
            let mut curr = game(SMALL_P, ONE_LEFT);
            for mv in moves {
                curr = played(&curr, mv);
            }
            let solved = played(&curr, &ours.unwrap());
            assert!(solved.completed && solved.cheated);
        }
        for (p, seed) in [
            ("20x15n30de", "solve0"),
            ("20x15n30dh", "solve1"),
            ("20x15n30du", "solve2"),
            ("30x25n75dn", "solve3"),
        ] {
            let (desc, aux) = rust_desc(p, seed);
            let ours = rust_solve(p, &desc, &[]);
            assert_eq!(ours, c_solve(p, &desc, &[]), "{p} {seed}");
            // The solver's answer is the generator's, less the clues.
            let state = game(p, &desc);
            assert_eq!(played(&state, &ours.unwrap()).colouring, played(&state, &aux).colouring);
            // The generator's answer is given back as it is.
            assert_eq!(MapGame::solve(&state, &state, Some(aux.as_bytes())).unwrap(), aux);
            // From a start with something wrong in it.
            let free: Vec<usize> = (0..state.p.n as usize).filter(|&i| !state.map.immutable[i]).collect();
            let wrong = format!("0:{};1:{};p2:{}", free[0], free[1], free[2]);
            assert_eq!(rust_solve(p, &desc, &[&wrong]), c_solve(p, &desc, &[&wrong]), "{p} {seed}");
        }
    }

    #[test]
    fn solve_says_when_it_cannot() {
        // Two clues the same side by side, and too few clues.
        for (desc, why) in [
            ("ag,00d", "Puzzle is inconsistent"),
            ("ag,0e", "Unable to find a unique solution for this puzzle"),
        ] {
            assert_eq!(rust_solve(SMALL_P, desc, &[]), Err(why.to_string()));
            assert_eq!(c_solve(SMALL_P, desc, &[]), Err(why.to_string()));
        }
        // What the player has done does not come into it.
        assert_eq!(rust_solve(SMALL_P, SMALL, &["0:1"]), c_solve(SMALL_P, SMALL, &["0:1"]));
    }

    #[test]
    fn puzzles_are_of_the_level_asked_for() {
        for (p, diff) in [
            ("20x15n30de", DIFF_EASY),
            ("20x15n30dn", DIFF_NORMAL),
            ("20x15n30dh", DIFF_HARD),
            ("20x15n30du", DIFF_RECURSE),
            ("30x25n75dn", DIFF_NORMAL),
            ("30x25n75dh", DIFF_HARD),
        ] {
            for seed in 0..4 {
                let (desc, _) = rust_desc(p, &format!("level{seed}"));
                let state = game(p, &desc);
                assert_eq!(grade(&state, diff), 1, "{p} {seed}");
                assert_eq!(grade(&state, diff - 1), 2, "{p} {seed}");
                // Every colour is among the clues, to drag from.
                for c in 0..FOUR {
                    assert!(state.colouring.contains(&c), "{p} {seed}");
                }
            }
        }
    }

    #[test]
    fn uniqueness_search_agrees_with_the_solver() {
        // Taking the clues off a coloured map one by one, as the
        // generator does at Unreasonable: the search for another answer
        // and the solver's exhaustive recursion say the same of each,
        // so that the puzzles made are the same.
        let mut rs = RandomState::new(b"unique");
        let (mut kept, mut removed) = (0, 0);
        for round in 0..40 {
            let (w, h, n) = [(8, 8, 12), (10, 10, 30), (12, 9, 45), (6, 6, 30), (15, 15, 40)][round % 5];
            let map = genmap(w, h, n, &mut rs);
            let graph = Graph::new(w, h, n, &map);
            let mut colouring = fourcolour_large(&graph, &mut rs);
            let mut order: Vec<usize> = (0..n as usize).collect();
            rs.shuffle(&mut order);
            let mut unique = Uniqueness::new(n as usize);
            unique.limit = usize::MAX;
            let mut sc = Scratch::new(n as usize);
            for j in order {
                let mut without = colouring.clone();
                without[j] = -1;
                let solver = map_solver(&mut sc, &graph, &mut without, DIFF_RECURSE) == 1;
                assert_eq!(unique.unique_without(&graph, &colouring, j), solver, "round {round} region {j}");
                if solver {
                    colouring[j] = -1;
                    removed += 1;
                } else {
                    kept += 1;
                }
            }
        }
        assert!(kept > 200 && removed > 400, "{kept} {removed}");
    }

    #[test]
    fn large_maps_are_coloured_without_searching() {
        let mut rs = RandomState::new(b"colour");
        for (w, h, n) in
            [(5, 5, 25), (20, 15, 30), (40, 40, 200), (60, 60, 1200), (100, 100, 1250), (150, 150, 9000)]
        {
            for _ in 0..3 {
                let map = genmap(w, h, n, &mut rs);
                let graph = Graph::new(w, h, n, &map);
                let colouring = fourcolour_large(&graph, &mut rs);
                let mut count = [0; 4];
                for i in 0..n as usize {
                    assert!((0..FOUR).contains(&colouring[i]));
                    assert!(graph.neighbours(i).iter().all(|&k| colouring[k as usize] != colouring[i]));
                    count[colouring[i] as usize] += 1;
                }
                // Each colour gets a fair share.
                assert!(n < 100 || count.iter().all(|&c| c * 6 > n), "{count:?}");
            }
        }
    }

    #[test]
    fn frequency_tables_choose_by_weight() {
        let mut rs = RandomState::new(b"tables");
        for n in [1usize, 2, 3, 7, 8, 9, 31, 100] {
            let mut table = vec![0; n];
            let mut plain = vec![0; n];
            for _ in 0..200 {
                let sym = rs.upto(n as c_ulong) as usize;
                let count = rs.upto(9) as i32 - plain[sym].min(4);
                cf_add(&mut table, sym, count);
                plain[sym] += count;
                let total: i32 = plain.iter().sum();
                assert_eq!(table[0], total);
                for s in 0..n {
                    assert_eq!(cf_slookup(&table, s), plain[s]);
                    assert_eq!(cf_clookup(&table, s), plain[..s].iter().sum::<i32>());
                }
                if total > 0 {
                    let pick = rs.upto(total as c_ulong) as i32;
                    let sym = cf_whichsym(&table, pick);
                    let below: i32 = plain[..sym].iter().sum();
                    assert!(below <= pick && pick < below + plain[sym]);
                }
            }
        }
    }

    #[test]
    fn mouse_drags_colours_and_pencil_marks() {
        let state = small();
        let ds = drawstate(&state);
        let mut ui = MapGame::new_ui(Some(&state));
        ui.cur_visible = true;
        let key = |state: &State, ui: &mut Ui, x: i32, y: i32, b| {
            MapGame::interpret_move(state, ui, Some(&ds), mid(x), mid(y), b)
        };
        let drag = |state: &State, ui: &mut Ui, from: (i32, i32), to: (i32, i32), right: bool| {
            let (down, up) = if right {
                (ffi::RIGHT_BUTTON, ffi::RIGHT_RELEASE)
            } else {
                (ffi::LEFT_BUTTON, ffi::LEFT_RELEASE)
            };
            assert_eq!(key(state, ui, from.0, from.1, down), Move::UiUpdate);
            key(state, ui, to.0, to.1, up)
        };
        // A drag with nothing picked up is not the game's.
        assert_eq!(key(&state, &mut ui, 1, 0, ffi::LEFT_DRAG), Move::Unused);
        assert_eq!(key(&state, &mut ui, 1, 0, ffi::LEFT_RELEASE), Move::Unused);
        // The first colour, from its clue to the region beside it.
        assert_eq!(key(&state, &mut ui, 0, 0, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!((ui.drag_colour, ui.drag_pencil, ui.dragx, ui.dragy), (0, 0, mid(0), mid(0)));
        assert!(!ui.cur_visible);
        assert_eq!(key(&state, &mut ui, 1, 0, ffi::LEFT_DRAG), Move::UiUpdate);
        assert_eq!((ui.dragx, ui.dragy), (mid(1), mid(0)));
        assert_eq!(key(&state, &mut ui, 1, 0, ffi::LEFT_RELEASE), Move::Make("0:1".into()));
        assert_eq!(ui.drag_colour, -2);
        // On to a clue, off the map, or on to what is that colour
        // already: nothing.
        assert_eq!(drag(&state, &mut ui, (0, 0), (2, 1), false), Move::UiUpdate);
        assert_eq!(drag(&state, &mut ui, (0, 0), (-1, 0), false), Move::UiUpdate);
        assert_eq!(drag(&state, &mut ui, (0, 0), (3, 1), false), Move::UiUpdate);
        assert_eq!(drag(&state, &mut ui, (0, 0), (0, 2), false), Move::UiUpdate);
        let with = played(&state, "0:1");
        assert_eq!(drag(&with, &mut ui, (0, 0), (1, 0), false), Move::UiUpdate);
        assert_eq!(drag(&with, &mut ui, (2, 1), (1, 0), false), Move::Make("1:1".into()));
        // A blank dragged on to a colour clears it, and from off the
        // map is a blank too.
        assert_eq!(drag(&with, &mut ui, (2, 0), (1, 0), false), Move::Make("C:1".into()));
        assert_eq!(drag(&with, &mut ui, (-1, 0), (1, 0), false), Move::Make("C:1".into()));
        assert_eq!(drag(&with, &mut ui, (2, 0), (1, 1), false), Move::UiUpdate);
        // With the other button a colour is pencilled on a blank, or
        // rubbed off it,
        assert_eq!(drag(&state, &mut ui, (0, 0), (1, 1), true), Move::Make("p0:4".into()));
        let pencilled = played(&state, "p0:4;p1:4");
        assert_eq!(drag(&pencilled, &mut ui, (0, 0), (1, 1), true), Move::Make("p0:4".into()));
        assert_eq!(drag(&pencilled, &mut ui, (2, 1), (2, 0), true), Move::Make("p1:2".into()));
        // but not on a region with a colour.
        assert_eq!(drag(&with, &mut ui, (2, 1), (1, 0), true), Move::UiUpdate);
        // A blank takes its pencil marks with it, with either button,
        assert_eq!(key(&pencilled, &mut ui, 1, 1, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!((ui.drag_colour, ui.drag_pencil), (-1, 0b11));
        assert_eq!(key(&pencilled, &mut ui, 2, 0, ffi::LEFT_RELEASE), Move::Make("p0:2;p1:2".into()));
        assert_eq!(drag(&pencilled, &mut ui, (1, 1), (2, 0), true), Move::Make("p0:2;p1:2".into()));
        // and one with none wipes them.
        assert_eq!(drag(&pencilled, &mut ui, (2, 0), (1, 1), false), Move::Make("p0:4;p1:4".into()));
        // A colour over pencil marks needs no move for them.
        assert_eq!(drag(&pencilled, &mut ui, (0, 0), (1, 1), false), Move::Make("0:4".into()));
        // A blank with marks on to a colour: cleared and marked.
        let both = played(&pencilled, "2:1");
        assert_eq!(drag(&both, &mut ui, (1, 1), (1, 0), false), Move::Make("C:1;p0:1;p1:1".into()));
    }

    #[test]
    fn keyboard_picks_up_and_drops() {
        let state = small();
        let ds = drawstate(&state);
        let mut ui = MapGame::new_ui(Some(&state));
        let key = |state: &State, ui: &mut Ui, b| MapGame::interpret_move(state, ui, Some(&ds), 0, 0, b);
        let label = |state: &State, ui: &Ui, b| MapGame::current_key_label(ui, state, b).to_str().unwrap();
        let (s1, s2) = (ffi::CURSOR_SELECT, ffi::CURSOR_SELECT2);
        // The first press shows the cursor, on the top left square.
        assert_eq!(label(&state, &ui, s1), "");
        assert_eq!(key(&state, &mut ui, s1), Move::UiUpdate);
        assert!(ui.cur_visible && ui.drag_colour == -2);
        assert_eq!(label(&state, &ui, s1), "Pick");
        assert_eq!(MapGame::cursor_location(&ui, &ds, &state, &state.p), Some((20, 20, 20, 20)));
        // Picked up there: the first colour. Put down again where it
        // came from, on a clue, nothing happens.
        assert_eq!(key(&state, &mut ui, s1), Move::UiUpdate);
        assert_eq!((ui.drag_colour, ui.drag_pencil, ui.cur_moved), (0, 0, false));
        assert_eq!(label(&state, &ui, s1), "Cancel");
        assert_eq!(key(&state, &mut ui, s2), Move::UiUpdate);
        assert_eq!(ui.drag_colour, -2);
        // Carried one square right and dropped.
        assert_eq!(key(&state, &mut ui, s1), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y, ui.cur_moved, ui.cur_lastmove), (1, 0, true, ffi::CURSOR_RIGHT));
        assert_eq!((label(&state, &ui, s1), label(&state, &ui, s2)), ("Fill", "Stipple"));
        assert_eq!(key(&state, &mut ui, s1), Move::Make("0:1".into()));
        // Or pencilled there, with the other key.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_LEFT), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, s1), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, s2), Move::Make("p0:1".into()));

        // On a region with a colour: picked up and put straight down,
        // it is cleared.
        let with = played(&state, "0:1");
        assert_eq!(key(&with, &mut ui, s1), Move::UiUpdate);
        assert_eq!(label(&with, &ui, s1), "Clear");
        assert_eq!(key(&with, &mut ui, s1), Move::Make("C:1".into()));
        // The other key will not pencil on a colour.
        assert_eq!(key(&with, &mut ui, ffi::CURSOR_LEFT), Move::UiUpdate);
        assert_eq!(key(&with, &mut ui, s1), Move::UiUpdate);
        assert_eq!(key(&with, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!((label(&with, &ui, s1), label(&with, &ui, s2)), ("Fill", "Cancel"));
        assert_eq!(key(&with, &mut ui, s2), Move::UiUpdate);

        // A blank with pencil marks: put straight down it changes
        // nothing, carried elsewhere it gives them.
        let pencilled = played(&state, "p2:1");
        assert_eq!(key(&pencilled, &mut ui, s1), Move::UiUpdate);
        assert_eq!((ui.drag_colour, ui.drag_pencil), (-1, 0b100));
        assert_eq!(label(&pencilled, &ui, s1), "Cancel");
        assert_eq!(key(&pencilled, &mut ui, s1), Move::UiUpdate);
        assert_eq!(ui.drag_colour, -2);
        assert_eq!(key(&pencilled, &mut ui, s1), Move::UiUpdate);
        assert_eq!(key(&pencilled, &mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!(label(&pencilled, &ui, s1), "Stipple");
        assert_eq!(key(&pencilled, &mut ui, s1), Move::Make("p2:4".into()));
        // A plain blank carried on to a blank: nothing; on to a colour:
        // cleared.
        assert_eq!(key(&with, &mut ui, s1), Move::UiUpdate);
        assert_eq!(key(&with, &mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!(label(&with, &ui, s1), "Clear");
        assert_eq!(key(&with, &mut ui, s1), Move::Make("C:1".into()));

        // The cursor stops at the edge, and that still counts as a
        // move of it.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 0));
        MapGame::set_cursor_visibility(&mut ui, false);
        assert_eq!(label(&state, &ui, s1), "");
        assert_eq!(MapGame::cursor_location(&ui, &ds, &state, &state.p), None);
        assert_eq!(key(&state, &mut ui, b'x' as i32), Move::Unused);
    }

    #[test]
    fn keyboard_play_matches_c() {
        // A whole game by keyboard on both: each colour carried from a
        // clue of that colour to every region that wants it. (The
        // cursor is on a square, so a region is reached at the first
        // square of it whose bottom quarter is its own.)
        for (p, seed) in [("20x15n30dn", "keys0"), ("8x8n12de", "keys1"), ("16x18n30dh", "keys2")] {
            let mut ours = Session::new(&export::map, Some(p), seed);
            let mut theirs = Session::new(c(), Some(p), seed);
            let (desc, aux) = rust_desc(p, seed);
            let state = game(p, &desc);
            let solved = played(&state, &aux);
            let (w, wh) = (state.p.w, (state.p.w * state.p.h) as usize);
            let square_of = |r: usize| {
                let i = (0..wh).find(|&i| state.map.map[BE * wh + i] == r as i32).expect("a square");
                (i as i32 % w, i as i32 / w)
            };
            let mut both = |b: i32| {
                ours.key(0, 0, b);
                theirs.key(0, 0, b);
            };
            both(ffi::CURSOR_SELECT);
            let mut at = (0, 0);
            for r in 0..state.p.n as usize {
                if state.map.immutable[r] {
                    continue;
                }
                let clue = (0..state.p.n as usize)
                    .find(|&k| state.map.immutable[k] && state.colouring[k] == solved.colouring[r])
                    .expect("a clue of each colour");
                for target in [clue, r] {
                    let to = square_of(target);
                    while at.0 != to.0 {
                        both(if at.0 < to.0 { ffi::CURSOR_RIGHT } else { ffi::CURSOR_LEFT });
                        at.0 += (to.0 - at.0).signum();
                    }
                    while at.1 != to.1 {
                        both(if at.1 < to.1 { ffi::CURSOR_DOWN } else { ffi::CURSOR_UP });
                        at.1 += (to.1 - at.1).signum();
                    }
                    both(ffi::CURSOR_SELECT);
                }
            }
            assert_same(&format!("{p} {seed}"), &theirs.transcript(), &ours.transcript());
        }
    }

    #[test]
    fn labels_and_preferences() {
        let state = small();
        let ds = drawstate(&state);
        let mut ui = MapGame::new_ui(Some(&state));
        let key = |ui: &mut Ui, b: u8| MapGame::interpret_move(&state, ui, Some(&ds), 0, 0, b as i32);
        assert_eq!(ui.show_labels, NO_LABELS);
        assert_eq!(key(&mut ui, b'l'), Move::UiUpdate);
        assert_eq!(ui.show_labels, REGION_LABELS);
        assert_eq!(key(&mut ui, b'C'), Move::UiUpdate);
        assert_eq!(ui.show_labels, COLOUR_LABELS);
        assert_eq!(key(&mut ui, b'c'), Move::UiUpdate);
        assert_eq!(ui.show_labels, NO_LABELS);
        assert_eq!(key(&mut ui, b'L'), Move::UiUpdate);
        assert_eq!(key(&mut ui, b'L'), Move::UiUpdate);
        assert_eq!(ui.show_labels, NO_LABELS);

        let (keys, arrows) = MapGame::request_keys(&state.p);
        let named: Vec<(&str, i32)> = keys.iter().map(|k| (k.label.as_deref().unwrap(), k.button)).collect();
        assert_eq!(named, [("Regions", b'L' as i32), ("Colours", b'C' as i32)]);
        assert!(keys.iter().all(|k| !k.needs_arrows));
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT_RIGHT);

        ui.show_labels = COLOUR_LABELS;
        ui.large_stipples = true;
        ui.flash_type = FLASH_ALL_TO_WHITE;
        let prefs = MapGame::get_prefs(&ui);
        assert_eq!(prefs.len(), 3);
        let chosen: Vec<i32> = prefs
            .iter()
            .map(|item| match item {
                ConfigItem::Choices { selected, .. } => *selected,
                _ => panic!("not a choice"),
            })
            .collect();
        assert_eq!(chosen, [FLASH_ALL_TO_WHITE, COLOUR_LABELS, 1]);
        assert!(
            matches!(&prefs[PREF_FLASH_TYPE], ConfigItem::Choices { kw: Some(kw), .. } if *kw == c"flash-type")
        );
        assert!(
            matches!(&prefs[PREF_SHOW_NUMBERS], ConfigItem::Choices { kw: Some(kw), .. } if *kw == c"show-labels")
        );
        assert!(
            matches!(&prefs[PREF_STIPPLE_STYLE], ConfigItem::Choices { kw: Some(kw), .. } if *kw == c"stipple-style")
        );
    }

    #[test]
    fn finishing_flashes_unless_solve_did_it() {
        let state = small();
        let last = played(&state, "1:1;0:2;2:3");
        assert!(!last.completed && MapGame::status(&last) == 0);
        let done = played(&last, "3:4");
        assert!(done.completed && !done.cheated && MapGame::status(&done) == 1);
        let mut ui = MapGame::new_ui(Some(&state));
        assert_eq!(MapGame::flash_length(&last, &done, 1, &mut ui), 0.3);
        ui.flash_type = FLASH_EACH_TO_WHITE;
        assert_eq!(MapGame::flash_length(&last, &done, 1, &mut ui), 0.5);
        ui.flash_type = FLASH_ALL_TO_WHITE;
        assert_eq!(MapGame::flash_length(&last, &done, 1, &mut ui), 0.3);
        assert_eq!(MapGame::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert_eq!(MapGame::flash_length(&state, &last, 1, &mut ui), 0.0);
        assert_eq!(MapGame::anim_length(&last, &done, 1, &mut ui), 0.0);
        assert!(MapGame::changed_state(&mut ui, Some(&last), &done));
        assert!(!MapGame::changed_state(&mut ui, Some(&done), &done));
        assert!(!MapGame::changed_state(&mut ui, None, &done));
        let solved = played(&state, &format!("S;{SMALL_ANSWER}"));
        assert!(solved.completed && solved.cheated);
        assert_eq!(MapGame::flash_length(&state, &solved, 1, &mut ui), 0.0);
        assert!(!MapGame::changed_state(&mut ui, Some(&state), &solved));
        // Once finished it stays so, whatever is done to it after.
        assert!(played(&done, "C:1").completed);
        // Two regions the same across a border: not finished, with
        // every region coloured.
        let wrong = played(&state, "1:1;0:2;2:3;1:4");
        assert!(wrong.colouring.iter().all(|&c| c >= 0) && !wrong.completed);
        // Nor with one left blank.
        assert!(!played(&state, "1:1;0:2;2:3;p3:4").completed);
    }

    #[test]
    fn a_level_that_is_not_to_be_had_is_given_up() {
        // On a few maps the C never comes back: no map of ten regions
        // on four squares by four needs Hard's reasoning, and it gives
        // up only for fewer than nine regions or more than two for
        // every three squares. The port gives up after a while for the
        // rest too, and takes a puzzle of any level.
        for p in ["4x4n10dh", "4x4n9du", "2x8n9dh", "3x5n10du"] {
            let (desc, aux) = with_original_generators(false, || rust_desc(p, "giveup"));
            let state = game(p, &desc);
            assert_eq!(grade(&state, state.p.diff), 1, "{p}");
            assert!(played(&state, &aux).completed);
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None);
        }
        // Where the C finds one soon enough, that is the one.
        for p in ["6x6n12du", "8x8n12du", "10x10n66dh"] {
            let ours = with_original_generators(false, || rust_desc(p, "soon"));
            assert_eq!(ours, c_desc(p, "soon"), "{p}");
        }
    }

    /// The first seed (of those named for `tag`) for which the C's
    /// search for a colouring goes on too long, if `stuck`, or does
    /// not.
    fn seed_where_colouring(p: &str, tag: &str, stuck: bool) -> String {
        let p = params(p);
        (0..3000)
            .map(|k| format!("{tag}{k}"))
            .find(|seed| {
                let mut rs = RandomState::new(seed.as_bytes());
                let map = genmap(p.w, p.h, p.n, &mut rs);
                let graph = Graph::new(p.w, p.h, p.n, &map);
                let n = p.n as usize;
                fourcolour_within(&graph, &mut rs, n + COLOURING_WORK / n).is_none() == stuck
            })
            .unwrap_or_else(|| panic!("no seed for {tag}"))
    }

    #[test]
    fn maps_the_c_cannot_colour_are_coloured_another_way() {
        // The C's search for a colouring goes wrong on about one map in
        // a hundred at 75 regions, where it then takes seconds or far
        // longer, on a third of them at 300 and on all of them at 1250.
        // Such a map gets its colouring another way, and the puzzle is
        // one like any other.
        for (p, diff) in
            [("30x25n75dn", DIFF_NORMAL), ("50x50n300dh", DIFF_HARD), ("40x40n200du", DIFF_RECURSE)]
        {
            let seed = seed_where_colouring(p, &format!("stuck{}x", p.len() + diff as usize), true);
            let (desc, aux) = with_original_generators(false, || rust_desc(p, &seed));
            let state = game(p, &desc);
            assert_eq!(grade(&state, diff), 1, "{p} {seed}");
            assert_eq!(grade(&state, diff - 1), 2, "{p} {seed}");
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None);
            let ours = rust_play(p, &desc, &[&aux]).unwrap();
            assert_eq!(Ok(&ours), c_play(p, &desc, &[&aux]).as_ref());
            assert!(ours[1].2);
        }
        // Where the search does finish, the puzzle is the C's, with
        // "Original generators" or without.
        for p in ["30x25n75dn", "50x50n300dh"] {
            let seed = seed_where_colouring(p, "fine", false);
            let theirs = c_desc(p, &seed);
            assert_eq!(with_original_generators(false, || rust_desc(p, &seed)), theirs, "{p} {seed}");
            assert_eq!(with_original_generators(true, || rust_desc(p, &seed)), theirs, "{p} {seed}");
        }
    }

    #[test]
    fn large_maps_are_made_at_the_level_asked_for() {
        for (p, diff) in [
            ("100x100n1250de", DIFF_EASY),
            ("100x100n1250dn", DIFF_NORMAL),
            ("100x100n1250dh", DIFF_HARD),
            ("70x70n2000dn", DIFF_NORMAL),
            ("150x40n700dh", DIFF_HARD),
        ] {
            let (desc, aux) = with_original_generators(false, || rust_desc(p, "large"));
            let state = game(p, &desc);
            assert_eq!(grade(&state, diff), 1, "{p}");
            assert_eq!(grade(&state, diff - 1), 2, "{p}");
            assert!(played(&state, &aux).completed, "{p}");
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None);
            assert_eq!(rust_solve(p, &desc, &[]), c_solve(p, &desc, &[]), "{p}");
        }
        // Unreasonable: beyond Hard, and with the one answer. (Checked
        // by the search for another, since the solver's own recursion
        // is what cannot be waited for at this size.)
        let p = "100x100n1250du";
        let (desc, aux) = with_original_generators(false, || rust_desc(p, "large"));
        let state = game(p, &desc);
        assert_eq!(grade(&state, DIFF_HARD), 2);
        let solved = played(&state, &aux);
        assert!(solved.completed);
        let graph = &state.map.graph;
        let mut unique = Uniqueness::new(graph.n());
        unique.possible.fill(15);
        for (i, &c) in state.colouring.iter().enumerate() {
            if c >= 0 {
                assert!(unique.assign(graph, i, 1 << c));
            }
        }
        // Whatever the clues settle is as in the answer.
        for i in 0..graph.n() {
            assert!(unique.possible[i] & (1 << solved.colouring[i]) != 0);
        }
    }
}
