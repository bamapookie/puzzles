//! Undead: place ghosts, vampires and zombies in a grid of mirrors so that
//! the right number of monsters is seen along every line of sight.
//!
//! Ported from `undead.c` in Simon Tatham's Portable Puzzle Collection
//! (the puzzle is by Steffen Bauer).
//!
//! The C tries every combination of monsters along a line of sight, and
//! every combination on the whole board when that is not enough, which
//! takes three times as long for each monster more. Here the same
//! questions are answered by counting (see [`narrow_path`], [`Views`] and
//! [`count_solutions`]): the answers, and so the puzzles made, are the
//! same, but a long line of sight costs little.

use crate::ffi;
use crate::game::{ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_TEXT: i32 = 2;
const COL_ERROR: i32 = 3;
const COL_HIGHLIGHT: i32 = 4;
const COL_FLASH: i32 = 5;
const COL_MONSTER_OUTLINE: i32 = 6;
const COL_MONSTER_EYES: i32 = 7;
const COL_GHOST: i32 = 8;
const COL_ZOMBIE: i32 = 9;
const COL_VAMPIRE: i32 = 10;
const COL_DONE: i32 = 11;
const NCOLOURS: usize = 12;

const PREF_PENCIL_KEEP_HIGHLIGHT: usize = 0;
const PREF_MONSTERS: usize = 1;

const DIFF_EASY: i32 = 0;
const DIFF_NORMAL: i32 = 1;
const DIFF_TRICKY: i32 = 2;
const DIFFCOUNT: i32 = 3;
const DIFF_NAMES: [&str; 3] = ["Easy", "Normal", "Tricky"];
const DIFF_CHARS: &[u8; 3] = b"ent";

const FLASH_TIME: f32 = 0.7;

// What a square of the grid holds. (The squares round the edge hold the
// numbers of monsters seen from them instead.)
const CELL_EMPTY: i32 = 0;
const CELL_MIRROR_L: i32 = 1;
const CELL_MIRROR_R: i32 = 2;
const CELL_GHOST: i32 = 3;
const CELL_VAMPIRE: i32 = 4;
const CELL_ZOMBIE: i32 = 5;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Dir {
    None,
    Up,
    Right,
    Left,
    Down,
}

// A monster, or the monsters a square may still hold, is a set of these.
const GHOST: i32 = 1;
const VAMPIRE: i32 = 2;
const ZOMBIE: i32 = 4;
const ANY: i32 = 7;

/// The greatest number of squares the C allows a grid, and the longest
/// side allowed here.
const C_MAX_AREA: i32 = 54;
const MAX_SIDE: i32 = 40;
/// How many guesses the generator for larger grids lets one check for a
/// second solution take.
const SEARCH_BUDGET: i64 = 300;
/// How many of the monsters a normal puzzle needs given are taken back
/// to make a tricky one, and how many grids are tried for one that
/// allows any.
const TRICKY_STEPS: i32 = 4;
const TRICKY_ATTEMPTS: i32 = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    w: i32,
    h: i32,
    diff: i32,
}

const fn preset(w: i32, h: i32, diff: i32) -> Params {
    Params { w, h, diff }
}

const PRESETS: [Params; 8] = [
    preset(4, 4, DIFF_EASY),
    preset(4, 4, DIFF_NORMAL),
    preset(4, 4, DIFF_TRICKY),
    preset(5, 5, DIFF_EASY),
    preset(5, 5, DIFF_NORMAL),
    preset(5, 5, DIFF_TRICKY),
    preset(7, 7, DIFF_EASY),
    preset(7, 7, DIFF_NORMAL),
];
const DEFAULT_PRESET: usize = 1;

/// A line of sight: from one clue, by way of the mirrors, to another.
struct Path {
    /// What is at each step: a monster's number, or -1 for a mirror.
    p: Vec<i32>,
    /// Where each step is in the grid.
    xy: Vec<usize>,
    /// The clues at the two ends, numbered clockwise from the top left.
    grid_start: i32,
    grid_end: i32,
    /// The monsters on the way, each once, in the order first met.
    mapping: Vec<i32>,
    sightings_start: i32,
    sightings_end: i32,
    /// For each of `mapping`, how many times it is seen from the start
    /// and from the end if it is a ghost, a vampire or a zombie. (A line
    /// can cross a square twice.)
    seen: Vec<[(i32, i32); 3]>,
}

impl Path {
    fn num_monsters(&self) -> i32 {
        self.mapping.len() as i32
    }
}

/// The parts of a game that no move changes.
struct Common {
    params: Params,
    wh: usize,
    num_ghosts: i32,
    num_vampires: i32,
    num_zombies: i32,
    num_total: i32,
    paths: Vec<Path>,
    /// (w+2) by (h+2): the grid with the clues round it.
    grid: Vec<i32>,
    /// For each square of that, the number of its monster; -1 for a
    /// mirror and -2 for a clue or a corner.
    xinfo: Vec<i32>,
    /// Which monsters the description gave.
    fixed: Vec<bool>,
}

impl Common {
    fn nums(&self) -> [i32; 3] {
        [self.num_ghosts, self.num_vampires, self.num_zombies]
    }
}

#[derive(Clone)]
pub struct State {
    common: Rc<Common>,
    guess: Vec<i32>,
    pencils: Vec<u8>,
    cell_errors: Vec<bool>,
    hint_errors: Vec<bool>,
    hints_done: Vec<bool>,
    count_errors: [bool; 3],
    solved: bool,
    cheated: bool,
}

pub struct Ui {
    hx: i32,
    hy: i32,
    hshow: bool,
    hpencil: bool,
    hcursor: bool,
    ascii: bool,
    /// Whether a highlight put there with the mouse stays after a
    /// monster or a pencil mark is entered.
    pencil_keep_highlight: bool,
}

pub struct DrawState {
    tilesize: i32,
    started: bool,
    w: i32,
    h: i32,
    monsters: Vec<i32>,
    pencils: Vec<u8>,
    count_errors: [bool; 3],
    cell_errors: Vec<bool>,
    hint_errors: Vec<bool>,
    hints_done: Vec<bool>,
    hx: i32,
    hy: i32,
    hshow: bool,
    hpencil: bool,
    hflash: bool,
    ascii: bool,
    // Where the three monsters above the grid were drawn, for taps.
    counts_y1: i32,
    counts_y2: i32,
    counts_ghost_x1: i32,
    counts_ghost_x2: i32,
    counts_vampire_x1: i32,
    counts_vampire_x2: i32,
    counts_zombie_x1: i32,
    counts_zombie_x2: i32,
}

impl DrawState {
    /// Notes where the three monsters above the grid are drawn.
    fn place_counts(&mut self) {
        let ts = self.tilesize;
        let counts_mid = ts / 4 + (self.w + 2) * ts / 2 + ts / 4;
        self.counts_y1 = 3 * ts / 4 - 2 * ts / 5;
        self.counts_y2 = 3 * ts / 4 + 2 * ts / 5;
        self.counts_ghost_x1 = counts_mid - 3 * ts / 2 - ts / 3 - 2 * ts / 5;
        self.counts_ghost_x2 = self.counts_ghost_x1 + 4 * ts / 5;
        self.counts_vampire_x1 = counts_mid - 4 * ts / 5;
        self.counts_vampire_x2 = counts_mid;
        self.counts_zombie_x1 = counts_mid + 3 * ts / 2 - ts / 3 - 2 * ts / 5;
        self.counts_zombie_x2 = self.counts_zombie_x1 + 4 * ts / 5;
    }
}

/// Where clue `rangeno` is, and which way it looks.
fn range2grid(mut rangeno: i32, width: i32, height: i32) -> (i32, i32, Dir) {
    if rangeno < 0 {
        return (0, 0, Dir::None);
    }
    if rangeno < width {
        return (rangeno + 1, 0, Dir::Down);
    }
    rangeno -= width;
    if rangeno < height {
        return (width + 1, rangeno + 1, Dir::Left);
    }
    rangeno -= height;
    if rangeno < width {
        return (width - rangeno, height + 1, Dir::Up);
    }
    rangeno -= width;
    if rangeno < height {
        return (0, height - rangeno, Dir::Right);
    }
    (0, 0, Dir::None)
}

/// The number of the clue at (x, y), or -1 if there is none there.
fn grid2range(x: i32, y: i32, w: i32, h: i32) -> i32 {
    if x > 0 && x < w + 1 && y > 0 && y < h + 1 {
        return -1;
    }
    if x < 0 || x > w + 1 || y < 0 || y > h + 1 {
        return -1;
    }
    if (x == 0 || x == w + 1) && (y == 0 || y == h + 1) {
        return -1;
    }
    if y == 0 {
        return x - 1;
    }
    if x == w + 1 {
        return y - 1 + w;
    }
    if y == h + 1 {
        return 2 * w + h - x;
    }
    2 * (w + h) - y
}

/// The lines of sight through a grid, in the order of their first clues.
fn make_paths(w: i32, h: i32, grid: &[i32], xinfo: &[i32]) -> Vec<Path> {
    let at = |x: i32, y: i32| (x + y * (w + 2)) as usize;
    let mut paths: Vec<Path> = Vec::with_capacity((w + h) as usize);

    for i in 0..2 * (w + h) {
        // The same line from its other end is there already.
        if paths.iter().any(|path| path.grid_end == i) {
            continue;
        }

        let (mut x, mut y, mut dir) = range2grid(i, w, h);
        let sightings_start = grid[at(x, y)];
        let (mut p, mut xy) = (Vec::new(), Vec::new());
        let (grid_end, sightings_end);
        loop {
            match dir {
                Dir::Down => y += 1,
                Dir::Left => x -= 1,
                Dir::Up => y -= 1,
                Dir::Right => x += 1,
                Dir::None => {}
            }

            let r = grid2range(x, y, w, h);
            if r != -1 {
                grid_end = r;
                sightings_end = grid[at(x, y)];
                break;
            }

            xy.push(at(x, y));
            match grid[at(x, y)] {
                CELL_MIRROR_L => {
                    p.push(-1);
                    dir = match dir {
                        Dir::Down => Dir::Right,
                        Dir::Left => Dir::Up,
                        Dir::Up => Dir::Left,
                        Dir::Right => Dir::Down,
                        Dir::None => Dir::None,
                    };
                }
                CELL_MIRROR_R => {
                    p.push(-1);
                    dir = match dir {
                        Dir::Down => Dir::Left,
                        Dir::Left => Dir::Down,
                        Dir::Up => Dir::Right,
                        Dir::Right => Dir::Up,
                        Dir::None => Dir::None,
                    };
                }
                _ => p.push(xinfo[at(x, y)]),
            }
        }

        let mut mapping: Vec<i32> = Vec::new();
        for &m in &p {
            if m != -1 && !mapping.contains(&m) {
                mapping.push(m);
            }
        }

        // A ghost is seen only in a mirror, a vampire only directly and
        // a zombie either way.
        let mut seen = vec![[(0, 0); 3]; mapping.len()];
        let last_mirror = p.iter().rposition(|&m| m == -1);
        let mut mirror = false;
        for (k, &m) in p.iter().enumerate() {
            if m == -1 {
                mirror = true;
                continue;
            }
            let j = mapping.iter().position(|&other| other == m).unwrap();
            let mirror_after = last_mirror.is_some_and(|last| last > k);
            seen[j][0].0 += mirror as i32;
            seen[j][0].1 += mirror_after as i32;
            seen[j][1].0 += !mirror as i32;
            seen[j][1].1 += !mirror_after as i32;
            seen[j][2].0 += 1;
            seen[j][2].1 += 1;
        }

        paths.push(Path { p, xy, grid_start: i, grid_end, mapping, sightings_start, sightings_end, seen });
    }
    paths
}

/// Puts the lines of sight in the order the solver takes them: fewest
/// monsters first.
///
/// (The C calls the C library's `qsort`, which may leave lines with as
/// many monsters as each other in any order. This keeps them in the order
/// they were found, as the GNU library's does.)
fn sort_paths(paths: &mut [Path]) {
    paths.sort_by_key(|path| path.mapping.len());
}

/// The monsters seen along a line from one end, and the squares on it
/// still open (once for each time the line crosses them).
fn sightings(path: &Path, guess: &[i32], from_end: bool) -> (i32, i32) {
    let (mut count, mut unfilled) = (0, 0);
    let mut mirror = false;
    let mut step = |m: i32| {
        if m == -1 {
            mirror = true;
        } else {
            match guess[m as usize] {
                GHOST if mirror => count += 1,
                VAMPIRE if !mirror => count += 1,
                ZOMBIE => count += 1,
                ANY => unfilled += 1,
                _ => {}
            }
        }
    };
    if from_end {
        path.p.iter().rev().for_each(|&m| step(m));
    } else {
        path.p.iter().for_each(|&m| step(m));
    }
    (count, unfilled)
}

/// The monster types in a set, as indices 0 to 2.
fn types(set: i32) -> impl Iterator<Item = usize> {
    (0..3).filter(move |t| set & (1 << t) != 0)
}

/// Removes from the monsters of one line those that are in none of the
/// ways to fill the line that show its two clues and do not take more of
/// any monster than the puzzle has.
///
/// The C finds the ways by trying every combination. Here the monsters
/// are taken in turn, keeping the set of totals (seen from each end, and
/// of each kind where that could matter) that can be reached so far, and
/// then back again, keeping those from which the clues can still be met.
fn narrow_path(path: &Path, nums: [i32; 3], guess: &mut [i32]) {
    let n = path.mapping.len();
    let domain: Vec<i32> = path.mapping.iter().map(|&m| guess[m as usize] & ANY).collect();

    // What is left of each kind for this line once those placed for
    // certain elsewhere are taken off.
    let mut cap = nums;
    for (i, &g) in guess.iter().enumerate() {
        if let Some(t) = [GHOST, VAMPIRE, ZOMBIE].iter().position(|&one| one == g) {
            if !path.mapping.contains(&(i as i32)) {
                cap[t] -= 1;
            }
        }
    }

    let mut possible = vec![0; n];
    'found: {
        // A monster with nothing left to be has no way to fill the line.
        // (The C reads memory it never set for one; whatever it finds
        // there, the square stays impossible, which is all that shows.)
        if cap.iter().any(|&c| c < 0) || domain.contains(&0) {
            break 'found;
        }
        let (target_s, target_e) = (path.sightings_start, path.sightings_end);
        if target_s < 0 || target_e < 0 {
            break 'found;
        }

        // A kind needs counting only if the line could take too many.
        let mut tracked = [false; 3];
        for t in 0..3 {
            let most = domain.iter().filter(|&&d| d & (1 << t) != 0).count() as i32;
            tracked[t] = cap[t] < most;
        }

        type Key = [i32; 5];
        let advance = |from: &Key, j: usize, t: usize| -> Option<Key> {
            let mut to = *from;
            to[0] += path.seen[j][t].0;
            to[1] += path.seen[j][t].1;
            if to[0] > target_s || to[1] > target_e {
                return None;
            }
            if tracked[t] {
                to[2 + t] += 1;
                if to[2 + t] > cap[t] {
                    return None;
                }
            }
            Some(to)
        };

        let mut reached: Vec<Vec<Key>> = Vec::with_capacity(n + 1);
        reached.push(vec![[0; 5]]);
        for j in 0..n {
            let mut next: Vec<Key> = Vec::new();
            for from in &reached[j] {
                next.extend(types(domain[j]).filter_map(|t| advance(from, j, t)));
            }
            next.sort_unstable();
            next.dedup();
            if next.is_empty() {
                break 'found;
            }
            reached.push(next);
        }

        let mut good: Vec<Key> =
            reached[n].iter().filter(|key| key[0] == target_s && key[1] == target_e).copied().collect();
        for j in (0..n).rev() {
            let mut good_before = Vec::new();
            for from in &reached[j] {
                let mut any = false;
                for t in types(domain[j]) {
                    if advance(from, j, t).is_some_and(|to| good.binary_search(&to).is_ok()) {
                        possible[j] |= 1 << t;
                        any = true;
                    }
                }
                if any {
                    good_before.push(*from);
                }
            }
            good = good_before;
            if good.is_empty() {
                possible.fill(0);
                break 'found;
            }
        }
    }

    for (&m, &can) in path.mapping.iter().zip(&possible) {
        guess[m as usize] &= can;
    }
}

/// One pass of the solver over every line of sight in turn. Returns
/// whether no square is left with more than one monster it could hold.
fn solve_iterative(paths: &[Path], nums: [i32; 3], guess: &mut [i32]) -> bool {
    for path in paths {
        if !path.mapping.is_empty() {
            narrow_path(path, nums, guess);
        }
    }
    !guess.iter().any(|&g| matches!(g, 3 | 5 | 6 | 7))
}

/// Counts, up to two, the ways to fill every open square from what it may
/// still hold so that all the clues and the numbers of monsters are met,
/// keeping the first found in `first`.
///
/// (The C tries every combination; this narrows the lines after each
/// guess and stops at the second solution.)
fn count_solutions(
    paths: &[Path],
    nums: [i32; 3],
    mut guess: Vec<i32>,
    count: &mut i32,
    first: &mut Option<Vec<i32>>,
    budget: &mut i64,
) {
    // Out of patience: say there is more than one, which is the safe
    // answer for the one caller that sets a limit.
    *budget -= 1;
    if *budget < 0 {
        *count = 2;
        return;
    }
    loop {
        let before = guess.clone();
        solve_iterative(paths, nums, &mut guess);
        if guess.contains(&0) {
            return;
        }
        if guess == before {
            break;
        }
    }

    let open = guess
        .iter()
        .enumerate()
        .filter(|(_, &g)| matches!(g, 3 | 5 | 6 | 7))
        .min_by_key(|(_, &g)| g.count_ones())
        .map(|(i, _)| i);
    let Some(open) = open else {
        *count += 1;
        if first.is_none() {
            *first = Some(guess);
        }
        return;
    };
    for t in types(guess[open]) {
        let mut tried = guess.clone();
        tried[open] = 1 << t;
        count_solutions(paths, nums, tried, count, first, budget);
        if *count > 1 {
            return;
        }
    }
}

/// Finishes a puzzle the line-by-line solver could not, if it has exactly
/// one solution.
fn solve_bruteforce(paths: &[Path], nums: [i32; 3], guess: &mut [i32]) -> bool {
    // A line with no monster on it shows none, whatever is put anywhere.
    // (The line-by-line solver does not look at such lines.)
    if paths.iter().any(|p| p.mapping.is_empty() && (p.sightings_start != 0 || p.sightings_end != 0)) {
        return false;
    }
    let mut count = 0;
    let mut first = None;
    count_solutions(paths, nums, guess.to_vec(), &mut count, &mut first, &mut i64::MAX.clone());
    if let Some(first) = first {
        guess.copy_from_slice(&first);
    }
    count == 1
}

/// The ways to fill one line of sight, sorted by what they show.
struct Views {
    /// The most that can be seen from either end, plus one.
    limit: usize,
    /// After each monster in turn, for each pair of totals seen so far,
    /// how many ways give it: 0, 1, or 2 for more.
    ways: Vec<Vec<u8>>,
}

impl Views {
    fn new(path: &Path, domain: &[i32]) -> Views {
        let limit = path.p.len() + 1;
        let mut ways = Vec::with_capacity(domain.len() + 1);
        let mut start = vec![0u8; limit * limit];
        start[0] = 1;
        ways.push(start);
        for (j, &d) in domain.iter().enumerate() {
            let mut next = vec![0u8; limit * limit];
            for (at, &count) in ways[j].iter().enumerate() {
                if count == 0 {
                    continue;
                }
                for t in types(d) {
                    let (s, e) = path.seen[j][t];
                    let to = at + s as usize * limit + e as usize;
                    next[to] = (next[to] + count).min(2);
                }
            }
            ways.push(next);
        }
        Views { limit, ways }
    }

    /// The fillings that show something no other filling shows, in the
    /// order the C comes to them (ghost before vampire before zombie,
    /// the first monster of the line counting most).
    fn unique(&self, path: &Path, domain: &[i32]) -> Vec<Vec<i32>> {
        let n = domain.len();
        let mut out = Vec::new();
        for (view, &count) in self.ways[n].iter().enumerate() {
            if count != 1 {
                continue;
            }
            // Walk back along the one way there.
            let mut filling = vec![0; n];
            let (mut from_start, mut from_end) = (view / self.limit, view % self.limit);
            for j in (0..n).rev() {
                for t in types(domain[j]) {
                    let (s, e) = (path.seen[j][t].0 as usize, path.seen[j][t].1 as usize);
                    if s <= from_start
                        && e <= from_end
                        && self.ways[j][(from_start - s) * self.limit + from_end - e] != 0
                    {
                        filling[j] = 1 << t;
                        from_start -= s;
                        from_end -= e;
                        break;
                    }
                }
            }
            out.push(filling);
        }
        out.sort();
        out
    }
}

/// Fills one line of sight, where it can be done, with monsters that
/// nothing else placed there would show as the same two clues.
fn get_unique(path: &Path, guess: &mut [i32], rs: &mut RandomState) {
    let domain: Vec<i32> = path.mapping.iter().map(|&m| guess[m as usize]).collect();
    let unique = Views::new(path, &domain).unique(path, &domain);
    if !unique.is_empty() {
        let chosen = &unique[rs.upto(unique.len() as _) as usize];
        for (&m, &monster) in path.mapping.iter().zip(chosen) {
            guess[m as usize] = monster;
        }
    }
}

/// The numbers of ghosts, vampires and zombies placed, and of squares
/// not yet settled.
fn count_monsters(guess: &[i32]) -> ([i32; 3], i32) {
    let mut counts = [0; 3];
    let mut none = 0;
    for &g in guess {
        match g {
            GHOST => counts[0] += 1,
            VAMPIRE => counts[1] += 1,
            ZOMBIE => counts[2] += 1,
            _ => none += 1,
        }
    }
    (counts, none)
}

/// Runs the line-by-line solver until it gets no further. Returns
/// whether it finished, how many passes it took and whether some square
/// was left with nothing it could hold. `stop_when_inconsistent` is for
/// Solve; the generator's puzzles always have an answer.
fn solve_by_lines(
    paths: &[Path],
    nums: [i32; 3],
    guess: &mut [i32],
    stop_when_inconsistent: bool,
) -> (bool, i32, bool) {
    let mut depth = 0;
    let mut inconsistent = false;
    loop {
        let old = guess.to_vec();
        let solved = solve_iterative(paths, nums, guess);
        depth += 1;
        inconsistent |= guess.contains(&0);
        if solved || old == guess || (stop_when_inconsistent && inconsistent) {
            return (solved, depth, inconsistent);
        }
    }
}

/// A grid in the making: the squares with the clues round them, as in
/// [`Common`].
struct Layout {
    grid: Vec<i32>,
    xinfo: Vec<i32>,
    num_total: i32,
}

/// Mirrors at random, and squares for monsters; or nothing if there are
/// too few monsters for a puzzle, or too many or too few mirrors.
fn random_layout(w: i32, h: i32, rs: &mut RandomState) -> Option<Layout> {
    let at = |x: i32, y: i32| (x + y * (w + 2)) as usize;
    let wh = ((w + 2) * (h + 2)) as usize;
    let mut grid = vec![0; wh];
    let mut xinfo = vec![0; wh];

    let mut num_total = 0;
    for y in 1..=h {
        for x in 1..=w {
            let c = rs.upto(5);
            if c >= 2 {
                grid[at(x, y)] = CELL_EMPTY;
                xinfo[at(x, y)] = num_total;
                num_total += 1;
            } else {
                grid[at(x, y)] = if c == 0 { CELL_MIRROR_L } else { CELL_MIRROR_R };
                xinfo[at(x, y)] = -1;
            }
        }
    }

    if num_total <= 4 {
        return None;
    }
    let ratio = num_total as f32 / (w * h) as f32;
    if !(0.48f32..=0.78f32).contains(&ratio) {
        return None;
    }
    Some(Layout { grid, xinfo, num_total })
}

/// Monsters for every square: lines are filled so that each shows what
/// nothing else in it would, until few enough squares are open (nearly
/// all the grid for an easy puzzle, less for the others), and the rest
/// get any monster. Returns nothing if the monsters are not mixed enough
/// for a puzzle.
fn place_monsters(
    params: &Params,
    paths: &[Path],
    num_total: i32,
    rs: &mut RandomState,
) -> Option<(Vec<i32>, [i32; 3])> {
    let (w, h) = (params.w, params.h);
    let filling = match params.diff {
        DIFF_EASY => 2,
        DIFF_NORMAL => (w + h).min(num_total / 2),
        DIFF_TRICKY => (w + h).max(num_total / 2),
        _ => 0,
    };
    let mut guess = vec![ANY; num_total as usize];
    for path in paths {
        if count_monsters(&guess).1 <= filling {
            break;
        }
        if !path.mapping.is_empty() {
            get_unique(path, &mut guess, rs);
        }
    }
    for g in guess.iter_mut() {
        if *g == ANY {
            *g = [GHOST, VAMPIRE, ZOMBIE][rs.upto(3) as usize];
        }
    }

    // One kind of monster alone is trivial, and a tricky puzzle wants
    // at least two of each.
    let (nums, _) = count_monsters(&guess);
    if nums.iter().filter(|&&n| n == 0).count() >= 2 {
        return None;
    }
    if params.diff == DIFF_TRICKY && nums.iter().any(|&n| n <= 1) {
        return None;
    }
    Some((guess, nums))
}

/// Works out the clues the monsters give and writes them round the grid.
fn set_clues(w: i32, h: i32, layout: &mut Layout, paths: &mut [Path], guess: &[i32]) {
    let at = |x: i32, y: i32| (x + y * (w + 2)) as usize;
    for path in paths.iter_mut() {
        path.sightings_start = sightings(path, guess, false).0;
        path.sightings_end = sightings(path, guess, true).0;
        let (x, y, _) = range2grid(path.grid_start, w, h);
        layout.grid[at(x, y)] = path.sightings_start;
        let (x, y, _) = range2grid(path.grid_end, w, h);
        layout.grid[at(x, y)] = path.sightings_end;
    }
}

/// The description: the numbers of monsters, the grid as mirrors, given
/// monsters and runs of other squares, and the clues. `given` holds the
/// monster of each square that is to be shown from the start, or 0.
fn describe(w: i32, h: i32, layout: &Layout, nums: [i32; 3], given: &[i32]) -> String {
    let at = |x: i32, y: i32| (x + y * (w + 2)) as usize;
    let mut desc = format!("{},{},{},", nums[0], nums[1], nums[2]);
    let mut count = 0u8;
    for y in 1..=h {
        for x in 1..=w {
            if count > 25 {
                desc.push('z');
                count -= 26;
            }
            let letter = match layout.grid[at(x, y)] {
                CELL_MIRROR_L => 'L',
                CELL_MIRROR_R => 'R',
                _ => match given[layout.xinfo[at(x, y)] as usize] {
                    GHOST => 'G',
                    VAMPIRE => 'V',
                    ZOMBIE => 'Z',
                    _ => {
                        count += 1;
                        continue;
                    }
                },
            };
            if count > 0 {
                desc.push((count - 1 + b'a') as char);
            }
            desc.push(letter);
            count = 0;
        }
    }
    if count > 0 {
        desc.push((count - 1 + b'a') as char);
    }
    for r in 0..2 * (w + h) {
        let (x, y, _) = range2grid(r, w, h);
        write!(desc, ",{}", layout.grid[at(x, y)]).unwrap();
    }
    desc
}

/// A puzzle made as the C makes it: grids at random until one comes out
/// at the difficulty asked for.
fn generate(params: &Params, rs: &mut RandomState) -> String {
    let (w, h) = (params.w, params.h);

    loop {
        let Some(mut layout) = random_layout(w, h, rs) else { continue };
        let mut paths = make_paths(w, h, &layout.grid, &layout.xinfo);

        // No line of sight may be too long for the difficulty.
        let max_length = match params.diff {
            DIFF_EASY => w.min(h) + 1,
            DIFF_NORMAL => (w.max(h) * 3) / 2,
            _ => 9,
        };
        if paths.iter().any(|path| path.num_monsters() > max_length) {
            continue;
        }
        sort_paths(&mut paths);

        let Some((mut guess, nums)) = place_monsters(params, &paths, layout.num_total, rs) else { continue };
        set_clues(w, h, &mut layout, &mut paths, &guess);

        // Solve it, to see how hard it is.
        guess.fill(ANY);
        let (solved_iterative, iterative_depth, inconsistent) =
            solve_by_lines(&paths, nums, &mut guess, false);
        let mut solved_bruteforce = false;
        let mut count_ambiguous = 0;
        if params.diff != DIFF_EASY && !solved_iterative && !inconsistent {
            count_ambiguous = count_monsters(&guess).1;
            solved_bruteforce = solve_bruteforce(&paths, nums, &mut guess);
        }

        let wanted = !inconsistent
            && match params.diff {
                DIFF_EASY => solved_iterative && iterative_depth <= 3,
                DIFF_NORMAL => {
                    (solved_iterative && iterative_depth > 3) || (solved_bruteforce && count_ambiguous < 4)
                }
                DIFF_TRICKY => solved_bruteforce && iterative_depth > 0 && count_ambiguous >= 4,
                _ => false,
            };
        if wanted {
            return describe(w, h, &layout, nums, &vec![0; layout.num_total as usize]);
        }
    }
}

/// A puzzle for a grid larger than the C allows, where grids made at
/// random practically never come out with one solution: some of the
/// monsters are given from the start, as a description may have it
/// (though the C never writes one that does).
///
/// Monsters are given at random, wherever the solver is stuck, until it
/// can finish line by line. That is an Easy puzzle. For Normal each one
/// given is then taken back if the puzzle can still be solved that way
/// without it; and for Tricky a few more are taken back where there is
/// still only one solution, so that it takes more than the lines one at
/// a time to find it.
fn generate_large(params: &Params, rs: &mut RandomState) -> String {
    let (w, h) = (params.w, params.h);
    // The monsters of a tricky puzzle are placed as for a normal one:
    // the C's way for tricky puzzles leaves so much to chance that a
    // quarter of a large grid would have to be given.
    let placing = Params { diff: params.diff.min(DIFF_NORMAL), ..params.clone() };
    let mut attempts = 0;

    loop {
        let Some(mut layout) = random_layout(w, h, rs) else { continue };
        let mut paths = make_paths(w, h, &layout.grid, &layout.xinfo);
        sort_paths(&mut paths);
        let Some((solution, nums)) = place_monsters(&placing, &paths, layout.num_total, rs) else { continue };
        set_clues(w, h, &mut layout, &mut paths, &solution);

        let n = solution.len();
        let mut given = vec![0; n];
        let mut guess = vec![ANY; n];
        loop {
            solve_by_lines(&paths, nums, &mut guess, false);
            let open: Vec<usize> = (0..n).filter(|&i| guess[i] != solution[i]).collect();
            if open.is_empty() {
                break;
            }
            let i = open[rs.upto(open.len() as _) as usize];
            given[i] = solution[i];
            guess[i] = solution[i];
        }

        if params.diff != DIFF_EASY {
            let mut order: Vec<usize> = (0..n).filter(|&i| given[i] != 0).collect();
            rs.shuffle(&mut order);
            let start =
                |given: &[i32]| -> Vec<i32> { given.iter().map(|&g| if g != 0 { g } else { ANY }).collect() };
            for &i in &order {
                given[i] = 0;
                let mut guess = start(&given);
                if !solve_by_lines(&paths, nums, &mut guess, false).0 {
                    given[i] = solution[i];
                }
            }

            if params.diff == DIFF_TRICKY {
                order.retain(|&i| given[i] != 0);
                rs.shuffle(&mut order);
                let mut taken = 0;
                for &i in &order {
                    given[i] = 0;
                    let mut guess = start(&given);
                    solve_by_lines(&paths, nums, &mut guess, false);
                    let mut budget = SEARCH_BUDGET;
                    let (mut count, mut first) = (0, None);
                    count_solutions(&paths, nums, guess, &mut count, &mut first, &mut budget);
                    if count == 1 {
                        taken += 1;
                        if taken == TRICKY_STEPS {
                            break;
                        }
                    } else {
                        given[i] = solution[i];
                    }
                }
                // Every monster given was needed: this grid has no
                // tricky puzzle in it. Try another, a few times.
                if taken == 0 && attempts < TRICKY_ATTEMPTS {
                    attempts += 1;
                    continue;
                }
            }
        }

        return describe(w, h, &layout, nums, &given);
    }
}

fn is_clue(common: &Common, x: i32, y: i32) -> bool {
    let (w, h) = (common.params.w, common.params.h);
    ((x == 0 || x == w + 1) && y > 0 && y <= h) || ((y == 0 || y == h + 1) && x > 0 && x <= w)
}

fn clue_index(common: &Common, x: i32, y: i32) -> i32 {
    let (w, h) = (common.params.w, common.params.h);
    if y == 0 {
        x - 1
    } else if x == w + 1 {
        w + y - 1
    } else if y == h + 1 {
        2 * w + h - x
    } else if x == 0 {
        2 * (w + h) - y
    } else {
        -1
    }
}

/// Marks what is wrong with the numbers of monsters placed.
fn check_numbers_draw(state: &mut State) -> bool {
    let common = state.common.clone();
    let (counts, _) = count_monsters(&state.guess);
    let filled = counts.iter().sum::<i32>() >= common.num_total;
    let mut valid = true;

    for (t, monster) in [GHOST, VAMPIRE, ZOMBIE].into_iter().enumerate() {
        let wanted = common.nums()[t];
        if counts[t] > wanted || (filled && counts[t] != wanted) {
            valid = false;
            state.count_errors[t] = true;
            for (xy, &xi) in common.xinfo.iter().enumerate() {
                if xi >= 0 && state.guess[xi as usize] == monster {
                    // (Only squares of the grid have a monster number
                    // in a game that is being played.)
                    state.cell_errors[xy] = true;
                }
            }
        }
    }
    valid
}

/// Marks a line of sight whose clues can no longer be met.
fn check_path_solution(state: &mut State, p: usize) -> bool {
    let common = state.common.clone();
    let path = &common.paths[p];
    let mut correct = true;

    let (count, unfilled) = sightings(path, &state.guess, false);
    if count > path.sightings_start || count + unfilled < path.sightings_start {
        correct = false;
        state.hint_errors[path.grid_start as usize] = true;
    }
    let (count, unfilled) = sightings(path, &state.guess, true);
    if count > path.sightings_end || count + unfilled < path.sightings_end {
        correct = false;
        state.hint_errors[path.grid_end as usize] = true;
    }

    if !correct {
        for &xy in &path.xy {
            state.cell_errors[xy] = true;
        }
    }
    correct
}

pub struct Undead;

impl Game for Undead {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Undead";
    const WINHELP_TOPIC: &'static CStr = c"games.undead";
    const HTMLHELP_TOPIC: &'static CStr = c"undead";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 64;
    const WANTS_STATUSBAR: bool = false;
    const HAS_PREFS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[DEFAULT_PRESET].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{} {}", p.w, p.h, DIFF_NAMES[p.diff as usize]), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = params.w;
        let mut p = &string[digits(string)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            params.h = atoi(rest);
            p = &rest[digits(rest)..];
        }

        params.diff = DIFF_NORMAL;
        if let Some(rest) = p.strip_prefix(b"d") {
            if let Some(i) = rest.first().and_then(|c| DIFF_CHARS.iter().position(|d| d == c)) {
                params.diff = i as i32;
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.w, params.h);
        if full {
            ret.push('d');
            if let Some(&c) = usize::try_from(params.diff).ok().and_then(|d| DIFF_CHARS.get(d)) {
                ret.push(c as char);
            }
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Normal:Tricky",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), diff: cfg.choice(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 3 {
            return Some(c"Width must be at least 3");
        }
        if params.h < 3 {
            return Some(c"Height must be at least 3");
        }
        // (The C allows 54 squares in all.)
        if params.w > MAX_SIDE || params.h > MAX_SIDE {
            return Some(c"Grid is too big");
        }
        if params.diff >= DIFFCOUNT {
            return Some(c"Unknown difficulty rating");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        // Grids past the C's limit are made another way, unless the
        // player has asked for the original generators: then the C's is
        // run for as long as it takes, which on a grid much larger than
        // it allows is longer than anyone will wait.
        let desc = if params.w * params.h > C_MAX_AREA && !original_generators() {
            generate_large(params, rs)
        } else {
            generate(params, rs)
        };
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let (w, h) = (params.w, params.h);
        let wh = w * h;
        let at = |i: usize| desc.get(i).copied().unwrap_or(0);

        // Three numbers, each with a comma after it.
        let mut i = 0;
        for _ in 0..3 {
            if at(i) == 0 {
                return Some(c"Faulty game description");
            }
            i += digits(&desc[i..]);
            if at(i) != b',' {
                return Some(c"Invalid character in number list");
            }
            i += 1;
        }

        let mut monster_count = 0i32;
        let mut i = 0;
        for _ in 0..3 {
            monster_count = monster_count.wrapping_add(atoi(&desc[i..]));
            i += digits(&desc[i..]) + 1;
        }

        let (mut area, mut monsters) = (0i32, 0i32);
        while at(i) != 0 && at(i) != b',' {
            match at(i) {
                c @ b'a'..=b'z' => {
                    area += (c - b'a') as i32 + 1;
                    monsters += (c - b'a') as i32 + 1;
                }
                b'G' | b'V' | b'Z' => {
                    area += 1;
                    monsters += 1;
                }
                b'L' | b'R' => area += 1,
                _ => return Some(c"Invalid character in grid specification"),
            }
            i += 1;
        }
        if area < wh {
            return Some(c"Not enough data to fill grid");
        } else if area > wh {
            return Some(c"Too much data to fill grid");
        }
        if monsters != monster_count {
            return Some(c"Monster numbers do not match grid spaces");
        }

        for _ in 0..2 * (w + h) {
            if at(i) == 0 {
                return Some(c"Not enough numbers given after grid specification");
            } else if at(i) != b',' {
                return Some(c"Invalid character in number list");
            }
            i += 1;
            i += digits(&desc[i..]);
        }
        if at(i) != 0 {
            return Some(c"Unexpected additional data at end of game description");
        }
        None
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        let key = |label: Option<&str>, button: u8| KeyLabel {
            label: label.map(String::from),
            button: button as i32,
            needs_arrows: false,
        };
        let keys = vec![
            key(Some("Ghost"), b'G'),
            key(Some("Vampire"), b'V'),
            key(Some("Zombie"), b'Z'),
            key(None, 8),
            key(Some("Mark"), b'M'),
        ];
        (keys, ffi::ANDROID_ARROWS_LEFT)
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w, params.h);
        let at = |x: i32, y: i32| (x + y * (w + 2)) as usize;
        let wh = ((w + 2) * (h + 2)) as usize;
        let num_paths = (w + h) as usize;
        let mut grid = vec![0; wh];
        let mut xinfo = vec![0; wh];

        // A number and whatever one character follows it.
        let number = |p: &mut &[u8]| {
            let n = atoi(p);
            let after = (digits(p) + 1).min(p.len());
            *p = &p[after..];
            n
        };

        let mut p = desc;
        let num_ghosts = number(&mut p);
        let num_vampires = number(&mut p);
        let num_zombies = number(&mut p);
        let num_total = num_ghosts.wrapping_add(num_vampires).wrapping_add(num_zombies);

        let mut guess: Vec<i32> = Vec::new();
        let mut fixed: Vec<bool> = Vec::new();
        let mut n = 0;
        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            if c == b',' {
                break;
            }
            let (what, monster, run) = match c {
                b'L' => (CELL_MIRROR_L, 0, 1),
                b'R' => (CELL_MIRROR_R, 0, 1),
                b'G' => (CELL_GHOST, GHOST, 1),
                b'V' => (CELL_VAMPIRE, VAMPIRE, 1),
                b'Z' => (CELL_ZOMBIE, ZOMBIE, 1),
                _ => (CELL_EMPTY, ANY, c as i32 - (b'a' as i32 - 1)),
            };
            for _ in 0..run {
                let (x, y) = (1 + n % w, 1 + n / w);
                grid[at(x, y)] = what;
                if what == CELL_MIRROR_L || what == CELL_MIRROR_R {
                    xinfo[at(x, y)] = -1;
                } else {
                    xinfo[at(x, y)] = guess.len() as i32;
                    guess.push(monster);
                    fixed.push(monster != ANY);
                }
                n += 1;
            }
        }

        for i in 0..2 * (w + h) {
            let sights = number(&mut p);
            let (x, y, _) = range2grid(i, w, h);
            grid[at(x, y)] = sights;
            xinfo[at(x, y)] = -2;
        }
        for corner in [at(0, 0), at(w + 1, 0), at(w + 1, h + 1), at(0, h + 1)] {
            grid[corner] = 0;
            xinfo[corner] = -2;
        }

        let mut paths = make_paths(w, h, &grid, &xinfo);
        sort_paths(&mut paths);

        State {
            pencils: vec![0; guess.len()],
            guess,
            cell_errors: vec![false; wh],
            hint_errors: vec![false; 2 * num_paths],
            hints_done: vec![false; 2 * num_paths],
            count_errors: [false; 3],
            solved: false,
            cheated: false,
            common: Rc::new(Common {
                params: params.clone(),
                wh,
                num_ghosts,
                num_vampires,
                num_zombies,
                num_total,
                paths,
                grid,
                xinfo,
                fixed,
            }),
        }
    }

    fn solve(orig: &State, curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let common = &curr.common;
        let mut guess: Vec<i32> =
            common.fixed.iter().zip(&orig.guess).map(|(&fixed, &g)| if fixed { g } else { ANY }).collect();

        let (solved_iterative, _, inconsistent) =
            solve_by_lines(&common.paths, common.nums(), &mut guess, true);
        if inconsistent {
            return Err(c"Puzzle is inconsistent");
        }
        if !solved_iterative && !solve_bruteforce(&common.paths, common.nums(), &mut guess) {
            return Err(c"Puzzle is unsolvable");
        }

        let mut mv = String::from("S");
        for (i, &g) in guess.iter().enumerate() {
            match g {
                GHOST => write!(mv, ";G{i}").unwrap(),
                VAMPIRE => write!(mv, ";V{i}").unwrap(),
                ZOMBIE => write!(mv, ";Z{i}").unwrap(),
                _ => {}
            }
        }
        Ok(mv)
    }

    fn text_format(state: &State) -> String {
        let common = &state.common;
        let (w, h) = (common.params.w, common.params.h);
        let mut ret =
            format!("G: {} V: {} Z: {}\n\n", common.num_ghosts, common.num_vampires, common.num_zombies);

        for y in 0..h + 2 {
            for x in 0..w + 2 {
                let at = (x + y * (w + 2)) as usize;
                let c = common.grid[at];
                let xi = common.xinfo[at];
                if grid2range(x, y, w, h) != -1 {
                    write!(ret, "{c:2}").unwrap();
                } else if c == CELL_MIRROR_L {
                    ret.push_str(" \\");
                } else if c == CELL_MIRROR_R {
                    ret.push_str(" /");
                } else if xi >= 0 {
                    ret.push_str(match state.guess[xi as usize] {
                        GHOST => " G",
                        VAMPIRE => " V",
                        ZOMBIE => " Z",
                        _ => " .",
                    });
                } else {
                    ret.push_str("  ");
                }
            }
            ret.push('\n');
        }
        ret
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Boolean {
                name: c"Keep cursor after changing monsters",
                kw: Some(c"pencil-keep-highlight"),
                value: ui.pencil_keep_highlight,
            },
            ConfigItem::Choices {
                name: c"Monster representation",
                kw: Some(c"monsters"),
                names: c":Pictures:Letters",
                kws: Some(c":pictures:letters"),
                selected: ui.ascii as i32,
            },
        ]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.pencil_keep_highlight = cfg.boolean(PREF_PENCIL_KEEP_HIGHLIGHT);
        ui.ascii = cfg.choice(PREF_MONSTERS) != 0;
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: reads an environment variable.
        let cursor = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0 };
        Ui {
            // (One assignment sets all four in the C, so a cursor shown
            // from the start is at the top left square.)
            hx: cursor as i32,
            hy: cursor as i32,
            hshow: cursor,
            hpencil: false,
            hcursor: cursor,
            ascii: false,
            pencil_keep_highlight: true,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.hshow = visible;
        if visible && ui.hx == 0 && ui.hy == 0 {
            ui.hx = 1;
            ui.hy = 1;
        }
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // A pencil highlight put there with the mouse goes when its
        // square has been filled in: there is nothing to pencil in.
        if ui.hshow && ui.hpencil && !ui.hcursor {
            let xi = new.common.xinfo[(ui.hx + ui.hy * (new.common.params.w + 2)) as usize];
            if xi >= 0 && matches!(new.guess[xi as usize], GHOST | VAMPIRE | ZOMBIE) {
                ui.hshow = false;
            }
        }
        new.solved && !new.cheated && old.is_some_and(|old| !old.solved)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if ui.hshow && button == ffi::CURSOR_SELECT {
            return if ui.hpencil { c"Ink" } else { c"Pencil" };
        }
        if button == ffi::CURSOR_SELECT2 {
            let xi = state.common.xinfo[(ui.hx + ui.hy * (state.common.params.w + 2)) as usize];
            if xi >= 0 && !state.common.fixed[xi as usize] {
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
        let common = &state.common;
        let (w, h) = (common.params.w, common.params.h);
        let xinfo_at = |x: i32, y: i32| common.xinfo[(x + y * (w + 2)) as usize];
        let is = |keys: &[u8]| keys.iter().any(|&k| button == k as i32);

        if is(b"aA") {
            ui.ascii = !ui.ascii;
            return Move::UiUpdate;
        }
        if is(b"mM") {
            return Move::Make("M".into());
        }

        // The square pointed at, and whether the point is on one of the
        // monsters above the grid, which work as buttons.
        let (mut gx, mut gy) = (-1, -1);
        let (mut on_ghost, mut on_vampire, mut on_zombie) = (false, false, false);
        if let Some(ds) = ds.filter(|ds| ds.tilesize > 0) {
            let ts = ds.tilesize;
            let border = ts / 4;
            gx = (x - border - 1) / ts;
            gy = (y - border - 2) / ts - 1;
            let in_row = y > ds.counts_y1 && y < ds.counts_y2;
            on_ghost = in_row && x > ds.counts_ghost_x1 && x < ds.counts_ghost_x2;
            on_vampire = in_row && x > ds.counts_vampire_x1 && x < ds.counts_vampire_x2;
            on_zombie = in_row && x > ds.counts_zombie_x1 && x < ds.counts_zombie_x2;
        }
        let left = button == ffi::LEFT_BUTTON;
        let ghost = is(b"gG1") || (left && on_ghost);
        let vampire = is(b"vV2") || (left && on_vampire);
        let zombie = is(b"zZ3") || (left && on_zombie);
        let erase = is(b"eE0\x08") || button == ffi::CURSOR_SELECT2;

        if ui.hshow && !ui.hpencil {
            let xi = xinfo_at(ui.hx, ui.hy);
            if xi >= 0 && !common.fixed[xi as usize] {
                let (guess, pencils) = (state.guess[xi as usize], state.pencils[xi as usize]);
                let entry = if ghost {
                    Some(('G', guess == GHOST))
                } else if vampire {
                    Some(('V', guess == VAMPIRE))
                } else if zombie {
                    Some(('Z', guess == ZOMBIE))
                } else if erase {
                    Some(('E', guess == ANY && pencils == 0))
                } else {
                    None
                };
                if let Some((c, there_already)) = entry {
                    if !ui.hcursor && !ui.pencil_keep_highlight {
                        ui.hshow = false;
                    }
                    if there_already {
                        return if ui.hcursor { Move::Unused } else { Move::UiUpdate };
                    }
                    return Move::Make(format!("{c}{xi}"));
                }
            }
        }

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            if ui.hx == 0 && ui.hy == 0 {
                ui.hx = 1;
                ui.hy = 1;
            } else {
                match button {
                    ffi::CURSOR_UP => ui.hy -= (ui.hy > 1) as i32,
                    ffi::CURSOR_DOWN => ui.hy += (ui.hy < h) as i32,
                    ffi::CURSOR_RIGHT => ui.hx += (ui.hx < w) as i32,
                    _ => ui.hx -= (ui.hx > 1) as i32,
                }
            }
            ui.hshow = true;
            ui.hcursor = true;
            return Move::UiUpdate;
        }
        if ui.hshow && button == ffi::CURSOR_SELECT {
            ui.hpencil = !ui.hpencil;
            ui.hcursor = true;
            return Move::UiUpdate;
        }

        if ui.hshow && ui.hpencil {
            let xi = xinfo_at(ui.hx, ui.hy);
            if xi >= 0 && !common.fixed[xi as usize] {
                let mv = if ghost {
                    Some(format!("g{xi}"))
                } else if vampire {
                    Some(format!("v{xi}"))
                } else if zombie {
                    Some(format!("z{xi}"))
                } else if erase {
                    if state.pencils[xi as usize] == 0 {
                        return if ui.hcursor { Move::Unused } else { Move::UiUpdate };
                    }
                    Some(format!("E{xi}"))
                } else {
                    None
                };
                if let Some(mv) = mv {
                    // A highlight put there with the mouse goes after
                    // the key, unless the player would rather keep it.
                    if !ui.hcursor && !ui.pencil_keep_highlight {
                        ui.hpencil = false;
                        ui.hshow = false;
                    }
                    return Move::Make(mv);
                }
            }
        }

        if gx > 0 && gx < w + 1 && gy > 0 && gy < h + 1 {
            let xi = xinfo_at(gx, gy);
            if xi >= 0 && !common.fixed[xi as usize] {
                let open = state.guess[xi as usize] == ANY;
                let same = gx == ui.hx && gy == ui.hy;
                if !ui.hshow {
                    if button == ffi::LEFT_BUTTON || (button == ffi::RIGHT_BUTTON && open) {
                        ui.hshow = true;
                        ui.hpencil = button == ffi::RIGHT_BUTTON;
                        ui.hcursor = false;
                        ui.hx = gx;
                        ui.hy = gy;
                        return Move::UiUpdate;
                    }
                } else if button == ffi::LEFT_BUTTON {
                    // A second tap on the same square goes between pen
                    // and pencil.
                    if !ui.hpencil {
                        if same {
                            ui.hpencil = true;
                        } else {
                            ui.hcursor = false;
                            ui.hx = gx;
                            ui.hy = gy;
                        }
                    } else {
                        if same {
                            ui.hpencil = false;
                        }
                        ui.hx = gx;
                        ui.hy = gy;
                    }
                    return Move::UiUpdate;
                } else if button == ffi::RIGHT_BUTTON {
                    if !ui.hpencil && open {
                        ui.hpencil = true;
                        ui.hcursor = false;
                        ui.hx = gx;
                        ui.hy = gy;
                        return Move::UiUpdate;
                    } else if same {
                        ui.hshow = false;
                        ui.hpencil = false;
                        ui.hcursor = false;
                        ui.hx = 0;
                        ui.hy = 0;
                        return Move::UiUpdate;
                    } else if open {
                        ui.hshow = true;
                        ui.hpencil = true;
                        ui.hcursor = false;
                        ui.hx = gx;
                        ui.hy = gy;
                        return Move::UiUpdate;
                    }
                }
            }
        } else if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            if is_clue(common, gx, gy) {
                return Move::Make(format!("D{gx},{gy}"));
            }
            ui.hshow = false;
            ui.hpencil = false;
            return Move::UiUpdate;
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let common = state.common.clone();
        let mut solver = false;

        let mut p = mv;
        while let Some(&c) = p.first() {
            match c {
                b'S' => {
                    p = &p[1..];
                    solver = true;
                }
                b'G' | b'V' | b'Z' | b'E' | b'g' | b'v' | b'z' => {
                    let (x, rest) = scan_int(&p[1..])?;
                    if x < 0 || x >= common.num_total {
                        return None;
                    }
                    // (A description may claim more monsters than it
                    // has squares for.)
                    let (guess, pencils) = (ret.guess.get_mut(x as usize)?, &mut ret.pencils[x as usize]);
                    match c {
                        b'G' => *guess = GHOST,
                        b'V' => *guess = VAMPIRE,
                        b'Z' => *guess = ZOMBIE,
                        b'E' => {
                            *guess = ANY;
                            *pencils = 0;
                        }
                        b'g' => *pencils ^= 1,
                        b'v' => *pencils ^= 2,
                        _ => *pencils ^= 4,
                    }
                    p = rest;
                }
                b'D' => {
                    // A clue ticked off, or back again.
                    let (x, rest) = scan_int(&p[1..])?;
                    let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                    if !is_clue(&common, x, y) {
                        return None;
                    }
                    ret.hints_done[clue_index(&common, x, y) as usize] ^= true;
                    p = rest;
                }
                b'M' => {
                    // Every pencil mark in every open square, for those
                    // who like to start from there and rub out.
                    for (pencils, &g) in ret.pencils.iter_mut().zip(&ret.guess) {
                        if g == ANY {
                            *pencils = 7;
                        }
                    }
                    p = &p[1..];
                }
                _ => return None,
            }
            if p.first() == Some(&b';') {
                p = &p[1..];
            }
        }

        ret.cell_errors.fill(false);
        ret.hint_errors.fill(false);
        ret.count_errors = [false; 3];

        let mut correct = check_numbers_draw(&mut ret);
        for path in 0..common.paths.len() {
            correct &= check_path_solution(&mut ret, path);
        }
        correct &= ret.guess.iter().all(|&g| matches!(g, GHOST | VAMPIRE | ZOMBIE));

        if correct && !solver {
            ret.solved = true;
        }
        if solver {
            ret.cheated = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 4;
        (2 * border + (params.w + 2) * tilesize, 2 * border + (params.h + 3) * tilesize)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let bg = fe.default_colour();
        let mut set = |colour: i32, rgb: [f32; 3]| ret[colour as usize * 3..][..3].copy_from_slice(&rgb);

        set(COL_BACKGROUND, bg);
        set(COL_GRID, [0.0, 0.0, 0.0]);
        set(COL_TEXT, [0.0, 0.0, 0.0]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_HIGHLIGHT, [0.78 * bg[0], 0.78 * bg[1], 0.78 * bg[2]]);
        set(COL_FLASH, [1.0, 1.0, 1.0]);
        set(COL_MONSTER_OUTLINE, [0.0, 0.0, 0.0]);
        set(COL_MONSTER_EYES, [1.0, 1.0, 1.0]);
        // (The monsters take all three of their parts from the red of
        // the background, as in the C.)
        set(COL_GHOST, [bg[0] * 0.5, bg[0], bg[0]]);
        set(COL_ZOMBIE, [bg[0] * 0.5, bg[0], bg[0] * 0.5]);
        set(COL_VAMPIRE, [bg[0], bg[0] * 0.9, bg[0] * 0.9]);
        set(COL_DONE, [bg[0] / 1.5, bg[1] / 1.5, bg[2] / 1.5]);

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let common = &state.common;
        let total = state.guess.len();
        DrawState {
            tilesize: 0,
            started: false,
            w: common.params.w,
            h: common.params.h,
            monsters: vec![ANY; total],
            pencils: vec![0; total],
            count_errors: [false; 3],
            cell_errors: vec![false; common.wh],
            hint_errors: vec![false; 2 * common.paths.len()],
            hints_done: vec![false; 2 * common.paths.len()],
            hx: 0,
            hy: 0,
            hshow: false,
            hpencil: false,
            hflash: false,
            ascii: false,
            // (The C leaves these unset until the first redraw.)
            counts_y1: 0,
            counts_y2: 0,
            counts_ghost_x1: 0,
            counts_ghost_x2: 0,
            counts_vampire_x1: 0,
            counts_vampire_x2: 0,
            counts_zombie_x1: 0,
            counts_zombie_x2: 0,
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
        let common = &state.common;
        let ts = ds.tilesize;
        let border = ts / 4;
        let hflash = (flash_time * 5.0 / FLASH_TIME) as i32 % 2 != 0;

        // The frame of the grid, once.
        if !ds.started {
            dr.rect(border + ts - 1, border + 2 * ts - 1, ds.w * ts + 3, ds.h * ts + 3, COL_GRID);
            for i in 0..ds.w {
                for j in 0..ds.h {
                    dr.rect(
                        border + ts * (i + 1) + 1,
                        border + ts * (j + 2) + 1,
                        ts - 1,
                        ts - 1,
                        COL_BACKGROUND,
                    );
                }
            }
            dr.update(0, 0, 2 * border + (ds.w + 2) * ts, 2 * border + (ds.h + 3) * ts);
        }

        let hchanged = ds.hx != ui.hx || ds.hy != ui.hy || ds.hshow != ui.hshow || ds.hpencil != ui.hpencil;
        let changed_ascii = ds.ascii != ui.ascii;
        ds.ascii = ui.ascii;
        let all = !ds.started || ds.hflash != hflash;

        // The numbers of monsters.
        for i in 0..3 {
            let mut stale = all || changed_ascii;
            if ds.count_errors[i] != state.count_errors[i] {
                stale = true;
                ds.count_errors[i] = state.count_errors[i];
            }
            if stale {
                draw_monster_count(dr, ds, state, i, hflash);
            }
        }

        // The clues.
        for path in &common.paths {
            for (index, hint) in
                [(path.grid_start, path.sightings_start), (path.grid_end, path.sightings_end)]
            {
                let at = index as usize;
                let mut stale = all;
                if ds.hint_errors[at] != state.hint_errors[at] {
                    ds.hint_errors[at] = state.hint_errors[at];
                    stale = true;
                }
                if ds.hints_done[at] != state.hints_done[at] {
                    ds.hints_done[at] = state.hints_done[at];
                    stale = true;
                }
                if stale {
                    draw_path_hint(dr, ds, &common.params, index, hflash, hint);
                }
            }
        }

        // The grid.
        for x in 1..=ds.w {
            for y in 1..=ds.h {
                let xy = (x + y * (common.params.w + 2)) as usize;
                let xi = common.xinfo[xy];
                let c = common.grid[xy];
                let mut stale = all || changed_ascii;

                if hchanged && ((x == ui.hx && y == ui.hy) || (x == ds.hx && y == ds.hy)) {
                    stale = true;
                }
                if xi >= 0 {
                    let xi = xi as usize;
                    if state.guess[xi] != ds.monsters[xi] {
                        stale = true;
                        ds.monsters[xi] = state.guess[xi];
                    }
                    if state.pencils[xi] != ds.pencils[xi] {
                        stale = true;
                        ds.pencils[xi] = state.pencils[xi];
                    }
                }
                if state.cell_errors[xy] != ds.cell_errors[xy] {
                    stale = true;
                    ds.cell_errors[xy] = state.cell_errors[xy];
                }

                if stale {
                    draw_cell_background(dr, ds, ui, x, y);
                    if xi < 0 {
                        draw_mirror(dr, ds, x, y, hflash, c);
                    } else {
                        let xi = xi as usize;
                        match state.guess[xi] {
                            monster @ (GHOST | VAMPIRE | ZOMBIE) => {
                                draw_big_monster(dr, ds, x, y, hflash, monster)
                            }
                            _ => draw_pencils(dr, ds, x, y, state.pencils[xi] as i32),
                        }
                    }
                }
            }
        }

        ds.hx = ui.hx;
        ds.hy = ui.hy;
        ds.hshow = ui.hshow;
        ds.hpencil = ui.hpencil;
        ds.hflash = hflash;
        ds.started = true;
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
        ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        let ts = ds.tilesize;
        ui.hshow.then(|| (ts / 4 + ui.hx * ts, ts / 4 + (ui.hy + 1) * ts, ts, ts))
    }

    fn status(state: &State) -> i32 {
        state.solved as i32
    }
}

fn draw_cell_background(dr: &mut Drawing, ds: &DrawState, ui: &Ui, x: i32, y: i32) {
    let ts = ds.tilesize;
    let dx = ts / 4 + x * ts + ts / 2;
    let dy = ts / 4 + y * ts + ts / 2 + ts;

    let hon = ui.hshow && x == ui.hx && y == ui.hy;
    dr.rect(
        dx - ts / 2 + 1,
        dy - ts / 2 + 1,
        ts - 1,
        ts - 1,
        if hon && !ui.hpencil { COL_HIGHLIGHT } else { COL_BACKGROUND },
    );

    if hon && ui.hpencil {
        let (x0, y0) = (dx - ts / 2 + 1, dy - ts / 2 + 1);
        dr.polygon(&[x0, y0, x0 + ts / 2, y0, x0, y0 + ts / 2], COL_HIGHLIGHT, COL_HIGHLIGHT);
    }

    dr.update(dx - ts / 2 + 1, dy - ts / 2 + 1, ts - 1, ts - 1);
}

/// A monster's picture, `tilesize` across, centred on (x, y).
fn draw_monster(dr: &mut Drawing, x: i32, y: i32, tilesize: i32, hflash: bool, monster: i32) {
    let ts = tilesize;
    let black = if hflash { COL_FLASH } else { COL_MONSTER_OUTLINE };

    match monster {
        GHOST => {
            dr.clip(x - ts / 2 + 2, y - ts / 2 + 2, ts - 3, ts / 2 + 1);
            dr.circle(x, y, 2 * ts / 5, COL_GHOST, black);
            dr.unclip();

            // The hem, in three points.
            let mut poly = vec![x - 2 * ts / 5, y - 2, x - 2 * ts / 5, y + 2 * ts / 5];
            for j in 0..3 {
                let total = (2 * ts / 5) * 2;
                let before = total * j / 3;
                let after = total * (j + 1) / 3;
                let mid = (before + after) / 2;
                poly.extend([x - 2 * ts / 5 + mid, y + 2 * ts / 5 - total / 6]);
                poly.extend([x - 2 * ts / 5 + after, y + 2 * ts / 5]);
            }
            poly.extend([x + 2 * ts / 5, y - 2]);

            dr.clip(x - ts / 2 + 2, y, ts - 3, ts - ts / 2 - 1);
            dr.polygon(&poly, COL_GHOST, black);
            dr.unclip();

            dr.circle(x - ts / 6, y - ts / 12, ts / 10, COL_MONSTER_EYES, black);
            dr.circle(x + ts / 6, y - ts / 12, ts / 10, COL_MONSTER_EYES, black);
            dr.circle(x - ts / 6 + 1 + ts / 48, y - ts / 12, ts / 48, black, black);
            dr.circle(x + ts / 6 + 1 + ts / 48, y - ts / 12, ts / 48, black, black);
        }
        VAMPIRE => {
            // The hair, then the face in two halves under it.
            dr.clip(x - ts / 2 + 2, y - ts / 2 + 2, ts - 3, ts / 2);
            dr.circle(x, y, 2 * ts / 5, black, black);
            dr.unclip();

            dr.clip(x - ts / 2 + 2, y - ts / 2 + 2, ts / 2 + 1, ts / 2);
            dr.circle(x - ts / 7, y, 2 * ts / 5 - ts / 7, COL_VAMPIRE, black);
            dr.unclip();
            dr.clip(x, y - ts / 2 + 2, ts / 2 + 1, ts / 2);
            dr.circle(x + ts / 7, y, 2 * ts / 5 - ts / 7, COL_VAMPIRE, black);
            dr.unclip();

            dr.clip(x - ts / 2 + 2, y, ts - 3, ts / 2);
            dr.circle(x, y, 2 * ts / 5, COL_VAMPIRE, black);
            dr.unclip();

            dr.circle(x - ts / 7, y - ts / 16, ts / 16, COL_MONSTER_EYES, black);
            dr.circle(x + ts / 7, y - ts / 16, ts / 16, COL_MONSTER_EYES, black);
            dr.circle(x - ts / 7, y - ts / 16, ts / 48, black, black);
            dr.circle(x + ts / 7, y - ts / 16, ts / 48, black, black);

            // The teeth, under a smile.
            dr.clip(x - ts / 2 + 2, y + ts / 8, ts - 3, ts / 4);
            for side in [-1, 1] {
                dr.polygon(
                    &[
                        x + side * (3 * ts / 16),
                        y + ts / 8,
                        x + side * (2 * ts / 16),
                        y + 7 * ts / 24,
                        x + side * (ts / 16),
                        y + ts / 8,
                    ],
                    COL_BACKGROUND,
                    black,
                );
            }
            dr.circle(x, y - ts / 5, 2 * ts / 5, COL_VAMPIRE, black);
            dr.unclip();
        }
        ZOMBIE => {
            dr.circle(x, y, 2 * ts / 5, COL_ZOMBIE, black);

            // Crosses for eyes.
            for ex in [x - ts / 7, x + ts / 7] {
                let ey = y - ts / 12;
                dr.line(ex - ts / 16, ey - ts / 16, ex + ts / 16, ey + ts / 16, black);
                dr.line(ex + ts / 16, ey - ts / 16, ex - ts / 16, ey + ts / 16, black);
            }

            dr.clip(x - ts / 5, y + ts / 6, 2 * ts / 5 + 1, ts / 2);
            dr.circle(x - ts / 15, y + ts / 6, ts / 12, COL_BACKGROUND, black);
            dr.unclip();

            dr.line(x - ts / 5, y + ts / 6, x + ts / 5, y + ts / 6, black);
        }
        _ => {}
    }

    dr.update(x - ts / 2 + 2, y - ts / 2 + 2, ts - 3, ts - 3);
}

/// One of the three monsters above the grid, with how many there are.
fn draw_monster_count(dr: &mut Drawing, ds: &mut DrawState, state: &State, c: usize, hflash: bool) {
    let ts = ds.tilesize;
    let border = ts / 4;
    let dy = ts / 4;
    let mut dx = border + (ds.w + 2) * ts / 2 + ts / 4;

    ds.place_counts();

    let (number, letter) = match c {
        0 => {
            dx -= 3 * ts / 2;
            (state.common.num_ghosts, "G")
        }
        1 => (state.common.num_vampires, "V"),
        _ => {
            dx += 3 * ts / 2;
            (state.common.num_zombies, "Z")
        }
    };
    let plain = if hflash { COL_FLASH } else { COL_TEXT };

    dr.rect(dx - 2 * ts / 3, dy, 3 * ts / 2, ts, COL_BACKGROUND);
    if !ds.ascii {
        draw_monster(dr, dx - ts / 3, dy + ts / 2, 2 * ts / 3, hflash, 1 << c);
    } else {
        dr.label(
            dx - ts / 3,
            dy + ts / 2,
            ffi::FONT_VARIABLE,
            ts / 2,
            ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
            plain,
            letter,
        );
    }
    dr.text(
        dx,
        dy + ts / 2,
        ffi::FONT_VARIABLE,
        ts / 2,
        ffi::ALIGN_HLEFT | ffi::ALIGN_VCENTRE,
        if state.count_errors[c] { COL_ERROR } else { plain },
        &format!("{number}"),
    );
    dr.update(dx - 2 * ts / 3, dy, 3 * ts / 2, ts);
}

fn draw_path_hint(
    dr: &mut Drawing,
    ds: &DrawState,
    params: &Params,
    hint_index: i32,
    hflash: bool,
    hint: i32,
) {
    let ts = ds.tilesize;
    let colour = if ds.hint_errors[hint_index as usize] {
        COL_ERROR
    } else if hflash {
        COL_FLASH
    } else if ds.hints_done[hint_index as usize] {
        COL_DONE
    } else {
        COL_TEXT
    };

    let (x, y, _) = range2grid(hint_index, params.w, params.h);
    // The top left of the square; drawn inside it so as not to rub out
    // the edge of the grid.
    let dx = ts / 4 + x * ts;
    let dy = ts / 4 + y * ts + ts;

    dr.rect(dx + 2, dy + 2, ts - 3, ts - 3, COL_BACKGROUND);
    dr.text(
        dx + ts / 2,
        dy + ts / 2,
        ffi::FONT_VARIABLE,
        ts / 2,
        ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
        colour,
        &format!("{hint}"),
    );
    dr.update(dx + 2, dy + 2, ts - 3, ts - 3);
}

fn draw_mirror(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, hflash: bool, mirror: i32) {
    let ts = ds.tilesize;
    let dx = ts / 4 + x * ts + ts / 2;
    let dy = ts / 4 + y * ts + ts / 2 + ts;

    let (my1, my2) =
        if mirror == CELL_MIRROR_L { (dy - ts / 4, dy + ts / 4) } else { (dy + ts / 4, dy - ts / 4) };
    dr.thick_line(
        (ts / 16) as f32,
        (dx - ts / 4) as f32,
        my1 as f32,
        (dx + ts / 4) as f32,
        my2 as f32,
        if hflash { COL_FLASH } else { COL_TEXT },
    );
    dr.update(dx - ts / 2 + 1, dy - ts / 2 + 1, ts - 1, ts - 1);
}

fn draw_big_monster(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, hflash: bool, monster: i32) {
    let ts = ds.tilesize;
    let dx = ts / 4 + x * ts + ts / 2;
    let dy = ts / 4 + y * ts + ts / 2 + ts;
    let letter = match monster {
        GHOST => "G",
        VAMPIRE => "V",
        _ => "Z",
    };
    if ds.ascii {
        dr.label(
            dx,
            dy,
            ffi::FONT_VARIABLE,
            ts / 2,
            ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
            if hflash { COL_FLASH } else { COL_TEXT },
            letter,
        );
        dr.update(dx - ts / 2 + 2, dy - ts / 2 + 2, ts - 3, ts - 3);
    } else {
        draw_monster(dr, dx, dy, 3 * ts / 4, hflash, monster);
    }
    dr.held(dx, dy, (ts * 9 / 20).min(ts / 2 - 3), COL_TEXT, letter);
}

/// The pencil marks of a square, in its four quarters.
fn draw_pencils(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, pencil: i32) {
    let ts = ds.tilesize;
    let dx = ts / 4 + x * ts + ts / 4;
    let dy = ts / 4 + y * ts + ts / 4 + ts;

    let marks = [GHOST, VAMPIRE, ZOMBIE].into_iter().filter(|m| pencil & m != 0);
    for (i, monster) in marks.enumerate() {
        let (px, py) = (i as i32 % 2, i as i32 / 2);
        let (mx, my) = (dx + ts / 2 * px, dy + ts / 2 * py);
        if !ds.ascii {
            draw_monster(dr, mx, my, ts / 2, false, monster);
        } else {
            let letter = match monster {
                GHOST => "G",
                VAMPIRE => "V",
                _ => "Z",
            };
            dr.label(
                mx,
                my,
                ffi::FONT_VARIABLE,
                ts / 4,
                ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
                COL_TEXT,
                letter,
            );
        }
    }
    dr.update(dx - ts / 4 + 2, dy - ts / 4 + 2, ts / 2 - 3, ts / 2 - 3);
}

crate::export_game!(undead, Undead);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the sun comes up,
// and the monsters do not care for it. Ghosts fade away in a puff,
// vampires crumble to a heap of dust, and zombies go back under a
// headstone, the ones nearest the sun first.

use crate::celebrate as party;

/// How long a monster takes to go once the light reaches it.
const DEMISE: f32 = 0.9;

fn scene_length(_state: &State) -> f32 {
    3.4
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let tsf = ts as f32;
    let (w, h) = (ds.w, ds.h);
    let common = &state.common;

    // The sun, in the corner above the grid.
    let (sx, sy) = (ts / 4 + (w + 1) * ts + ts / 2, ts / 4 + ts / 2 + ts / 4);
    let grown = party::ease_out(party::phase(t, 0.0, 0.5));
    let r = tsf * 0.36 * grown;
    if r >= 1.0 {
        for i in 0..8 {
            let a = party::TURN * i as f32 / 8.0 + t * 0.7;
            party::shape(
                dr,
                sx as f32,
                sy as f32,
                r,
                a,
                &[(1.25, -0.22), (1.25, 0.22), (1.75, 0.0)],
                party::GOLD,
                party::GOLD,
            );
        }
        dr.circle(sx, sy, r as i32, party::GOLD, party::ORANGE);
    }

    // The light reaches each square in turn, the nearest first.
    let far = {
        let (dx, dy) = ((w * ts) as f32, (h * ts) as f32);
        unsafe { crate::sys::sqrt((dx * dx + dy * dy) as f64) as f32 }
    };
    for y in 1..=h {
        for x in 1..=w {
            let xy = (x + y * (w + 2)) as usize;
            let Some(&xi) = common.xinfo.get(xy) else { continue };
            if xi < 0 {
                continue;
            }
            let monster = state.guess[xi as usize];
            let (cx, cy) = (ts / 4 + x * ts + ts / 2, ts / 4 + y * ts + ts / 2 + ts);
            let (dx, dy) = ((cx - sx) as f32, (cy - sy) as f32);
            let dist = unsafe { crate::sys::sqrt((dx * dx + dy * dy) as f64) as f32 };
            let hit = 0.5 + 1.7 * (dist / far).min(1.0);
            let p = party::phase(t, hit, hit + DEMISE);
            if p <= 0.0 {
                continue;
            }
            let seed = xy as u32 * 7 + 1;
            let (fx, fy) = (cx as f32, cy as f32);
            dr.rect(cx - ts / 2 + 1, cy - ts / 2 + 1, ts - 1, ts - 1, COL_BACKGROUND);

            // What is left of the monster, shrinking where it stood.
            let left = ((3 * ts / 4) as f32 * (1.0 - party::ease_in(party::phase(p, 0.0, 0.6)))) as i32;
            match monster {
                GHOST => {
                    if left > ts / 6 {
                        draw_monster(dr, cx, cy - (tsf * 0.25 * p) as i32, left, false, GHOST);
                    }
                    party::puff(dr, fx, fy, tsf * 0.9, party::phase(p, 0.15, 1.0), seed, party::PALE);
                }
                VAMPIRE => {
                    if left > ts / 6 {
                        // Caught in the light: its outline burns white.
                        draw_monster(dr, cx, cy, left, p < 0.3, VAMPIRE);
                    }
                    party::puff(dr, fx, fy, tsf * 0.8, party::phase(p, 0.2, 0.9), seed, party::GREY);
                    // The dust settles in a heap.
                    let heap = party::ease_out(party::phase(p, 0.45, 1.0));
                    if heap > 0.0 {
                        let (hw, hh) = (tsf * 0.3 * heap, tsf * 0.16 * heap);
                        let base = fy + tsf * 0.36;
                        dr.polygon(
                            &[
                                (fx - hw) as i32,
                                base as i32,
                                (fx - hw * 0.3) as i32,
                                (base - hh) as i32,
                                (fx + hw * 0.4) as i32,
                                (base - hh * 0.8) as i32,
                                (fx + hw) as i32,
                                base as i32,
                            ],
                            party::GREY,
                            party::GREY,
                        );
                    }
                }
                ZOMBIE => {
                    if left > ts / 6 {
                        draw_monster(dr, cx, cy + (tsf * 0.2 * p) as i32, left, false, ZOMBIE);
                    }
                    // A headstone comes up where it went down.
                    let up = party::ease_out(party::phase(p, 0.4, 1.0));
                    if up > 0.0 {
                        let (sw, sh) = ((tsf * 0.22) as i32, (tsf * 0.5 * up) as i32);
                        let base = cy + (tsf * 0.36) as i32;
                        if sh > sw {
                            dr.rect(cx - sw, base - sh + sw, 2 * sw + 1, sh - sw, party::GREY);
                            dr.circle(cx, base - sh + sw, sw, party::GREY, party::GREY);
                            if up >= 1.0 {
                                let bar = (ts / 24).max(1);
                                dr.rect(cx - bar / 2, base - sh + sw / 2, bar, sw + sw / 2, party::PALE);
                                dr.rect(cx - sw / 2, base - sh + sw, sw, bar, party::PALE);
                            }
                        }
                        // The earth it stands in.
                        dr.rect(cx - sw - sw / 2, base, 3 * sw + 1, (ts / 16).max(1), party::WOOD);
                    }
                }
                _ => {}
            }
            // A glint as the light arrives.
            let glint = party::phase(p, 0.0, 0.25);
            if glint < 1.0 {
                party::star(dr, fx, fy, tsf * 0.45 * (1.0 - glint), t * 3.0, party::GOLD);
            }
        }
    }
    dr.update(0, 0, ts / 2 + (w + 2) * ts, ts / 2 + (h + 3) * ts);
}

pub static SCENE: party::Scene = crate::scene!(c"Undead", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::compare;
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_undead: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_undead) }
    }

    const KEYS: &str = "gvzGVZ1230eE\u{8}MmaA";

    fn params(text: &str) -> Params {
        let mut p = Undead::default_params();
        Undead::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Undead::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Undead::new_desc(&p, &mut rs, false);
        assert!(made.aux.is_none());
        assert_eq!(Undead::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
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
    fn c_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<(String, i32)>, usize> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mut state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut out = Vec::new();
            let mut refused = None;
            let text = |state| {
                let t = g.text_format.unwrap()(state);
                let text = CStr::from_ptr(t).to_str().unwrap().into();
                free(t as *mut c_void);
                (text, g.status.unwrap()(state))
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
        let text = |state: &State| (Undead::text_format(state), Undead::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Undead::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(text(&state));
        }
        Ok(out)
    }

    /// What the C's Solve gives for a description, or its complaint.
    fn c_solve(p: &str, desc: &str) -> Result<String, String> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut error: *const c_char = core::ptr::null();
            let mv = g.solve.unwrap()(state, state, core::ptr::null(), &mut error);
            let out = if mv.is_null() {
                Err(CStr::from_ptr(error).to_str().unwrap().into())
            } else {
                let text = CStr::from_ptr(mv).to_str().unwrap().into();
                free(mv as *mut c_void);
                Ok(text)
            };
            g.free_game.unwrap()(state);
            out
        })
    }

    fn rust_solve(p: &str, desc: &str) -> Result<String, String> {
        let s = game(p, desc);
        Undead::solve(&s, &s, None).map_err(|e| e.to_str().unwrap().into())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Undead::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Undead::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Undead::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// A description of a grid drawn with `\` and `/` for mirrors, `g`,
    /// `v` and `z` for the monsters to be found and `G`, `V` and `Z`
    /// for monsters given from the start; and its solution as a move.
    /// The clues are those the monsters give, each plus what `adjust`
    /// says for it.
    fn drawn_with(rows: &[&str], adjust: impl Fn(i32) -> i32) -> (String, String, String) {
        let (w, h) = (rows[0].len() as i32, rows.len() as i32);
        let at = |x: i32, y: i32| (x + y * (w + 2)) as usize;
        let mut grid = vec![0; ((w + 2) * (h + 2)) as usize];
        let mut xinfo = vec![-2; grid.len()];
        let mut guess = Vec::new();
        let mut cells = String::new();
        let mut run = 0u8;
        let flush = |cells: &mut String, run: &mut u8| {
            if *run > 0 {
                cells.push((*run - 1 + b'a') as char);
                *run = 0;
            }
        };
        for (y, row) in rows.iter().enumerate() {
            assert_eq!(row.len() as i32, w);
            for (x, c) in row.bytes().enumerate() {
                let here = at(x as i32 + 1, y as i32 + 1);
                if c == b'\\' || c == b'/' {
                    grid[here] = if c == b'\\' { CELL_MIRROR_L } else { CELL_MIRROR_R };
                    xinfo[here] = -1;
                    flush(&mut cells, &mut run);
                    cells.push(if c == b'\\' { 'L' } else { 'R' });
                    continue;
                }
                xinfo[here] = guess.len() as i32;
                guess.push(match c.to_ascii_lowercase() {
                    b'g' => GHOST,
                    b'v' => VAMPIRE,
                    b'z' => ZOMBIE,
                    other => panic!("what is {}?", other as char),
                });
                if c.is_ascii_uppercase() {
                    flush(&mut cells, &mut run);
                    cells.push(c as char);
                } else {
                    if run == 26 {
                        flush(&mut cells, &mut run);
                    }
                    run += 1;
                }
            }
        }
        flush(&mut cells, &mut run);

        let (nums, _) = count_monsters(&guess);
        let paths = make_paths(w, h, &grid, &xinfo);
        let mut clues = vec![0; (2 * (w + h)) as usize];
        for path in &paths {
            clues[path.grid_start as usize] = sightings(path, &guess, false).0;
            clues[path.grid_end as usize] = sightings(path, &guess, true).0;
        }
        let mut desc = format!("{},{},{},{cells}", nums[0], nums[1], nums[2]);
        for (i, clue) in clues.iter().enumerate() {
            write!(desc, ",{}", clue + adjust(i as i32)).unwrap();
        }

        let mut solution = String::from("S");
        for (i, &g) in guess.iter().enumerate() {
            let letter = ['G', 'V', '?', 'Z'][g as usize - 1];
            write!(solution, ";{letter}{i}").unwrap();
        }
        (format!("{w}x{h}"), desc, solution)
    }

    fn drawn(rows: &[&str]) -> (String, String, String) {
        drawn_with(rows, |_| 0)
    }

    // ---- Against the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [None, Some("4x4de"), Some("4x4dt"), Some("5x5de"), Some("5x5dn"), Some("5x5dt")] {
            for seed in 0..4 {
                compare(c(), &undead, p, &format!("seed{seed}"), seed, 300, KEYS);
            }
        }
        for p in ["7x7de", "7x7dn"] {
            compare(c(), &undead, Some(p), "big", 1, 300, KEYS);
        }
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("3x3de", 20),
            ("3x3dn", 20),
            ("3x3dt", 5),
            ("4x4de", 20),
            ("4x4dn", 20),
            ("4x4dt", 20),
            ("5x5de", 10),
            ("5x5dn", 10),
            ("5x5dt", 10),
            ("3x6dn", 10),
            ("6x4dt", 10),
            ("6x6de", 5),
            ("6x6dn", 5),
            ("7x7de", 3),
            ("7x7dn", 3),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(c_desc(p, &seed), rust_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["3x3de", "3x3dn", "3x4dt", "6x4dn", "4x7de", "6x6dt", "3x10dn", "6x5de"] {
            for seed in 0..2 {
                compare(c(), &undead, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "4x4", "3x3dt", "2x5", "5x2", "0x0", "3x18", "18x3", "6x9", "9x6de", "7x7dn", "5", "7dt",
            "4x4dq", "4x4d", "-3x4", "1x54", "54x1",
        ] {
            for full in [false, true] {
                let ours = Undead::validate_params(&params(p), full).map(|e| e.to_str().unwrap().into());
                assert_eq!(c_validate_params(p, full), ours, "{p}");
            }
            with_c_params(p, |cp| unsafe {
                for full in [false, true] {
                    let e = c().0.encode_params.unwrap()(cp, full);
                    assert_eq!(
                        CStr::from_ptr(e).to_str().unwrap(),
                        Undead::encode_params(&params(p), full),
                        "{p}"
                    );
                    free(e as *mut c_void);
                }
            });
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let check = |p: &str, desc: &[u8]| {
            let ours = Undead::validate_desc(&params(p), desc).map(|e| e.to_str().unwrap().into());
            assert_eq!(c_validate_desc(p, desc), ours, "{p}:{}", String::from_utf8_lossy(desc));
        };
        let mut rs = RandomState::new(b"validate");
        for p in ["3x3de", "4x4dn", "5x4dt", "6x9de"] {
            let good = rust_desc(p, "validate");
            check(p, good.as_bytes());
            // Cut short, one character changed, one added or dropped.
            for cut in 0..good.len() {
                check(p, &good.as_bytes()[..cut]);
            }
            for _ in 0..400 {
                let mut bad = good.clone().into_bytes();
                let at = rs.upto(bad.len() as _) as usize;
                let with = b"0123456789,,,aczLRGVZ-x "[rs.upto(24) as usize];
                match rs.upto(3) {
                    0 => bad[at] = with,
                    1 => bad.insert(at, with),
                    _ => {
                        bad.remove(at);
                    }
                }
                check(p, &bad);
                // The wrong size of grid for it, too.
                check("4x5", &bad);
            }
        }
        for desc in [
            "",
            ",,,",
            ",,,i,,,,,,,,,,,,",
            "1,1,1,aLLaLLaLL,,,,,,,,,,,,",
            "3,0,0,GLLGLLGLL,1,1,1,1,1,1,1,1,1,1,1,1",
        ] {
            check("3x3", desc.as_bytes());
        }
    }

    /// Random grids, some with monsters given, as drawings.
    fn random_rows(rs: &mut RandomState, w: usize, h: usize, given: u32) -> Vec<String> {
        (0..h)
            .map(|_| {
                (0..w)
                    .map(|_| {
                        let c = b"\\/gvzgvz"[rs.upto(8) as usize];
                        if c.is_ascii_lowercase() && rs.upto(10) < given as _ {
                            c.to_ascii_uppercase() as char
                        } else {
                            c as char
                        }
                    })
                    .collect()
            })
            .collect()
    }

    #[test]
    fn solve_matches_c() {
        let mut rs = RandomState::new(b"solve");
        let mut seen = std::collections::BTreeMap::new();
        for round in 0..600 {
            // (Small enough for the C to try every combination.)
            let (w, h) = [(3, 3), (4, 3), (3, 5), (4, 4)][round % 4];
            let rows = random_rows(&mut rs, w, h, [0, 2, 5][round % 3]);
            let rows: Vec<&str> = rows.iter().map(String::as_str).collect();
            // Now and then a clue that is one out.
            let wrong = if round % 5 == 0 { rs.upto((2 * (w + h)) as _) as i32 } else { -1 };
            let (p, desc, solution) = drawn_with(&rows, |i| (i == wrong) as i32);
            if Undead::validate_desc(&params(&p), desc.as_bytes()).is_some() {
                continue;
            }
            let ours = rust_solve(&p, &desc);
            assert_eq!(c_solve(&p, &desc), ours, "{p}:{desc}");
            match ours {
                Ok(mv) => {
                    if wrong < 0 {
                        assert_eq!(mv, solution, "{p}:{desc}");
                    }
                    *seen.entry("solved").or_insert(0) += 1;
                }
                Err(e) => {
                    *seen
                        .entry(if e.contains("inconsistent") { "inconsistent" } else { "unsolvable" })
                        .or_insert(0) += 1
                }
            }
        }
        assert!(seen.values().all(|&n| n >= 20) && seen.len() == 3, "{seen:?}");
    }

    #[test]
    fn play_matches_c() {
        let mut rs = RandomState::new(b"play");
        for round in 0..60 {
            let rows = random_rows(&mut rs, 4, 4, [0, 3][round % 2]);
            let rows: Vec<&str> = rows.iter().map(String::as_str).collect();
            let (p, desc, solution) = drawn(&rows);
            let state = game(&p, &desc);
            let n = state.guess.len() as u32;
            let mut moves: Vec<String> = Vec::new();
            for _ in 0..40 {
                let i = rs.upto((n + 2) as _) as i32 - 1;
                moves.push(match rs.upto(12) {
                    0 => "M".into(),
                    1 => format!("D{},{}", rs.upto(7) as i32 - 1, rs.upto(7) as i32 - 1),
                    2 => format!("G{i};V{};z{i}", i + 1),
                    3 => solution.clone(),
                    4 => solution[2..].into(),
                    5 => format!("E{i}"),
                    k => format!("{}{i}", b"GVZgvz"[k as usize - 6] as char),
                });
            }
            let moves: Vec<&str> = moves.iter().map(String::as_str).collect();
            // A refused move ends the C's game here, so play on from
            // each one that was not.
            let mut kept: Vec<&str> = Vec::new();
            for mv in moves {
                kept.push(mv);
                let (ours, theirs) = (rust_play(&p, &desc, &kept), c_play(&p, &desc, &kept));
                assert_eq!(theirs, ours, "{p}:{desc} {kept:?}");
                if ours.is_err() {
                    kept.pop();
                }
            }
        }
    }

    #[test]
    fn bad_moves_are_refused_as_in_c() {
        let (p, desc, _) = drawn(&["g\\v", "zzg", "/vg"]);
        for mv in [
            "",
            "G",
            "G7",
            "G-1",
            "G 3",
            "G+3",
            "Gx",
            "X1",
            "D0,0",
            "D1,1",
            "D0,1",
            "D4,2",
            "D2,4",
            "D1",
            "D1,",
            "D,1",
            "D 0, 1",
            "S",
            "S;",
            "SG0",
            "S;G0;;V1",
            "G0V1",
            "G0;",
            ";G0",
            "M;M",
            "MG3",
            "g0;v0;z0;E0",
            "D1,0;D1,0",
            "G0;D9,9",
        ] {
            assert_eq!(c_play(&p, &desc, &[mv]), rust_play(&p, &desc, &[mv]), "{mv:?}");
        }
    }

    // ---- The quick ways against the C's slow ones ----

    /// Every way to fill squares from what each may hold, in the C's
    /// order: the first counts most, ghost before vampire before zombie.
    fn fillings(domain: &[i32]) -> Vec<Vec<i32>> {
        let mut out: Vec<Vec<i32>> = vec![Vec::new()];
        for &d in domain {
            let mut next = Vec::new();
            for partial in &out {
                for t in types(d) {
                    let mut longer = partial.clone();
                    longer.push(1 << t);
                    next.push(longer);
                }
            }
            out = next;
        }
        out
    }

    /// `narrow_path` as the C does it.
    fn slow_narrow_path(path: &Path, nums: [i32; 3], guess: &mut [i32]) {
        let domain: Vec<i32> = path.mapping.iter().map(|&m| guess[m as usize]).collect();
        let mut possible = vec![0; domain.len()];
        for filling in fillings(&domain) {
            let mut tried = guess.to_vec();
            for (&m, &monster) in path.mapping.iter().zip(&filling) {
                tried[m as usize] = monster;
            }
            let (counts, _) = count_monsters(&tried);
            if (0..3).all(|t| counts[t] <= nums[t])
                && sightings(path, &tried, false).0 == path.sightings_start
                && sightings(path, &tried, true).0 == path.sightings_end
            {
                for (can, monster) in possible.iter_mut().zip(&filling) {
                    *can |= monster;
                }
            }
        }
        for (&m, &can) in path.mapping.iter().zip(&possible) {
            guess[m as usize] &= can;
        }
    }

    /// A random grid's lines of sight, with the clues of a random
    /// filling, that filling and the numbers of monsters in it.
    fn random_board(rs: &mut RandomState, w: i32, h: i32) -> (Vec<Path>, Vec<i32>, [i32; 3]) {
        loop {
            let Some(mut layout) = random_layout(w, h, rs) else { continue };
            let mut paths = make_paths(w, h, &layout.grid, &layout.xinfo);
            sort_paths(&mut paths);
            let solution: Vec<i32> = (0..layout.num_total).map(|_| 1 << rs.upto(3)).collect();
            let (nums, _) = count_monsters(&solution);
            set_clues(w, h, &mut layout, &mut paths, &solution);
            return (paths, solution, nums);
        }
    }

    #[test]
    fn lines_are_narrowed_as_by_trying_everything() {
        let mut rs = RandomState::new(b"narrow");
        let mut narrowed = 0;
        for round in 0..300 {
            let (w, h) = [(3, 3), (4, 4), (5, 4), (3, 7)][round % 4];
            let (paths, solution, mut nums) = random_board(&mut rs, w, h);
            // What the squares may hold: anything, with some known and
            // some part known; and now and then fewer of some monster
            // than there are, or a clue that cannot be met.
            let mut guess: Vec<i32> = solution
                .iter()
                .map(|&m| match rs.upto(4) {
                    0 => m,
                    1 => m | (1 << rs.upto(3)),
                    _ => ANY,
                })
                .collect();
            if round % 7 == 0 {
                nums[rs.upto(3) as usize] -= 1;
            }
            for path in &paths {
                if path.mapping.is_empty() || path.mapping.len() > 9 {
                    continue;
                }
                let mut slow = guess.clone();
                slow_narrow_path(path, nums, &mut slow);
                let mut quick = guess.clone();
                narrow_path(path, nums, &mut quick);
                assert_eq!(slow, quick, "round {round} line from {}", path.grid_start);
                narrowed += (quick != guess) as i32;
                // Carry on from there, as the solver does.
                guess = quick;
            }
        }
        assert!(narrowed > 300, "{narrowed}");
    }

    #[test]
    fn fillings_seen_as_nothing_else_are_found_in_the_c_order() {
        let mut rs = RandomState::new(b"unique");
        let mut found = 0;
        for round in 0..300 {
            let (w, h) = [(3, 3), (4, 4), (5, 4), (3, 7)][round % 4];
            let (paths, solution, _) = random_board(&mut rs, w, h);
            for path in paths.iter().filter(|path| !path.mapping.is_empty() && path.mapping.len() <= 9) {
                // Some squares filled already, as when lines cross.
                let domain: Vec<i32> = path
                    .mapping
                    .iter()
                    .map(|&m| if rs.upto(3) == 0 { solution[m as usize] } else { ANY })
                    .collect();

                // The C's way: count the fillings that show each pair
                // of clues, and keep those alone in theirs.
                let view = |filling: &[i32]| {
                    let mut tried = vec![0; solution.len()];
                    for (&m, &monster) in path.mapping.iter().zip(filling) {
                        tried[m as usize] = monster;
                    }
                    (sightings(path, &tried, false).0, sightings(path, &tried, true).0)
                };
                let all = fillings(&domain);
                let mut counts = std::collections::BTreeMap::new();
                for filling in &all {
                    *counts.entry(view(filling)).or_insert(0) += 1;
                }
                let slow: Vec<Vec<i32>> = all.iter().filter(|f| counts[&view(f)] == 1).cloned().collect();

                let quick = Views::new(path, &domain).unique(path, &domain);
                assert_eq!(slow, quick, "round {round} line from {}", path.grid_start);
                found += quick.len();
            }
        }
        assert!(found > 1000, "{found}");
    }

    #[test]
    fn solutions_are_counted_as_by_trying_everything() {
        let mut rs = RandomState::new(b"count");
        let mut seen = [0; 3];
        for round in 0..300 {
            let (w, h) = [(3, 3), (4, 3), (4, 4)][round % 3];
            let (mut paths, solution, nums) = random_board(&mut rs, w, h);
            if solution.len() > 11 {
                continue;
            }
            if round % 4 == 0 {
                let which = rs.upto(paths.len() as _) as usize;
                paths[which].sightings_start += 1;
            }
            let start: Vec<i32> =
                solution.iter().map(|&m| if rs.upto(5) == 0 { m | (1 << rs.upto(3)) } else { ANY }).collect();

            let right = |filling: &[i32]| {
                let (counts, _) = count_monsters(filling);
                (0..3).all(|t| counts[t] <= nums[t])
                    && paths.iter().all(|path| {
                        sightings(path, filling, false).0 == path.sightings_start
                            && sightings(path, filling, true).0 == path.sightings_end
                    })
            };
            let slow: Vec<Vec<i32>> = fillings(&start).into_iter().filter(|f| right(f)).collect();

            let mut guess = start.clone();
            let unique = solve_bruteforce(&paths, nums, &mut guess);
            assert_eq!(unique, slow.len() == 1, "round {round}");
            if unique {
                assert_eq!(guess, slow[0], "round {round}");
            }
            seen[slow.len().min(2)] += 1;
        }
        assert!(seen.iter().all(|&n| n >= 15), "{seen:?}");
    }

    #[test]
    fn a_long_line_of_sight_is_no_trouble() {
        // Eighteen monsters in a row: 387 million combinations for
        // each row in the C.
        let row = "gvzzvgzgvvzgzzgvgz";
        let (p, desc, solution) = drawn(&[row, "vvgzgzzvgzvgvzzgvg", "zgvgzvgzzgvvzgvzgv"]);
        assert_eq!(p, "18x3");
        let t = std::time::Instant::now();
        // (Clues along the rows and down the columns do not pin all of
        // it down: there may be one answer or several, but it is found
        // out at once.)
        match rust_solve(&p, &desc) {
            Ok(mv) => assert_eq!(mv, solution),
            Err(e) => assert_eq!(e, "Puzzle is unsolvable"),
        }
        // One long line by way of mirrors, with what it sees given so
        // that it has one answer.
        let (p, desc, solution) = drawn(&["GvZ\\", "/VzG", "ZGv\\", "/vGZ", "gZV\\", "/ZgV", "GVz\\"]);
        assert_eq!(rust_solve(&p, &desc).as_deref(), Ok(solution.as_str()), "{desc}");
        assert!(t.elapsed().as_secs() < 5);
    }

    // ---- Grids larger than the C's ----

    #[test]
    fn large_grids_have_one_solution() {
        for (p, seeds) in [
            ("8x8de", 4),
            ("8x8dn", 4),
            ("8x8dt", 4),
            ("11x5dt", 4),
            ("20x20de", 2),
            ("20x20dn", 2),
            ("20x20dt", 2),
            ("40x40de", 1),
            ("40x13dn", 1),
        ] {
            let mut search_needed = 0;
            for seed in 0..seeds {
                let desc = with_original_generators(false, || rust_desc(p, &format!("large{seed}")));
                let state = game(p, &desc);
                let common = &state.common;

                // The line-by-line solver does easy and normal ones.
                let mut guess = state.guess.clone();
                let (by_lines, _, inconsistent) =
                    solve_by_lines(&common.paths, common.nums(), &mut guess, true);
                assert!(!inconsistent);
                if p.ends_with('t') {
                    search_needed += !by_lines as i32;
                } else {
                    assert!(by_lines, "{p}:{desc}");
                }
                // Exactly one solution, and Solve finds it.
                let (mut count, mut first) = (0, None);
                count_solutions(
                    &common.paths,
                    common.nums(),
                    state.guess.clone(),
                    &mut count,
                    &mut first,
                    &mut i64::MAX.clone(),
                );
                assert_eq!(count, 1, "{p}:{desc}");
                let solved = played(&state, &rust_solve(p, &desc).unwrap());
                assert_eq!(Some(solved.guess.clone()), first);
                assert!(solved.cell_errors.iter().chain(&solved.hint_errors).all(|&e| !e));
                // Played by hand, it is finished.
                let by_hand = played(&state, &rust_solve(p, &desc).unwrap()[2..]);
                assert_eq!(Undead::status(&by_hand), 1);
            }
            if p.ends_with('t') {
                assert!(search_needed * 2 >= seeds, "{p}: {search_needed} of {seeds}");
            }
        }
    }

    #[test]
    fn a_normal_large_grid_needs_all_it_is_given() {
        let p = "12x12dn";
        let desc = with_original_generators(false, || rust_desc(p, "needed"));
        let state = game(p, &desc);
        let common = &state.common;
        let given: Vec<usize> = (0..state.guess.len()).filter(|&i| common.fixed[i]).collect();
        assert!(!given.is_empty());
        for &i in &given {
            let mut guess = state.guess.clone();
            guess[i] = ANY;
            assert!(!solve_by_lines(&common.paths, common.nums(), &mut guess, true).0, "{i}");
        }
    }

    #[test]
    fn original_generators_make_large_grids_the_c_way() {
        // Just past the C's limit its way still gets there.
        let p = params("7x8de");
        let mut rs = RandomState::new(b"original");
        let expected = generate(&p, &mut rs);
        assert_eq!(with_original_generators(true, || rust_desc("7x8de", "original")), expected);
        assert!(!expected.contains(['G', 'V', 'Z']));
        // And within the limit the setting changes nothing.
        for on in [false, true] {
            assert_eq!(with_original_generators(on, || rust_desc("6x9dn", "same")), c_desc("6x9dn", "same"));
        }
    }

    #[test]
    fn sizes_are_limited() {
        let check = |p: &str| Undead::validate_params(&params(p), true).map(|e| e.to_str().unwrap());
        assert_eq!(check("40x40dt"), None);
        assert_eq!(check("3x40"), None);
        assert_eq!(check("41x3"), Some("Grid is too big"));
        assert_eq!(check("3x41"), Some("Grid is too big"));
        assert_eq!(check("2x41"), Some("Width must be at least 3"));
        assert_eq!(check("10x10dn"), None);
    }

    // ---- The game itself ----

    /// A small puzzle with one answer:
    ///
    /// ```text
    ///      1  0  1
    ///   1  g  \  v  1
    ///   2  z  z  g  2
    ///   2  /  v  g  1
    ///      1  3  1
    /// ```
    fn small() -> (String, String, String) {
        drawn(&["g\\v", "zzg", "/vg"])
    }

    fn ui() -> Ui {
        Ui {
            hx: 0,
            hy: 0,
            hshow: false,
            hpencil: false,
            hcursor: false,
            ascii: false,
            pencil_keep_highlight: true,
        }
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        let total = state.guess.len();
        let common = &state.common;
        let mut ds = DrawState {
            tilesize,
            started: true,
            w: common.params.w,
            h: common.params.h,
            monsters: vec![ANY; total],
            pencils: vec![0; total],
            count_errors: [false; 3],
            cell_errors: vec![false; common.wh],
            hint_errors: vec![false; 2 * common.paths.len()],
            hints_done: vec![false; 2 * common.paths.len()],
            hx: 0,
            hy: 0,
            hshow: false,
            hpencil: false,
            hflash: false,
            ascii: false,
            counts_y1: 0,
            counts_y2: 0,
            counts_ghost_x1: 0,
            counts_ghost_x2: 0,
            counts_vampire_x1: 0,
            counts_vampire_x2: 0,
            counts_zombie_x1: 0,
            counts_zombie_x2: 0,
        };
        ds.place_counts();
        ds
    }

    /// The middle of grid square (x, y), counting the clues as row and
    /// column 0, at a tile size of 40.
    fn middle(x: i32, y: i32) -> (i32, i32) {
        (10 + x * 40 + 20, 10 + (y + 1) * 40 + 20)
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h, diff, full) in [
            ("4x4dn", 4, 4, DIFF_NORMAL, "4x4dn"),
            ("5x7de", 5, 7, DIFF_EASY, "5x7de"),
            ("6dt", 6, 6, DIFF_TRICKY, "6x6dt"),
            ("9x3", 9, 3, DIFF_NORMAL, "9x3dn"),
            ("4x4dq", 4, 4, DIFF_NORMAL, "4x4dn"),
        ] {
            let p = params(text);
            assert_eq!(p, Params { w, h, diff }, "{text}");
            assert_eq!(Undead::encode_params(&p, true), full);
            assert_eq!(Undead::encode_params(&p, false), format!("{w}x{h}"));
        }
        assert_eq!(Undead::default_params(), params("4x4dn"));
    }

    #[test]
    fn presets_are_valid() {
        let mut names = Vec::new();
        let mut i = 0;
        while let Some((name, p)) = Undead::fetch_preset(i) {
            assert_eq!(Undead::validate_params(&p, true), None);
            names.push(name);
            i += 1;
        }
        assert_eq!(names.len(), 8);
        assert_eq!(names[0], "4x4 Easy");
        assert_eq!(names[5], "5x5 Tricky");
        assert_eq!(names[7], "7x7 Normal");
        assert!(Undead::fetch_preset(-1).is_none());
    }

    #[test]
    fn descriptions_are_read_as_written() {
        let (p, desc, _) = small();
        assert_eq!(p, "3x3");
        assert_eq!(desc, "3,2,2,aLdRb,1,0,1,1,2,1,1,3,1,2,2,1");
        let state = game(&p, &desc);
        let common = &state.common;
        assert_eq!(common.nums(), [3, 2, 2]);
        assert_eq!(common.num_total, 7);
        assert_eq!(state.guess, [ANY; 7]);
        assert!(common.fixed.iter().all(|&f| !f));
        // Six lines of sight, those with fewest monsters first.
        let lengths: Vec<usize> = common.paths.iter().map(|path| path.mapping.len()).collect();
        assert_eq!(lengths.len(), 6);
        assert!(lengths.windows(2).all(|pair| pair[0] <= pair[1]), "{lengths:?}");
        assert_eq!(
            Undead::text_format(&state),
            "G: 3 V: 2 Z: 2\n\n   1 0 1  \n 1 . \\ . 1\n 2 . . . 2\n 2 / . . 1\n   1 3 1  \n"
        );

        // Monsters given are there from the start and stay.
        let (p, desc, _) = drawn(&["G\\v", "zZg", "/vG"]);
        assert_eq!(desc, "3,2,2,GLbZaRaG,1,0,1,1,2,1,1,3,1,2,2,1");
        let state = game(&p, &desc);
        assert_eq!(state.guess, [GHOST, ANY, ANY, ZOMBIE, ANY, ANY, GHOST]);
        assert_eq!(state.common.fixed, [true, false, false, true, false, false, true]);
    }

    #[test]
    fn long_runs_of_squares_are_split() {
        let rows = ["gvzgvzg"; 4];
        let (p, desc, _) = drawn(&rows);
        assert!(desc.starts_with("12,8,8,zb,"), "{desc}");
        assert_eq!(game(&p, &desc).guess.len(), 28);
        // As the generator writes them.
        let layout = Layout { grid: vec![CELL_EMPTY; 9 * 6], xinfo: (0..54).collect(), num_total: 28 };
        assert!(describe(7, 4, &layout, [12, 8, 8], &[0; 54]).starts_with("12,8,8,zb,"));
    }

    #[test]
    fn the_keys_are_the_monsters_and_two_more() {
        let (keys, arrows) = Undead::request_keys(&params("4x4"));
        let labels: Vec<(Option<&str>, i32)> = keys.iter().map(|k| (k.label.as_deref(), k.button)).collect();
        assert_eq!(
            labels,
            [
                (Some("Ghost"), b'G' as i32),
                (Some("Vampire"), b'V' as i32),
                (Some("Zombie"), b'Z' as i32),
                (None, 8),
                (Some("Mark"), b'M' as i32)
            ]
        );
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT);
    }

    #[test]
    fn moves_place_monsters_and_finish_the_game() {
        let (p, desc, solution) = small();
        let state = game(&p, &desc);
        let mut s = state.clone();
        for mv in solution[2..].split(';') {
            assert_eq!(Undead::status(&s), 0);
            s = played(&s, mv);
        }
        assert!(s.solved && !s.cheated);
        assert_eq!(Undead::status(&s), 1);
        assert_eq!(Undead::flash_length(&state, &s, 1, &mut ui()), FLASH_TIME);
        assert!(Undead::changed_state(&mut ui(), Some(&state), &s));

        // Solve fills it in without that counting as a win.
        let solved = played(&state, &solution);
        assert!(solved.cheated && !solved.solved);
        assert_eq!(solved.guess, s.guess);
        assert_eq!(Undead::flash_length(&state, &solved, 1, &mut ui()), 0.0);
        assert!(!Undead::changed_state(&mut ui(), Some(&state), &solved));
    }

    #[test]
    fn pencil_marks_toggle_and_go_when_cleared() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let s = played(&state, "g2;z2");
        assert_eq!(s.pencils[2], 5);
        assert_eq!(played(&s, "g2").pencils[2], 4);
        let s = played(&s, "V2");
        assert_eq!((s.guess[2], s.pencils[2]), (VAMPIRE, 5));
        let s = played(&s, "E2");
        assert_eq!((s.guess[2], s.pencils[2]), (ANY, 0));
        // Mark fills every open square with all three.
        let s = played(&played(&state, "G0"), "M");
        assert_eq!(s.pencils, [0, 7, 7, 7, 7, 7, 7]);
    }

    #[test]
    fn clues_are_ticked_off_and_back() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let s = played(&state, "D1,0");
        assert_eq!(s.hints_done.iter().position(|&d| d), Some(0));
        let s = played(&s, "D0,1;D4,3;D2,4");
        let done: Vec<usize> = (0..12).filter(|&i| s.hints_done[i]).collect();
        assert_eq!(done, [0, 5, 7, 11]);
        assert!(played(&s, "D1,0").hints_done.iter().filter(|&&d| d).count() == 3);
        assert!(Undead::execute_move(&state, b"D0,0").is_none());
        assert!(Undead::execute_move(&state, b"D2,2").is_none());
    }

    #[test]
    fn errors_are_found_and_flagged() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        assert!(state.cell_errors.iter().chain(&state.hint_errors).all(|&e| !e));

        // Four ghosts where there are three: the number is wrong, and
        // every ghost with it.
        let s = played(&state, "G0;G1;G2;G3");
        assert_eq!(s.count_errors, [true, false, false]);
        let at = |x: i32, y: i32| (x + y * 5) as usize;
        assert!(s.cell_errors[at(1, 1)] && s.cell_errors[at(3, 1)] && s.cell_errors[at(1, 2)]);

        // The clue above the mirror sees nothing; a zombie round the
        // corner from it is one too many, and the whole line is marked
        // with the clue. (The clue at the line's other end sees one.)
        let s = played(&state, "Z1");
        assert_eq!(s.count_errors, [false; 3]);
        assert!(s.hint_errors[1] && !s.hint_errors[3]);
        assert!(s.cell_errors[at(2, 1)] && s.cell_errors[at(3, 1)] && !s.cell_errors[at(1, 1)]);
        // A clue that can no longer be reached is wrong as well: the
        // left of the middle row sees two.
        let s = played(&state, "G2");
        assert!(!s.hint_errors[10]);
        let s = played(&s, "G3");
        assert!(s.hint_errors[10], "{:?}", s.hint_errors);
        // Taking it back clears the marks.
        let s = played(&s, "E2;E3");
        assert!(s.cell_errors.iter().chain(&s.hint_errors).all(|&e| !e));
    }

    #[test]
    fn solve_reports_what_is_wrong() {
        let (p, desc, solution) = small();
        assert_eq!(rust_solve(&p, &desc).as_deref(), Ok(solution.as_str()));
        // A clue no filling gives.
        let (p, bad, _) = drawn_with(&["g\\v", "zzg", "/vg"], |i| (i == 0) as i32 * 3);
        assert_eq!(rust_solve(&p, &bad), Err("Puzzle is inconsistent".into()));
        // Nothing to tell two answers apart.
        let (p, loose, _) = drawn(&["gv/", "vg/", "//\\"]);
        assert_eq!(rust_solve(&p, &loose), Err("Puzzle is unsolvable".into()), "{loose}");
        // Solve goes by the monsters given, not by what is on the board.
        let state = game("3x3", &desc);
        let muddled = played(&state, "Z0;Z1;g3");
        assert_eq!(Undead::solve(&state, &muddled, None).unwrap(), solution);
    }

    #[test]
    fn clicks_highlight_and_keys_fill() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let ds = drawstate(&state, 40);
        let mut ui = ui();
        let click = |ui: &mut Ui, state: &State, x: i32, y: i32, button: i32| {
            let (px, py) = middle(x, y);
            Undead::interpret_move(state, ui, Some(&ds), px, py, button)
        };
        let key =
            |ui: &mut Ui, state: &State, k: u8| Undead::interpret_move(state, ui, Some(&ds), 0, 0, k as i32);

        // A key with nothing chosen does nothing.
        assert_eq!(key(&mut ui, &state, b'G'), Move::Unused);

        assert_eq!(click(&mut ui, &state, 1, 1, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(ui.hshow && !ui.hpencil && !ui.hcursor && (ui.hx, ui.hy) == (1, 1));
        assert_eq!(made(key(&mut ui, &state, b'g')), "G0");
        assert_eq!(made(key(&mut ui, &state, b'2')), "V0");
        assert_eq!(made(key(&mut ui, &state, b'Z')), "Z0");
        assert!(ui.hshow);
        // Clearing an empty square changes nothing but is not ignored.
        assert_eq!(key(&mut ui, &state, 8), Move::UiUpdate);
        let with_ghost = played(&state, "G0");
        assert_eq!(key(&mut ui, &with_ghost, b'G'), Move::UiUpdate);
        assert_eq!(made(key(&mut ui, &with_ghost, 8)), "E0");
        assert_eq!(made(key(&mut ui, &with_ghost, b'e')), "E0");

        // A second tap on the square goes to pencil, a third back.
        assert_eq!(click(&mut ui, &state, 1, 1, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(ui.hshow && ui.hpencil);
        assert_eq!(made(key(&mut ui, &state, b'v')), "v0");
        assert_eq!(key(&mut ui, &state, b'0'), Move::UiUpdate);
        assert_eq!(made(key(&mut ui, &played(&state, "v0"), b'0')), "E0");
        assert_eq!(click(&mut ui, &state, 1, 1, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(ui.hshow && !ui.hpencil);

        // Another square; a mirror takes no highlight.
        assert_eq!(click(&mut ui, &state, 3, 2, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!((ui.hx, ui.hy), (3, 2));
        assert_eq!(click(&mut ui, &state, 2, 1, ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!((ui.hx, ui.hy), (3, 2));

        // The right button pencils, and on the same square lets go.
        assert_eq!(click(&mut ui, &state, 2, 2, ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert!(ui.hpencil && (ui.hx, ui.hy) == (2, 2));
        assert_eq!(click(&mut ui, &state, 2, 2, ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert!(!ui.hshow && !ui.hpencil && (ui.hx, ui.hy) == (0, 0));
        // But not on a square that holds a monster.
        assert_eq!(click(&mut ui, &with_ghost, 1, 1, ffi::RIGHT_BUTTON), Move::Unused);

        // A clue is ticked off; anywhere else outside lets go.
        assert_eq!(made(click(&mut ui, &state, 2, 0, ffi::LEFT_BUTTON)), "D2,0");
        assert_eq!(made(click(&mut ui, &state, 4, 3, ffi::RIGHT_BUTTON)), "D4,3");
        click(&mut ui, &state, 1, 1, ffi::LEFT_BUTTON);
        assert_eq!(click(&mut ui, &state, 0, 0, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(!ui.hshow);

        // Marks and letters need no square.
        assert_eq!(made(key(&mut ui, &state, b'm')), "M");
        assert_eq!(key(&mut ui, &state, b'a'), Move::UiUpdate);
        assert!(ui.ascii);
    }

    #[test]
    fn the_monsters_above_the_grid_are_buttons() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let ds = drawstate(&state, 40);
        let y = (ds.counts_y1 + ds.counts_y2) / 2;
        let ghost = (ds.counts_ghost_x1 + ds.counts_ghost_x2) / 2;
        let vampire = (ds.counts_vampire_x1 + ds.counts_vampire_x2) / 2;
        let zombie = (ds.counts_zombie_x1 + ds.counts_zombie_x2) / 2;
        assert!(ghost < vampire && vampire < zombie);

        let mut ui = ui();
        let (px, py) = middle(3, 3);
        Undead::interpret_move(&state, &mut ui, Some(&ds), px, py, ffi::LEFT_BUTTON);
        let tap = |ui: &mut Ui, x: i32| Undead::interpret_move(&state, ui, Some(&ds), x, y, ffi::LEFT_BUTTON);
        assert_eq!(made(tap(&mut ui, ghost)), "G6");
        assert_eq!(made(tap(&mut ui, vampire)), "V6");
        assert_eq!(made(tap(&mut ui, zombie)), "Z6");
        ui.hpencil = true;
        assert_eq!(made(tap(&mut ui, ghost)), "g6");
        assert_eq!(made(tap(&mut ui, zombie)), "z6");
        // Between them is outside the grid: the highlight goes.
        assert_eq!(tap(&mut ui, ds.counts_ghost_x2 + 1), Move::UiUpdate);
        assert!(!ui.hshow);
        assert_eq!(tap(&mut ui, ghost), Move::UiUpdate);
    }

    #[test]
    fn the_cursor_moves_and_switches_to_pencil() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let ds = drawstate(&state, 40);
        let mut ui = ui();
        let key = |ui: &mut Ui, k: i32| Undead::interpret_move(&state, ui, Some(&ds), 0, 0, k);

        // The first arrow shows it at the top left.
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert!(ui.hshow && ui.hcursor && (ui.hx, ui.hy) == (1, 1));
        key(&mut ui, ffi::CURSOR_UP);
        key(&mut ui, ffi::CURSOR_LEFT);
        assert_eq!((ui.hx, ui.hy), (1, 1));
        for _ in 0..5 {
            key(&mut ui, ffi::CURSOR_RIGHT);
            key(&mut ui, ffi::CURSOR_DOWN);
        }
        assert_eq!((ui.hx, ui.hy), (3, 3));
        assert_eq!(Undead::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str(), Ok("Pencil"));
        assert_eq!(Undead::current_key_label(&ui, &state, ffi::CURSOR_SELECT2).to_str(), Ok("Clear"));
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.hpencil);
        assert_eq!(Undead::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str(), Ok("Ink"));
        assert_eq!(made(key(&mut ui, b'z' as i32)), "z6");
        // With the cursor, clearing what is clear is no move at all.
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT2), Move::Unused);
        key(&mut ui, ffi::CURSOR_SELECT);
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT2), Move::Unused);
        // On a mirror there is nothing to clear or to fill.
        key(&mut ui, ffi::CURSOR_LEFT);
        key(&mut ui, ffi::CURSOR_LEFT);
        assert_eq!((ui.hx, ui.hy), (1, 3));
        assert_eq!(Undead::current_key_label(&ui, &state, ffi::CURSOR_SELECT2).to_str(), Ok(""));
        assert_eq!(key(&mut ui, b'G' as i32), Move::Unused);
    }

    #[test]
    fn the_highlight_goes_after_an_entry_if_asked() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let ds = drawstate(&state, 40);
        let mut ui = ui();
        ui.pencil_keep_highlight = false;
        let (px, py) = middle(1, 1);
        let key =
            |ui: &mut Ui, state: &State, k: u8| Undead::interpret_move(state, ui, Some(&ds), 0, 0, k as i32);

        Undead::interpret_move(&state, &mut ui, Some(&ds), px, py, ffi::LEFT_BUTTON);
        assert_eq!(made(key(&mut ui, &state, b'G')), "G0");
        assert!(!ui.hshow);
        // Also when the monster was there already.
        Undead::interpret_move(&state, &mut ui, Some(&ds), px, py, ffi::LEFT_BUTTON);
        assert_eq!(key(&mut ui, &played(&state, "G0"), b'G'), Move::UiUpdate);
        assert!(!ui.hshow);
        // And after a pencil mark.
        Undead::interpret_move(&state, &mut ui, Some(&ds), px, py, ffi::RIGHT_BUTTON);
        assert!(ui.hshow && ui.hpencil);
        assert_eq!(made(key(&mut ui, &state, b'z')), "z0");
        assert!(!ui.hshow && !ui.hpencil);
        // But not for the keyboard cursor.
        Undead::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_DOWN);
        assert_eq!((ui.hx, ui.hy), (1, 2));
        assert_eq!(made(key(&mut ui, &state, b'V')), "V2");
        assert!(ui.hshow);
    }

    #[test]
    fn a_pencil_highlight_goes_when_its_square_is_filled() {
        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let filled = played(&state, "G0");
        let mut ui = Ui { hx: 1, hy: 1, hshow: true, hpencil: true, ..ui() };
        assert!(!Undead::changed_state(&mut ui, Some(&state), &state));
        assert!(ui.hshow);
        Undead::changed_state(&mut ui, Some(&state), &filled);
        assert!(!ui.hshow);
        // The keyboard cursor stays.
        let mut keyed = Ui { hx: 1, hy: 1, hshow: true, hpencil: true, hcursor: true, ..tests::ui() };
        Undead::changed_state(&mut keyed, Some(&state), &filled);
        assert!(keyed.hshow);
    }

    #[test]
    fn showing_the_cursor_puts_it_on_the_grid() {
        let mut ui = ui();
        Undead::set_cursor_visibility(&mut ui, true);
        assert!(ui.hshow && (ui.hx, ui.hy) == (1, 1));
        ui.hx = 3;
        Undead::set_cursor_visibility(&mut ui, false);
        Undead::set_cursor_visibility(&mut ui, true);
        assert!(ui.hshow && (ui.hx, ui.hy) == (3, 1));

        let (p, desc, _) = small();
        let state = game(&p, &desc);
        let ds = drawstate(&state, 40);
        assert_eq!(Undead::cursor_location(&ui, &ds, &state, &params(&p)), Some((130, 90, 40, 40)));
        ui.hshow = false;
        assert_eq!(Undead::cursor_location(&ui, &ds, &state, &params(&p)), None);
    }

    #[test]
    fn preferences_are_listed() {
        let mut ui = ui();
        ui.ascii = true;
        let prefs = Undead::get_prefs(&ui);
        assert_eq!(prefs.len(), 2);
        match &prefs[PREF_PENCIL_KEEP_HIGHLIGHT] {
            ConfigItem::Boolean { kw, value, .. } => {
                assert_eq!(*kw, Some(c"pencil-keep-highlight"));
                assert!(*value);
            }
            _ => panic!(),
        }
        match &prefs[PREF_MONSTERS] {
            ConfigItem::Choices { kw, kws, selected, .. } => {
                assert_eq!(*kw, Some(c"monsters"));
                assert_eq!(*kws, Some(c":pictures:letters"));
                assert_eq!(*selected, 1);
            }
            _ => panic!(),
        }
    }

    #[test]
    fn sizes_follow_the_tile() {
        assert_eq!(Undead::compute_size(&params("4x4"), 64, None), (2 * 16 + 6 * 64, 2 * 16 + 7 * 64));
        assert_eq!(Undead::compute_size(&params("7x3"), 30, None), (2 * 7 + 9 * 30, 2 * 7 + 6 * 30));
    }
}
