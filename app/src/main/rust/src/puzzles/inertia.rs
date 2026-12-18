//! Inertia: slide around a grid collecting gems without hitting a mine.
//!
//! Ported from `inertia.c` in Simon Tatham's Portable Puzzle Collection.
//! The game was invented by Ben Olmstead; see the C file for the history.

use crate::ffi;
use crate::game::{Blitter, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

// Used in the game state.
const BLANK: u8 = b'b';
const GEM: u8 = b'g';
const MINE: u8 = b'm';
const STOP: u8 = b's';
const WALL: u8 = b'w';
/// Used in game descriptions.
const START: u8 = b'S';
/// Used during generation.
const POSSGEM: u8 = b'G';
/// Used only in the draw state.
const UNDRAWN: u16 = b'?' as u16;

const DIRECTIONS: i32 = 8;
const DP1: i32 = DIRECTIONS + 1;

/// The horizontal step of a direction. Directions count clockwise in
/// eighths of a turn from straight up.
fn dx(dir: i32) -> i32 {
    if dir & 3 == 0 {
        0
    } else if dir & 7 > 4 {
        -1
    } else {
        1
    }
}

/// The vertical step of a direction.
fn dy(dir: i32) -> i32 {
    dx(dir + 6)
}

/// What is at a square. Everything outside the grid is wall.
fn at(w: i32, h: i32, grid: &[u8], x: i32, y: i32) -> u8 {
    if x < 0 || x >= w || y < 0 || y >= h {
        WALL
    } else {
        grid[(y * w + x) as usize]
    }
}

const COL_BACKGROUND: usize = 0;
const COL_OUTLINE: usize = 1;
const COL_HIGHLIGHT: usize = 2;
const COL_LOWLIGHT: usize = 3;
const COL_PLAYER: usize = 4;
const COL_DEAD_PLAYER: usize = 5;
const COL_MINE: usize = 6;
const COL_GEM: usize = 7;
const COL_WALL: usize = 8;
const COL_HINT: usize = 9;
const NCOLOURS: usize = 10;

const PREFERRED_TILESIZE: i32 = 32;
const BASE_ANIM_LENGTH: f32 = 0.1;
const FLASH_LENGTH: f32 = 0.3;
const FLASH_DEAD: i32 = 0x100;
const FLASH_WIN: i32 = 0x200;
const FLASH_MASK: i32 = 0x300;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
}

#[derive(Debug)]
pub struct State {
    w: i32,
    h: i32,
    px: i32,
    py: i32,
    gems: i32,
    grid: Vec<u8>,
    distance_moved: i32,
    dead: bool,
    cheated: bool,
    solnpos: usize,
    /// The solver's route as directions, while the player follows it.
    soln: Option<Rc<Vec<u8>>>,
}

impl Clone for State {
    /// A copy is never dead, exactly as `dup_game` in the C has it. Every
    /// copy the midend makes goes through here, and what it draws depends
    /// on this: the state a move is animated from is such a copy.
    fn clone(&self) -> State {
        State {
            w: self.w,
            h: self.h,
            px: self.px,
            py: self.py,
            gems: self.gems,
            grid: self.grid.clone(),
            distance_moved: self.distance_moved,
            dead: false,
            cheated: self.cheated,
            solnpos: self.solnpos,
            soln: self.soln.clone(),
        }
    }
}

pub struct Ui {
    anim_length: f32,
    flashtype: i32,
    deaths: i32,
    just_made_move: bool,
    just_died: bool,
}

pub struct DrawState {
    tilesize: i32,
    started: bool,
    grid: Vec<u16>,
    player_background: Option<Blitter>,
    player_bg_saved: bool,
    pbgx: i32,
    pbgy: i32,
}

impl DrawState {
    fn border(&self) -> i32 {
        // The small-screen layout, as built for Android.
        self.tilesize / 4
    }
    fn highlight_width(&self) -> i32 {
        self.tilesize / 10
    }
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }
    fn square_at(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }
}

const PRESETS: [Params; 3] = [Params { w: 10, h: 8 }, Params { w: 15, h: 12 }, Params { w: 20, h: 16 }];

// ----------------------------------------------------------------------
// Solver used by the grid generator.

/// Whether the ball can get from square 1 moving in direction 1 to square
/// 2 moving in direction 2 in one step: either by stopping and setting
/// off again, or by carrying on.
#[allow(clippy::too_many_arguments)]
fn can_go(w: i32, h: i32, grid: &[u8], x1: i32, y1: i32, dir1: i32, x2: i32, y2: i32, dir2: i32) -> bool {
    let here = at(w, h, grid, x1, y1);
    // Returning false if we're already on a mine or in a wall.
    if here == WALL || here == MINE {
        return false;
    }

    // If the two squares are the same, the direction can change only if
    // the ball can stop here: on a stop, on the start, or against a wall.
    if x2 == x1
        && y2 == y1
        && (here == STOP || here == START || at(w, h, grid, x1 + dx(dir1), y1 + dy(dir1)) == WALL)
    {
        return true;
    }

    // Otherwise the ball moves one square onwards in the same direction,
    // which it can do if that square is not a wall or a mine.
    x2 == x1 + dx(dir1)
        && y2 == y1 + dy(dir1)
        && dir1 == dir2
        && matches!(at(w, h, grid, x2, y2), BLANK | GEM | STOP | START)
}

/// Marks as possible gems the blank squares that the ball can both reach
/// from the start and get back to the start from, and counts them.
fn find_gem_candidates(w: i32, h: i32, grid: &mut [u8]) -> usize {
    let wh = (w * h) as usize;
    let directions = DIRECTIONS as usize;
    let start = grid.iter().position(|&c| c == START).expect("no starting square") as i32;
    let (sx, sy) = (start % w, start / w);

    // Two breadth-first searches over (square, direction) pairs: forwards
    // from the start, and backwards to it.
    let mut reachable = [vec![false; wh * directions], vec![false; wh * directions]];
    let mut positions: Vec<i32> = Vec::with_capacity(wh * directions);
    for (pass, reachable) in reachable.iter_mut().enumerate() {
        let sign = if pass == 0 { 1 } else { -1 };
        positions.clear();
        for dir in 0..DIRECTIONS {
            let index = (sy * w + sx) * DIRECTIONS + dir;
            positions.push(index);
            reachable[index as usize] = true;
        }
        let mut head = 0;
        while head < positions.len() {
            let index = positions[head];
            head += 1;
            let dir = index % DIRECTIONS;
            let x = (index / DIRECTIONS) % w;
            let y = index / (w * DIRECTIONS);

            for n in -1..DIRECTIONS {
                let (x2, y2, d2) =
                    if n < 0 { (x + sign * dx(dir), y + sign * dy(dir), dir) } else { (x, y, n) };
                if x2 < 0 || x2 >= w || y2 < 0 || y2 >= h {
                    continue;
                }
                let i2 = ((y2 * w + x2) * DIRECTIONS + d2) as usize;
                if reachable[i2] {
                    continue;
                }
                let ok = if pass == 0 {
                    can_go(w, h, grid, x, y, dir, x2, y2, d2)
                } else {
                    can_go(w, h, grid, x2, y2, d2, x, y, dir)
                };
                if ok {
                    positions.push(i2 as i32);
                    reachable[i2] = true;
                }
            }
        }
    }

    // A square is a possible gem if some direction of travel through it is
    // reachable both ways.
    let mut possgems = 0;
    for pos in 0..wh {
        if grid[pos] == BLANK
            && (0..directions)
                .any(|d| reachable[0][pos * directions + d] && reachable[1][pos * directions + d])
        {
            grid[pos] = POSSGEM;
            possgems += 1;
        }
    }
    possgems
}

// ----------------------------------------------------------------------
// Grid generation.

fn gengrid(w: i32, h: i32, rs: &mut RandomState) -> Vec<u8> {
    let wh = (w * h) as usize;
    let fifth = wh / 5;
    let mut grid = vec![BLANK; wh];
    let mut dist = vec![0i32; wh];
    let mut list: Vec<usize> = Vec::with_capacity(wh);

    // The largest distance from any square to the nearest possible gem
    // that we accept. It is relaxed if grids keep failing it.
    let mut maxdist_threshold = 2;
    let mut tries = 0;

    loop {
        // Start with a random grid: a fifth each of walls, stops and
        // mines, one start, and the rest blank.
        assert!(3 * fifth < wh);
        grid[..fifth].fill(WALL);
        grid[fifth..2 * fifth].fill(STOP);
        grid[2 * fifth..3 * fifth].fill(MINE);
        grid[3 * fifth] = START;
        grid[3 * fifth + 1..].fill(BLANK);
        rs.shuffle(&mut grid);

        // Find the blanks that could hold gems, and require that there be
        // at least enough of them.
        let possgems = find_gem_candidates(w, h, &mut grid);
        if possgems < fifth {
            continue;
        }

        // We don't want the possible gems to be all in one part of the
        // grid, so measure how far the furthest square is from one.
        dist.fill(-1);
        list.clear();
        for (pos, &c) in grid.iter().enumerate() {
            if c == POSSGEM {
                dist[pos] = 0;
                list.push(pos);
            }
        }
        let mut maxdist = 0;
        let mut head = 0;
        while head < list.len() {
            let pos = list[head];
            head += 1;
            maxdist = maxdist.max(dist[pos]);
            let (x, y) = (pos as i32 % w, pos as i32 / w);
            for d in 0..DIRECTIONS {
                let (x2, y2) = (x + dx(d), y + dy(d));
                if x2 >= 0 && x2 < w && y2 >= 0 && y2 < h {
                    let p2 = (y2 * w + x2) as usize;
                    if dist[p2] < 0 {
                        dist[p2] = dist[pos] + 1;
                        list.push(p2);
                    }
                }
            }
        }
        assert!(list.len() == wh);

        if maxdist > maxdist_threshold {
            tries += 1;
            if tries == 50 {
                maxdist_threshold += 1;
                tries = 0;
            }
            continue;
        }

        // Now place gems on a random selection of the candidates.
        list.clear();
        list.extend((0..wh).filter(|&pos| grid[pos] == POSSGEM));
        rs.shuffle(&mut list);
        for (i, &pos) in list.iter().enumerate() {
            grid[pos] = if i < fifth { GEM } else { BLANK };
        }
        return grid;
    }
}

// ----------------------------------------------------------------------
// The solver the player can ask for.

/// Where a move in direction `d` from `(x, y)` ends, as a graph node: a
/// square together with either a direction still being travelled in (the
/// ball has just picked up a gem) or `DIRECTIONS` for at rest. -1 means
/// the move runs into a mine.
fn move_goes_to(w: i32, h: i32, grid: &[u8], mut x: i32, mut y: i32, d: i32) -> i32 {
    let dr;
    loop {
        if at(w, h, grid, x + dx(d), y + dy(d)) == WALL {
            dr = DIRECTIONS; // hit a wall, so end up stationary
            break;
        }
        x += dx(d);
        y += dy(d);
        match at(w, h, grid, x, y) {
            STOP => {
                dr = DIRECTIONS; // hit a stop, so end up stationary
                break;
            }
            GEM => {
                dr = d; // hit a gem, so we're still moving
                break;
            }
            MINE => return -1, // hit a mine, so the move is invalid
            _ => {}
        }
    }
    (y * w + x) * DP1 + dr
}

const NO_SOLUTION: &CStr = c"Unable to find a solution from this starting point";

/// Finds a route that collects every gem, as a move string.
///
/// This builds the graph of positions the ball can be in, then grows a
/// closed tour from the start by repeatedly splicing in the cheapest
/// detour to the nearest uncollected gem, and finally shortens the tour
/// section by section. See the long comment in the C for the reasoning.
fn solve_state(state: &State) -> Result<String, &'static CStr> {
    let (w, h) = (state.w, state.h);
    let wh = (w * h) as usize;
    let grid = &state.grid[..];

    if !grid.contains(&GEM) {
        return Err(c"Game is already solved");
    }

    // Breadth-first search to find all the interesting graph nodes.
    let mut nodeindex = vec![-1i32; DP1 as usize * wh];
    let mut nodes: Vec<i32> = Vec::new();
    nodes.push((state.py * w + state.px) * DP1 + DIRECTIONS);
    nodeindex[nodes[0] as usize] = 0;
    let moves_from = |nc: i32| {
        let d = nc % DP1;
        let (x, y) = (nc / DP1 % w, nc / DP1 / w);
        // A ball at rest can go any way; a moving one only onwards.
        (0..DIRECTIONS)
            .filter(move |&dd| d >= DIRECTIONS || d == dd)
            .map(move |dd| move_goes_to(w, h, grid, x, y, dd))
            .filter(move |&nnc| nnc >= 0 && nnc != nc)
    };
    let mut head = 0;
    while head < nodes.len() {
        let nc = nodes[head];
        head += 1;
        for nnc in moves_from(nc) {
            if nodeindex[nnc as usize] < 0 {
                nodeindex[nnc as usize] = nodes.len() as i32;
                nodes.push(nnc);
            }
        }
    }
    let n = nodes.len();

    // The edges out of each node, and (sorted by target) into each node.
    let mut edges: Vec<i32> = Vec::with_capacity(DIRECTIONS as usize * n);
    let mut edgei: Vec<usize> = Vec::with_capacity(n + 1);
    let mut backedges: Vec<(i32, i32)> = Vec::new();
    for (i, &nc) in nodes.iter().enumerate() {
        edgei.push(edges.len());
        for nnc in moves_from(nc) {
            let target = nodeindex[nnc as usize];
            edges.push(target);
            backedges.push((target, i as i32));
        }
    }
    edgei.push(edges.len());
    let nedges = edges.len();

    backedges.sort_unstable();
    let mut backedgei = vec![0usize; n + 1];
    let mut j = 0;
    for (i, &(target, _)) in backedges.iter().enumerate() {
        while j < target as usize {
            j += 1;
            backedgei[j] = i;
        }
    }
    // The C leaves the entries for any nodes after the last edge target
    // unset, apart from the final one; they are never read, because every
    // node but the first has an edge into it.
    for entry in backedgei.iter_mut().skip(j + 1) {
        *entry = nedges;
    }
    let backedges: Vec<i32> = backedges.into_iter().map(|(_, source)| source).collect();

    // The tour so far. Node index 0 is the starting position.
    let mut circuit: Vec<i32> = vec![0];

    // Which gems are as yet unvisited.
    let mut unvisited: Vec<i32> = grid.iter().map(|&c| (c == GEM) as i32).collect();

    // The C runs four breadth-first searches over the whole graph for
    // every gem, which makes a hint on a 100x100 board take seconds, and
    // a new one is worked out whenever the player leaves the route. The
    // searches here produce the same numbers wherever the C looks at them
    // but do far less work; how is explained at each.

    // Distances from the nearest point of the circuit to each node, and
    // from each node back to the circuit. As the circuit grows these can
    // only shrink, so they are corrected outwards from the new part of the
    // circuit instead of being worked out afresh.
    let mut from_circuit = vec![-1i32; n];
    let mut to_circuit = vec![-1i32; n];
    let mut queue: Vec<i32> = Vec::new();
    fn relax(queue: &mut Vec<i32>, dp: &mut [i32], ep: &[i32], ei: &[usize]) {
        let mut head = 0;
        while head < queue.len() {
            let ni = queue[head] as usize;
            head += 1;
            for &ti in &ep[ei[ni]..ei[ni + 1]] {
                if dp[ti as usize] < 0 || dp[ti as usize] > dp[ni] + 1 {
                    dp[ti as usize] = dp[ni] + 1;
                    queue.push(ti);
                }
            }
        }
        queue.clear();
    }
    for (dp, ep, ei) in [(&mut from_circuit, &edges, &edgei), (&mut to_circuit, &backedges, &backedgei)] {
        dp[0] = 0;
        queue.push(0);
        relax(&mut queue, dp, ep, ei);
    }

    // Distances from the target gem to each node (`dist`), and from each
    // node to the target (`dist2`), found only as far out as turns out to
    // be needed. The lists hold the nodes reached, nearest first.
    let mut dist = vec![-1i32; n];
    let mut dist2 = vec![-1i32; n];
    let mut list: Vec<i32> = Vec::new();
    let mut list2: Vec<i32> = Vec::new();
    /// Carries a breadth-first search on until everything nearer than
    /// `depth` has been expanded. Returns where to resume.
    fn extend(
        list: &mut Vec<i32>,
        mut head: usize,
        dp: &mut [i32],
        ep: &[i32],
        ei: &[usize],
        depth: i32,
    ) -> usize {
        while head < list.len() && dp[list[head] as usize] < depth {
            let ni = list[head] as usize;
            head += 1;
            for &ti in &ep[ei[ni]..ei[ni + 1]] {
                if dp[ti as usize] < 0 {
                    dp[ti as usize] = dp[ni] + 1;
                    list.push(ti);
                }
            }
        }
        head
    }

    let mut err = None;

    loop {
        // Find the nearest unvisited gem.
        let mut bestdist = -1;
        let mut target = None;
        for i in 0..n {
            if unvisited[(nodes[i] / DP1) as usize] != 0 && from_circuit[i] >= 0 && to_circuit[i] >= 0 {
                let thisdist = from_circuit[i] + to_circuit[i];
                if bestdist < 0 || bestdist > thisdist {
                    bestdist = thisdist;
                    target = Some(i);
                }
            }
        }
        // If we get to here, we haven't found any unvisited gem that we
        // can get to and back from, so we stop adding to the circuit.
        let Some(target) = target else { break };

        // Find the cheapest place to splice a visit to the target into
        // the circuit: either a round trip from one vertex, or a detour
        // between two consecutive ones.
        //
        // A splice that costs `c` only involves nodes within `c` of the
        // target, so the searches from the target go out to a limited
        // depth, and the answer stands once it costs no more than that
        // depth: every splice as cheap has then been seen, in the same
        // order as the C sees them. Otherwise the depth is doubled.
        for (dp, reached) in [(&mut dist, &mut list), (&mut dist2, &mut list2)] {
            for &ni in reached.iter() {
                dp[ni as usize] = -1;
            }
            reached.clear();
            dp[target] = 0;
            reached.push(target as i32);
        }
        let (mut head, mut head2) = (0, 0);
        let mut depth = bestdist.max(1);
        let ends = loop {
            head = extend(&mut list, head, &mut dist, &edges, &edgei, depth);
            head2 = extend(&mut list2, head2, &mut dist2, &backedges, &backedgei, depth);

            let mut ends = None;
            bestdist = -1;
            for i in 0..circuit.len() {
                let here = circuit[i] as usize;
                // Try a round trip from vertex i.
                if dist[here] >= 0 && dist2[here] >= 0 {
                    let thisdist = dist[here] + dist2[here];
                    if bestdist < 0 || thisdist < bestdist {
                        bestdist = thisdist;
                        ends = Some((i, i));
                    }
                }
                // Try a trip from vertex i via the target to vertex i+1.
                if i + 1 < circuit.len() && dist2[here] >= 0 && dist[circuit[i + 1] as usize] >= 0 {
                    let thisdist = dist2[here] + dist[circuit[i + 1] as usize];
                    if bestdist < 0 || thisdist < bestdist {
                        bestdist = thisdist;
                        ends = Some((i, i + 1));
                    }
                }
            }

            let exhausted = head == list.len() && head2 == list2.len();
            if exhausted || (bestdist >= 0 && bestdist <= depth) {
                break ends;
            }
            depth = depth.saturating_mul(2);
        };
        let Some((n1, mut n2)) = ends else {
            // We couldn't find a round trip taking in this gem at all.
            err = Some(NO_SOLUTION);
            break;
        };

        // Make room in the circuit for the new path. The nodes that were
        // at n2 and after move up; what was there stays in the gap, which
        // matters when n1 == n2.
        let mut extralen = (dist2[circuit[n1] as usize] + dist[circuit[n2] as usize]) as usize;
        if n1 != n2 {
            extralen -= 1;
        }
        let oldlen = circuit.len();
        circuit.resize(oldlen + extralen, 0);
        circuit.copy_within(n2..oldlen, n2 + extralen);
        n2 += extralen;

        // Write the new path in: backwards from n2 to the target, then
        // forwards from n1 to the target.
        for pass in 0..2 {
            let (ep, ei, dp, nn) =
                if pass == 0 { (&backedges, &backedgei, &dist, n2) } else { (&edges, &edgei, &dist2, n1) };
            let mut ni = circuit[nn] as usize;
            let mut dest = nn;
            loop {
                circuit[dest] = ni as i32;
                if dp[ni] == 0 {
                    break;
                }
                dest = if pass == 0 { dest - 1 } else { dest + 1 };
                ni = ep[ei[ni]..ei[ni + 1]]
                    .iter()
                    .map(|&ti| ti as usize)
                    .find(|&ti| dp[ti] == dp[ni] - 1)
                    .expect("no way on towards the gem");
            }
        }

        // Every gem on the new path has now been visited, and its nodes
        // are part of the circuit.
        for (dp, ep, ei) in [(&mut from_circuit, &edges, &edgei), (&mut to_circuit, &backedges, &backedgei)] {
            for &ni in &circuit[n1..=n2] {
                if dp[ni as usize] != 0 {
                    dp[ni as usize] = 0;
                    queue.push(ni);
                }
            }
            relax(&mut queue, dp, ep, ei);
        }
        for &ni in &circuit[n1..=n2] {
            unvisited[(nodes[ni as usize] / DP1) as usize] = 0;
        }
    }

    // From here on `dist` is used for searches between two points of the
    // circuit, and only the entries a search touched are cleared.
    for &ni in &list {
        dist[ni as usize] = -1;
    }
    list.clear();

    // Now shorten the circuit. Going along it in each direction in turn,
    // take each stretch between one gem that is visited nowhere else and
    // the next, and replace it with a shortest path.
    loop {
        let oldlen = circuit.len();

        for dir in [1i32, -1] {
            unvisited.fill(0);
            for &ni in &circuit {
                let xy = (nodes[ni as usize] / DP1) as usize;
                if grid[xy] == GEM {
                    unvisited[xy] += 1;
                }
            }

            // If there's any gem we didn't end up visiting at all, give
            // up.
            if (0..wh).any(|i| grid[i] == GEM && unvisited[i] == 0) {
                err = Some(NO_SOLUTION);
                break;
            }

            let mut i: i32 = if dir > 0 { 0 } else { circuit.len() as i32 - 1 };
            let mut j = i;
            while i >= 0 && (i as usize) < circuit.len() {
                let xy = (nodes[circuit[i as usize] as usize] / DP1) as usize;
                if grid[xy] == GEM && unvisited[xy] > 1 {
                    unvisited[xy] -= 1;
                } else if grid[xy] == GEM || i as usize == circuit.len() - 1 {
                    // The section from p to q can be optimised.
                    let mut p = i.min(j) as usize;
                    let mut q = i.max(j) as usize;

                    for &ni in &list {
                        dist[ni as usize] = -1;
                    }
                    list.clear();
                    let (from, to) = (circuit[p] as usize, circuit[q] as usize);
                    dist[from] = 0;
                    list.push(from as i32);
                    let mut head = 0;
                    while head < list.len() && dist[to] < 0 {
                        let ni = list[head] as usize;
                        head += 1;
                        for &ti in &edges[edgei[ni]..edgei[ni + 1]] {
                            if dist[ti as usize] < 0 {
                                dist[ti as usize] = dist[ni] + 1;
                                list.push(ti);
                            }
                        }
                    }

                    let thisdist = dist[to];
                    assert!(thisdist >= 0 && thisdist as usize <= q - p);
                    let thisdist = thisdist as usize;

                    let len = circuit.len();
                    circuit.copy_within(q..len, p + thisdist);
                    circuit.truncate(len - (q - p) + thisdist);
                    q = p + thisdist;

                    if dir > 0 {
                        i = q as i32; // resume the loop from the right place
                    }

                    let mut dest = q;
                    let mut ni = circuit[q] as usize;
                    loop {
                        circuit[dest] = ni as i32;
                        if dist[ni] == 0 {
                            break;
                        }
                        dest -= 1;
                        ni = backedges[backedgei[ni]..backedgei[ni + 1]]
                            .iter()
                            .map(|&ti| ti as usize)
                            .find(|&ti| dist[ti] == dist[ni] - 1)
                            .expect("no way back along the shortened section");
                    }

                    // Count the gems on the new section as visited by it.
                    loop {
                        p += 1;
                        if p >= q {
                            break;
                        }
                        let xy = (nodes[circuit[p] as usize] / DP1) as usize;
                        if grid[xy] == GEM {
                            unvisited[xy] += 1;
                        }
                    }

                    j = i;
                }
                i += dir;
            }
        }

        // If we've shortened the circuit, go round again: another pass
        // may do better still.
        if circuit.len() == oldlen {
            break;
        }
    }

    if let Some(err) = err {
        return Err(err);
    }

    // Encode the solution as a move string: one direction for each
    // point at which the ball is at rest.
    let mut soln = String::with_capacity(circuit.len() + 1);
    soln.push('S');
    let position = |ni: i32| (nodes[ni as usize] / DP1 % w, nodes[ni as usize] / DP1 / w);
    let (mut x, mut y) = position(circuit[0]);
    for &ni in &circuit[1..] {
        if nodes[ni as usize] % DP1 != DIRECTIONS {
            continue;
        }
        let (x2, y2) = position(ni);
        let (sx, sy) = ((x2 - x).signum(), (y2 - y).signum());
        let d = (0..DIRECTIONS).find(|&d| dx(d) == sx && dy(d) == sy).expect("a move that goes nowhere");
        soln.push((b'0' + d as u8) as char);
        x = x2;
        y = y2;
    }
    Ok(soln)
}

impl State {
    fn at(&self, x: i32, y: i32) -> u8 {
        at(self.w, self.h, &self.grid, x, y)
    }

    /// The direction the solver says to go next, if it has been asked.
    fn next_hint(&self) -> Option<i32> {
        self.soln.as_ref().and_then(|s| s.get(self.solnpos)).map(|&d| d as i32)
    }

    fn install_new_solution(&mut self, mv: &[u8]) {
        assert!(mv.first() == Some(&b'S'));
        self.soln = Some(Rc::new(mv[1..].iter().map(|&c| c.wrapping_sub(b'0')).collect()));
        self.cheated = true;
        self.solnpos = 0;
    }

    fn discard_solution(&mut self) {
        self.soln = None;
        self.solnpos = 0;
    }
}

// ----------------------------------------------------------------------
// Drawing routines.

fn draw_player(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, dead: bool, hintdir: i32) {
    let ts = ds.tilesize;
    if dead {
        // An eight-pointed splat.
        let unit = |d: i32| -> (f32, f32) {
            let (x1, y1) = (dx(d) as f32, dy(d) as f32);
            let len = unsafe { sys::sqrt((x1 * x1 + y1 * y1) as f64) } as f32;
            (x1 / len, y1 / len)
        };
        let reach = (ts * 3 / 7) as f32;
        let mut coords = [0i32; DIRECTIONS as usize * 4];
        for d in 0..DIRECTIONS {
            let (x1, y1) = unit(d);
            let (x3, y3) = unit(d + 1);
            let (x2, y2) = ((x1 + x3) / 4.0, (y1 + y3) / 4.0);
            let at = d as usize * 4;
            coords[at] = x + ts / 2 + (reach * x1) as i32;
            coords[at + 1] = y + ts / 2 + (reach * y1) as i32;
            coords[at + 2] = x + ts / 2 + (reach * x2) as i32;
            coords[at + 3] = y + ts / 2 + (reach * y2) as i32;
        }
        dr.polygon(&coords, COL_DEAD_PLAYER as i32, COL_OUTLINE as i32);
    } else {
        dr.circle(x + ts / 2, y + ts / 2, ts / 3, COL_PLAYER as i32, COL_OUTLINE as i32);
    }

    if !dead && hintdir >= 0 {
        // An arrow pointing the way the solver would go.
        let scale: f32 = if dx(hintdir) != 0 && dy(hintdir) != 0 { 0.8 } else { 1.0 };
        let ax = ((ts * 2 / 5) as f32 * scale * dx(hintdir) as f32) as i32;
        let ay = ((ts * 2 / 5) as f32 * scale * dy(hintdir) as f32) as i32;
        let (px, py) = (-ay, ax);
        let (ox, oy) = (x + ts / 2, y + ts / 2);
        let coords = [
            ox + px / 9,
            oy + py / 9,
            ox + px / 9 + ax * 2 / 3,
            oy + py / 9 + ay * 2 / 3,
            ox + px / 3 + ax * 2 / 3,
            oy + py / 3 + ay * 2 / 3,
            ox + ax,
            oy + ay,
            ox - px / 3 + ax * 2 / 3,
            oy - py / 3 + ay * 2 / 3,
            ox - px / 9 + ax * 2 / 3,
            oy - py / 9 + ay * 2 / 3,
            ox - px / 9,
            oy - py / 9,
        ];
        dr.polygon(&coords, COL_HINT as i32, COL_OUTLINE as i32);
    }

    dr.update(x, y, ts, ts);
}

fn draw_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, v: i32) {
    let ts = ds.tilesize;
    let (tx, ty) = (ds.coord(x), ds.coord(y));
    let bg = if v & FLASH_DEAD != 0 {
        COL_DEAD_PLAYER
    } else if v & FLASH_WIN != 0 {
        COL_HIGHLIGHT
    } else {
        COL_BACKGROUND
    } as i32;
    let v = v & !FLASH_MASK;

    dr.clip(tx + 1, ty + 1, ts - 1, ts - 1);
    dr.rect(tx + 1, ty + 1, ts - 1, ts - 1, bg);

    if v == WALL as i32 {
        if dr.modern() {
            // The app's look: a flat block.
            dr.tile(tx + 1, ty + 1, ts - 1, ts - 1, COL_HIGHLIGHT as i32, COL_LOWLIGHT as i32, bg);
        } else {
            let hw = ds.highlight_width();
            let mut coords = [tx + ts - 1, ty + ts - 1, tx + ts - 1, ty + 1, tx + 1, ty + ts - 1];
            dr.polygon(&coords, COL_LOWLIGHT as i32, COL_LOWLIGHT as i32);
            coords[0] = tx + 1;
            coords[1] = ty + 1;
            dr.polygon(&coords, COL_HIGHLIGHT as i32, COL_HIGHLIGHT as i32);
            dr.rect(tx + 1 + hw, ty + 1 + hw, ts - 2 * hw, ts - 2 * hw, COL_WALL as i32);
        }
    } else if v == MINE as i32 {
        let (cx, cy) = (tx + ts / 2, ty + ts / 2);
        let r = ts / 2 - 3;
        let mine = COL_MINE as i32;
        dr.circle(cx, cy, 5 * r / 6, mine, mine);
        dr.rect(cx - r / 6, cy - r, 2 * (r / 6) + 1, 2 * r + 1, mine);
        dr.rect(cx - r, cy - r / 6, 2 * r + 1, 2 * (r / 6) + 1, mine);
        dr.rect(cx - r / 3, cy - r / 3, r / 3, r / 4, COL_HIGHLIGHT as i32);
    } else if v == STOP as i32 {
        dr.circle(tx + ts / 2, ty + ts / 2, ts * 3 / 7, -1, COL_OUTLINE as i32);
        dr.rect(tx + ts * 3 / 7, ty + 1, ts - 2 * (ts * 3 / 7) + 1, ts - 1, bg);
        dr.rect(tx + 1, ty + ts * 3 / 7, ts - 1, ts - 2 * (ts * 3 / 7) + 1, bg);
    } else if v == GEM as i32 {
        let (cx, cy, r) = (tx + ts / 2, ty + ts / 2, ts * 5 / 14);
        let coords = [cx, cy - r, cx - r, cy, cx, cy + r, cx + r, cy];
        dr.polygon(&coords, COL_GEM as i32, COL_OUTLINE as i32);
    }

    dr.unclip();
    dr.update(tx, ty, ts, ts);
}

pub struct Inertia;

impl Game for Inertia {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Inertia";
    const WINHELP_TOPIC: &'static CStr = c"games.inertia";
    const HTMLHELP_TOPIC: &'static CStr = c"inertia";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILESIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_UI_ENCODING: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[0].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let params = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{}", params.w, params.h), params.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = params.w;
        if let Some(height) = string[digits(string)..].strip_prefix(b"x") {
            params.h = atoi(height);
        }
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
        // Avoid completely degenerate cases which only have one row or
        // column. We probably could generate completable puzzles of that
        // shape, but they'd be forced to be extremely boring.
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must both be at least two");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        // The grid construction algorithm creates 1/5 as many gems as
        // grid squares, and must create at least one gem to have an
        // actual puzzle. However, an area-five grid is ruled out by the
        // above constraint, so the practical minimum is six.
        if params.w * params.h < 6 {
            return Some(c"Grid area must be at least six squares");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let grid = gengrid(params.w, params.h, rs);
        NewDesc { desc: String::from_utf8(grid).expect("grid characters are ASCII"), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let wh = (params.w * params.h) as usize;
        let mut starts = 0;
        let mut gems = 0;
        for i in 0..wh {
            let Some(&c) = desc.get(i) else {
                return Some(c"Not enough data to fill grid");
            };
            if !matches!(c, WALL | START | STOP | GEM | MINE | BLANK) {
                return Some(c"Unrecognised character in game description");
            }
            starts += (c == START) as i32;
            gems += (c == GEM) as i32;
        }
        if desc.len() > wh {
            return Some(c"Too much data to fit in grid");
        }
        if starts < 1 {
            return Some(c"No starting square specified");
        }
        if starts > 1 {
            return Some(c"More than one starting square specified");
        }
        if gems < 1 {
            return Some(c"No gems specified");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w, params.h);
        assert!(desc.len() == (w * h) as usize);
        let mut grid = desc.to_vec();
        let (mut px, mut py) = (-1, -1);
        let mut gems = 0;
        for (i, c) in grid.iter_mut().enumerate() {
            if *c == START {
                *c = STOP;
                px = i as i32 % w;
                py = i as i32 / w;
            } else if *c == GEM {
                gems += 1;
            }
        }
        assert!(gems > 0);
        assert!(px >= 0 && py >= 0);
        State {
            w,
            h,
            px,
            py,
            gems,
            grid,
            distance_moved: 0,
            dead: false,
            cheated: false,
            solnpos: 0,
            soln: None,
        }
    }

    fn solve(_orig: &State, currstate: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        solve_state(currstate)
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w as usize, state.h as usize);
        let (cw, ch) = (4, 2);
        let (gw, gh) = (cw * w + 2, ch * h + 1);
        let len = gw * gh;
        let mut board = vec![b' '; len];
        board[len - 2] = b'+';
        board[len - 1] = b'\n';

        for r in 0..h {
            for c in 0..w {
                let cell = r * ch * gw + cw * c;
                let center = cell + gw * ch / 2 + cw / 2;
                match state.grid[r * w + c] {
                    GEM => board[center] = b'o',
                    MINE => board[center] = b'M',
                    STOP => {
                        board[center - 1] = b'(';
                        board[center + 1] = b')';
                    }
                    WALL => board[center - 1..=center + 1].fill(b'X'),
                    _ => {}
                }
                if r as i32 == state.py && c as i32 == state.px {
                    if !state.dead {
                        board[center] = b'@';
                    } else {
                        board[center - 1..=center + 1].copy_from_slice(b":-(");
                    }
                }
                board[cell] = b'+';
                board[cell + 1..cell + cw].fill(b'-');
                for i in 1..ch {
                    board[cell + i * gw] = b'|';
                }
            }
            for c in 0..ch {
                board[(r * ch + c) * gw + gw - 2] = if c == 0 { b'+' } else { b'|' };
                board[(r * ch + c) * gw + gw - 1] = b'\n';
            }
        }
        board[len - gw..len - 2].fill(b'-');
        for c in 0..w {
            board[len - gw + cw * c] = b'+';
        }
        String::from_utf8(board).expect("board characters are ASCII")
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui { anim_length: 0.0, flashtype: 0, deaths: 0, just_made_move: false, just_died: false }
    }

    fn encode_ui(ui: &Ui) -> Option<String> {
        // The deaths counter needs preserving across a serialisation.
        Some(format!("D{}", ui.deaths))
    }

    fn decode_ui(ui: &mut Ui, encoding: &[u8], _state: Option<&State>) {
        if let Some((deaths, _)) = encoding.strip_prefix(b"D").and_then(scan_int) {
            ui.deaths = deaths;
        }
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        (Vec::new(), ffi::ANDROID_ARROWS_DIAGONALS)
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // Increment the deaths counter. We only do this if
        // ui.just_made_move is set (redoing a suicide move doesn't kill
        // you _again_), and also we only do it if the game wasn't already
        // completed (once you're finished, you can play).
        ui.just_died = old.is_some_and(|old| !old.dead && new.dead && ui.just_made_move && old.gems != 0);
        if ui.just_died {
            ui.deaths += 1;
        }
        ui.just_made_move = false;
        new.gems == 0 && !new.cheated && !new.dead && old.is_some_and(|old| old.gems != 0)
    }

    fn current_key_label(_ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) && state.next_hint().is_some() {
            c"Advance"
        } else {
            c""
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
        const KEYPAD: i32 = ffi::MOD_NUM_KEYPAD;
        const KEY_1: i32 = KEYPAD | b'1' as i32;
        const KEY_2: i32 = KEYPAD | b'2' as i32;
        const KEY_3: i32 = KEYPAD | b'3' as i32;
        const KEY_4: i32 = KEYPAD | b'4' as i32;
        const KEY_6: i32 = KEYPAD | b'6' as i32;
        const KEY_7: i32 = KEYPAD | b'7' as i32;
        const KEY_8: i32 = KEYPAD | b'8' as i32;
        const KEY_9: i32 = KEYPAD | b'9' as i32;

        let mut dir = -1;
        match button {
            ffi::LEFT_BUTTON => {
                // Mouse input: the angle of the click from the ball's
                // position, to the nearest eighth of a turn.
                let Some(ds) = ds else { return Move::Unused };
                let (tx, ty) = (ds.square_at(x), ds.square_at(y));
                if tx != state.px || ty != state.py {
                    let (ddx, ddy) = (tx - state.px, ty - state.py);
                    // dx,dy rather than dy,dx are passed so that the
                    // octants end up the right way round.
                    let mut angle = unsafe { sys::atan2(ddx as f64, -ddy as f64) } as f32;
                    angle =
                        (angle + (core::f64::consts::PI / 8.0) as f32) / (core::f64::consts::PI / 4.0) as f32;
                    assert!(angle > -16.0);
                    dir = (angle + 16.0) as i32 & 7;
                }
            }
            ffi::CURSOR_UP | KEY_8 => dir = 0,
            ffi::CURSOR_DOWN | KEY_2 => dir = 4,
            ffi::CURSOR_LEFT | KEY_4 => dir = 6,
            ffi::CURSOR_RIGHT | KEY_6 => dir = 2,
            KEY_7 => dir = 7,
            KEY_1 => dir = 5,
            KEY_9 => dir = 1,
            KEY_3 => dir = 3,
            ffi::CURSOR_SELECT | ffi::CURSOR_SELECT2 => {
                if let Some(hint) = state.next_hint() {
                    dir = hint;
                }
            }
            _ => {}
        }

        if dir < 0 {
            return Move::Unused;
        }

        // Reject the move if we can't make it at all due to a wall being
        // in the way.
        if state.at(state.px + dx(dir), state.py + dy(dir)) == WALL {
            return Move::NoEffect;
        }

        // Reject the move if we're dead!
        if state.dead {
            return Move::NoEffect;
        }

        // Otherwise, we can make the move. All we need to specify is the
        // direction.
        ui.just_made_move = true;
        Move::Make(format!("{dir}"))
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (state.w, state.h);

        if mv.first() == Some(&b'S') {
            // A solution must be non-empty.
            if mv.len() == 1 {
                return None;
            }
            // This is a solve move, so we don't actually _change_ the grid
            // but merely set up a stored solution path.
            let mut ret = state.clone();
            ret.install_new_solution(mv);
            return Some(ret);
        }

        let dir = atoi(mv);
        if !(0..DIRECTIONS).contains(&dir) {
            return None;
        }
        if state.dead {
            return None;
        }
        if state.at(state.px + dx(dir), state.py + dy(dir)) == WALL {
            return None; // wall in the way!
        }

        // Now make the move.
        let mut ret = state.clone();
        ret.distance_moved = 0;
        loop {
            ret.px += dx(dir);
            ret.py += dy(dir);
            ret.distance_moved += 1;
            let pos = (ret.py * w + ret.px) as usize;

            if ret.grid[pos] == GEM {
                ret.grid[pos] = BLANK;
                ret.gems -= 1;
            }
            if ret.grid[pos] == MINE {
                ret.dead = true;
                break;
            }
            if ret.grid[pos] == STOP || at(w, h, &ret.grid, ret.px + dx(dir), ret.py + dy(dir)) == WALL {
                break;
            }
        }

        if let Some(soln) = ret.soln.clone() {
            if ret.dead || ret.gems == 0 {
                ret.discard_solution();
            } else if soln[ret.solnpos] as i32 == dir && ret.solnpos + 1 < soln.len() {
                ret.solnpos += 1;
            } else {
                // The player left the route (or finished it with gems
                // still to get), so work out a new one from here.
                match solve_state(&ret) {
                    Ok(soln) => ret.install_new_solution(soln.as_bytes()),
                    Err(_) => ret.discard_solution(),
                }
            }
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 4;
        (2 * border + 1 + params.w * tilesize, 2 * border + 1 + params.h * tilesize)
    }

    fn set_size(dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
        assert!(ds.player_background.is_none()); // set_size is never called twice
        assert!(!ds.player_bg_saved);
        ds.player_background = Some(dr.blitter_new(tilesize, tilesize));
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND, COL_HIGHLIGHT, COL_LOWLIGHT);
        for (colour, rgb) in [
            (COL_OUTLINE, [0.0, 0.0, 0.0]),
            (COL_PLAYER, [0.0, 1.0, 0.0]),
            (COL_DEAD_PLAYER, [1.0, 0.3, 0.0]),
            (COL_MINE, [0.0, 0.0, 0.0]),
            (COL_GEM, [0.6, 1.0, 1.0]),
            (COL_HINT, [1.0, 1.0, 0.0]),
        ] {
            ret[colour * 3..colour * 3 + 3].copy_from_slice(&rgb);
        }
        for i in 0..3 {
            ret[COL_WALL * 3 + i] =
                (3.0 * ret[COL_BACKGROUND * 3 + i] + 1.0 * ret[COL_HIGHLIGHT * 3 + i]) / 4.0;
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            tilesize: 0,
            started: false,
            grid: vec![UNDRAWN; (state.w * state.h) as usize],
            // We can't allocate the blitter rectangle for the player
            // background until we know what size to make it.
            player_background: None,
            player_bg_saved: false,
            pbgx: -1,
            pbgy: -1,
        }
    }

    fn free_drawstate(dr: &mut Drawing, ds: DrawState) {
        if let Some(bl) = ds.player_background {
            dr.blitter_free(bl);
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        oldstate: Option<&State>,
        state: &State,
        dir: i32,
        ui: &Ui,
        animtime: f32,
        flashtime: f32,
    ) {
        let (w, h) = (state.w, state.h);
        let ts = ds.tilesize;

        let flashtype = if flashtime != 0.0 && (flashtime * 3.0 / FLASH_LENGTH) as i32 % 2 == 0 {
            ui.flashtype
        } else {
            0
        };

        // Erase the player sprite.
        if ds.player_bg_saved {
            let bl = ds.player_background.as_ref().expect("player background");
            dr.blitter_load(bl, ds.pbgx, ds.pbgy);
            dr.update(ds.pbgx, ds.pbgy, ts, ts);
            ds.player_bg_saved = false;
        }

        // Initialise a fresh drawstate.
        if !ds.started {
            // Draw the grid lines.
            for y in 0..=h {
                dr.line(ds.coord(0), ds.coord(y), ds.coord(w), ds.coord(y), COL_LOWLIGHT as i32);
            }
            for x in 0..=w {
                dr.line(ds.coord(x), ds.coord(0), ds.coord(x), ds.coord(h), COL_LOWLIGHT as i32);
            }
            ds.started = true;
        }

        // If we're in the process of animating a move, let's start by
        // working out how far the player has moved from their _older_
        // state.
        let (ap, player_dist) = match oldstate {
            Some(old) => {
                let ap = animtime / ui.anim_length;
                let moved = if dir > 0 { state } else { old }.distance_moved;
                (ap, (ap * moved as f32) as i32)
            }
            None => (0.0, 0),
        };

        // Draw the grid contents.
        //
        // We count the gems as we go round this loop, for the purposes of
        // the status bar. Of course we have a gems counter in the game
        // state already, but if we do the counting in this loop then it
        // tracks gems being picked up in a sliding move, and updates one
        // by one.
        let mut gems = 0;
        for y in 0..h {
            for x in 0..w {
                let pos = (y * w + x) as usize;
                let mut v = state.grid[pos];

                // Special case: if the player is in the process of moving
                // over a gem, we draw the gem iff they haven't gone past
                // it yet.
                if let Some(old) = oldstate {
                    if old.grid[pos] != state.grid[pos] {
                        let dist = (x - old.px).abs().max((y - old.py).abs());
                        if player_dist < dist {
                            v = old.grid[pos];
                        }
                    }
                }

                // Special case: erase the mine the dead player is sitting
                // on. Only at the end of the move.
                if v == MINE && oldstate.is_none() && state.dead && x == state.px && y == state.py {
                    v = BLANK;
                }

                if v == GEM {
                    gems += 1;
                }

                let v = (v as i32 | flashtype) as u16;
                if ds.grid[pos] != v {
                    draw_tile(dr, ds, x, y, v as i32);
                    ds.grid[pos] = v;
                }
            }
        }

        // Gem counter in the status bar. We replace it with "COMPLETED!"
        // when it reaches zero ... or rather, when the _current state_'s
        // gem counter is zero. (Thus, "Gems: 0" is shown between the
        // collection of the last gem and the completion of the move
        // animation that did it.)
        let mut status = String::new();
        if state.dead && oldstate.is_none_or(|old| old.dead) {
            status.push_str("DEAD!");
        } else if state.gems != 0 || oldstate.is_some_and(|old| old.gems != 0) {
            if state.cheated {
                status.push_str("Auto-solver used. ");
            }
            let _ = write!(status, "Gems: {gems}");
        } else if state.cheated {
            status.push_str("Auto-solved.");
        } else {
            status.push_str("COMPLETED!");
        }
        dr.inertia_follow(state.cheated && state.next_hint().is_some());
        // We subtract one from the visible death counter if we're still
        // animating the move at the end of which the death took place.
        let mut deaths = ui.deaths;
        if oldstate.is_some() && ui.just_died {
            assert!(deaths > 0);
            deaths -= 1;
        }
        if deaths != 0 {
            let _ = write!(status, "   Deaths: {deaths}");
        }
        dr.status_bar(&status);

        // Draw the player sprite.
        assert!(!ds.player_bg_saved);
        let (nx, ny) = (ds.coord(state.px), ds.coord(state.py));
        let (ox, oy) = oldstate.map_or((nx, ny), |old| (ds.coord(old.px), ds.coord(old.py)));
        ds.pbgx = (ox as f32 + ap * (nx - ox) as f32) as i32;
        ds.pbgy = (oy as f32 + ap * (ny - oy) as f32) as i32;
        let bl = ds.player_background.as_ref().expect("player background");
        dr.blitter_save(bl, ds.pbgx, ds.pbgy);
        let hint = if oldstate.is_none() { state.next_hint().unwrap_or(-1) } else { -1 };
        draw_player(dr, ds, ds.pbgx, ds.pbgy, state.dead && oldstate.is_none(), hint);
        ds.player_bg_saved = true;
    }

    fn anim_length(old: &State, new: &State, dir: i32, ui: &mut Ui) -> f32 {
        let dist = if dir > 0 { new.distance_moved } else { old.distance_moved };
        ui.anim_length = (unsafe { sys::sqrt(dist as f64) } * BASE_ANIM_LENGTH as f64) as f32;
        ui.anim_length
    }

    fn flash_length(old: &State, new: &State, _dir: i32, ui: &mut Ui) -> f32 {
        if !old.dead && new.dead {
            ui.flashtype = FLASH_DEAD;
            FLASH_LENGTH
        } else if old.gems != 0 && new.gems == 0 {
            ui.flashtype = FLASH_WIN;
            FLASH_LENGTH
        } else {
            0.0
        }
    }

    fn cursor_location(
        _ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        Some((ds.pbgx, ds.pbgy, ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        // We never report the game as lost, on the grounds that if the
        // player has died they're quite likely to want to undo and carry
        // on. But a dead player has not won either.
        (!state.dead && state.gems == 0) as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::phrase;
    const WAYS: [(&str, i32); 8] = [
        ("up", ffi::CURSOR_UP),
        ("up and right", ffi::MOD_NUM_KEYPAD | b'9' as i32),
        ("right", ffi::CURSOR_RIGHT),
        ("down and right", ffi::MOD_NUM_KEYPAD | b'3' as i32),
        ("down", ffi::CURSOR_DOWN),
        ("down and left", ffi::MOD_NUM_KEYPAD | b'1' as i32),
        ("left", ffi::CURSOR_LEFT),
        ("up and left", ffi::MOD_NUM_KEYPAD | b'7' as i32),
    ];
    let (w, h) = (state.w, state.h);
    let ts = ds.tilesize;
    board.grid(h, w);
    for y in 0..h {
        for x in 0..w {
            let here = x == state.px && y == state.py;
            let text = phrase(&[
                match state.grid[(y * w + x) as usize] {
                    GEM => "gem",
                    MINE => "mine",
                    STOP => "stop",
                    WALL => "wall",
                    _ => "empty",
                },
                &if !here {
                    String::new()
                } else if state.dead {
                    String::from("the ball is here, blown up")
                } else {
                    format!("the ball is here, {} gems left", state.gems)
                },
            ]);
            let item = board.square(y, x, (ds.coord(x), ds.coord(y)), ts, text);
            if !here || state.dead {
                continue;
            }
            // Each way the ball can go, with where it would come to rest.
            for (dir, (way, key)) in WAYS.iter().enumerate() {
                if state.at(x + dx(dir as i32), y + dy(dir as i32)) == WALL {
                    continue;
                }
                let Some(after) = <Inertia as Game>::execute_move(state, format!("{dir}").as_bytes()) else {
                    continue;
                };
                let end = if after.dead {
                    String::from("into a mine")
                } else {
                    let gems = state.gems - after.gems;
                    format!(
                        "to row {} column {}{}",
                        after.py + 1,
                        after.px + 1,
                        match gems {
                            0 => String::new(),
                            1 => String::from(", taking 1 gem"),
                            n => format!(", taking {n} gems"),
                        }
                    )
                };
                item.key(format!("Go {way}, {end}"), *key);
            }
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Inertia", State, DrawState, Ui, describe);

crate::export_game!(inertia, Inertia);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_inertia: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_inertia) }
    }

    /// A game from rows of description characters.
    fn game(rows: &[&str]) -> State {
        let p = Params { w: rows[0].len() as i32, h: rows.len() as i32 };
        let desc = rows.concat();
        assert_eq!(Inertia::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Inertia::new_game(&p, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        Inertia::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn generate(w: i32, h: i32, seed: &str) -> (Params, String) {
        let p = Params { w, h };
        assert_eq!(Inertia::validate_params(&p, true), None);
        let mut rs = RandomState::new(seed.as_bytes());
        let desc = Inertia::new_desc(&p, &mut rs, false).desc;
        assert_eq!(Inertia::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        (p, desc)
    }

    /// The middle of a square in the 32 pixel layout.
    fn px(square: i32) -> i32 {
        8 + 32 * square + 16
    }

    fn keypad(digit: u8) -> i32 {
        ffi::MOD_NUM_KEYPAD | digit as i32
    }

    #[test]
    fn matches_c_on_presets() {
        for (p, seeds) in [(None, 8), (Some("15x12"), 4), (Some("20x16"), 4)] {
            for seed in 0..seeds {
                compare(c(), &inertia, p, &format!("seed{seed}"), seed, 200, "");
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes() {
        for p in ["2x3", "3x2", "2x10", "10x2", "3x3", "7", "5x9", "4x4", "9x4"] {
            for seed in 0..6 {
                compare(c(), &inertia, Some(p), &format!("odd{seed}"), seed, 150, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (p, steps) in [("40x30", 40), ("60x60", 16), ("100x100", 6), ("5x80", 20)] {
            compare(c(), &inertia, Some(p), "big", 1, steps, "");
        }
    }

    #[test]
    fn matches_c_with_the_keypad_and_the_solver() {
        // All eight directions from the keypad, with the solver asked for
        // now and then, its hints followed for a while, and undo after
        // most deaths.
        for (p, seed) in [("10x8", 0u64), ("10x8", 1), ("12x12", 2), ("6x5", 3), ("16x10", 4), ("8x8", 5)] {
            let name = format!("pad{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), &name);
                let mut rng = seed.wrapping_mul(0x9e3779b97f4a7c15) | 1;
                let mut next = |limit: u64| {
                    rng ^= rng << 13;
                    rng ^= rng >> 7;
                    rng ^= rng << 17;
                    rng % limit
                };
                for _ in 0..250 {
                    match next(20) {
                        0 => s.solve(),
                        1..=5 => s.key(0, 0, ffi::CURSOR_SELECT),
                        6 => s.key(0, 0, b'u' as i32),
                        _ => s.key(0, 0, keypad(b"12346789"[next(8) as usize])),
                    }
                    if s.transcript().ends_with("DEAD!\n") && next(4) != 0 {
                        s.key(0, 0, b'u' as i32);
                    }
                }
                s.transcript()
            };
            assert_same(&format!("{p} {name}"), &run(c()), &run(&inertia));
        }
    }

    #[test]
    fn matches_c_when_following_the_solver_to_the_end() {
        let mut finished = 0;
        for (p, seeds) in [("10x8", 6), ("15x12", 3), ("20x16", 2), ("5x4", 6), ("30x30", 1)] {
            for seed in 0..seeds {
                let seed = format!("follow{seed}");
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(p), &seed);
                    s.solve();
                    for _ in 0..600 {
                        if s.status() != 0 {
                            break;
                        }
                        s.key(0, 0, ffi::CURSOR_SELECT);
                    }
                    // Play on after the end.
                    s.key(0, 0, ffi::CURSOR_SELECT);
                    s.key(0, 0, ffi::CURSOR_UP);
                    s.key(0, 0, b'u' as i32);
                    (s.status(), s.transcript())
                };
                let (c_status, c_log) = run(c());
                let (r_status, r_log) = run(&inertia);
                assert_same(&format!("{p} {seed}"), &c_log, &r_log);
                assert_eq!(c_status, r_status);
                finished += (r_log.contains("Auto-solved.")) as i32;
            }
        }
        assert!(finished >= 15, "the solver's route nearly always works: {finished} of 18");
    }

    #[test]
    fn the_quicker_route_finder_gives_the_c_routes_on_big_boards() {
        // The searches inside the solver are organised differently from
        // the C's, so compare its answers where they do the most work:
        // large boards, at the start and from wherever a few moves lead.
        for (p, seed) in [("60x60", "a"), ("45x70", "b"), ("100x30", "c")] {
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), seed);
                s.solve();
                for round in 0..4 {
                    for key in b"9632147896".iter().skip(round) {
                        s.key(0, 0, keypad(*key));
                        if s.transcript().ends_with("DEAD!\n") {
                            s.key(0, 0, b'u' as i32);
                        }
                    }
                    s.solve();
                    for _ in 0..25 {
                        s.key(0, 0, ffi::CURSOR_SELECT);
                    }
                }
                s.transcript()
            };
            assert_same(&format!("{p} {seed}"), &run(c()), &run(&inertia));
        }
    }

    #[test]
    fn matches_c_on_clicks_all_round_the_board() {
        for seed in 0..4 {
            let seed = format!("click{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some("9x9"), &seed);
                for round in 0..3 {
                    for y in -1..10 {
                        for x in -1..10 {
                            if (x * 7 + y * 3 + round) % 5 != 0 {
                                continue;
                            }
                            s.key(px(x) + round * 9 - 9, px(y) - round * 9 + 9, ffi::LEFT_BUTTON);
                            s.key(px(x), px(y), ffi::LEFT_RELEASE);
                            if (x + y) % 3 == 0 {
                                s.key(0, 0, b'u' as i32);
                            }
                        }
                    }
                }
                s.transcript()
            };
            assert_same(&seed, &run(c()), &run(&inertia));
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for p in ["1x9", "9x1", "2x2", "0x0", "-4x-4", "70000x70000", "1", "x", "5x"] {
            let a = Session::new(c(), Some(p), "s");
            let b = Session::new(&inertia, Some(p), "s");
            assert_same(p, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h) in [("7", 7, 7), ("7x9", 7, 9), ("12x3junk", 12, 3), ("4x", 4, 0)] {
            let mut p = Inertia::default_params();
            Inertia::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, Params { w, h }, "{text}");
            assert_eq!(Inertia::encode_params(&p, true), format!("{w}x{h}"));
            assert_eq!(Inertia::encode_params(&p, false), format!("{w}x{h}"));
        }
        let presets: Vec<String> = (0..).map_while(Inertia::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(presets, ["10x8", "15x12", "20x16"]);
        assert_eq!(Inertia::default_params(), Params { w: 10, h: 8 });
    }

    #[test]
    fn validate_params_reports_each_kind_of_error() {
        let check = |w, h| Inertia::validate_params(&Params { w, h }, true).map(|e| e.to_str().unwrap());
        assert_eq!(check(2, 3), None);
        assert_eq!(check(3, 2), None);
        assert_eq!(check(1, 20), Some("Width and height must both be at least two"));
        assert_eq!(check(20, 1), Some("Width and height must both be at least two"));
        assert_eq!(check(2, 2), Some("Grid area must be at least six squares"));
        assert_eq!(check(70000, 70000), Some("Width times height must not be unreasonably large"));
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = Params { w: 3, h: 2 };
        let check = |desc: &str| Inertia::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("Sbgwms"), None);
        assert_eq!(check("Sbgwm"), Some("Not enough data to fill grid"));
        assert_eq!(check("Sbgwmsb"), Some("Too much data to fit in grid"));
        assert_eq!(check("SbgwmG"), Some("Unrecognised character in game description"));
        assert_eq!(check("Sbgwm "), Some("Unrecognised character in game description"));
        assert_eq!(check("bbgwms"), Some("No starting square specified"));
        assert_eq!(check("SbgwmS"), Some("More than one starting square specified"));
        assert_eq!(check("Sbbwms"), Some("No gems specified"));
    }

    #[test]
    fn directions_go_clockwise_from_up() {
        let steps: Vec<(i32, i32)> = (0..DIRECTIONS).map(|d| (dx(d), dy(d))).collect();
        assert_eq!(steps, [(0, -1), (1, -1), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1)]);
        // The functions are periodic, which the death splat relies on.
        assert_eq!((dx(8), dy(8)), (dx(0), dy(0)));
    }

    #[test]
    fn the_start_becomes_a_stop_and_gems_are_counted() {
        let state = game(&["bgbm", "wSgs"]);
        assert_eq!((state.px, state.py), (1, 1));
        assert_eq!(state.grid, b"bgbmwsgs");
        assert_eq!(state.gems, 2);
        assert!(!state.dead && !state.cheated && state.soln.is_none());
        assert_eq!(Inertia::status(&state), 0);
    }

    #[test]
    fn the_ball_slides_until_something_stops_it() {
        // Through a gem to a stop.
        let state = game(&["Sbgbsb", "wwwwww"]);
        let after = play(&state, "2");
        assert_eq!((after.px, after.py, after.distance_moved), (4, 0, 4));
        assert_eq!(after.gems, 0);
        assert_eq!(after.grid[2], BLANK, "the gem is gone");
        assert_eq!(Inertia::status(&after), 1);
        assert_eq!(state.gems, 1, "the state moved from is untouched");

        // Up against a wall, and then no further.
        let state = game(&["Sbbwbg", "wwwwww"]);
        let after = play(&state, "2");
        assert_eq!((after.px, after.distance_moved), (2, 2));
        assert!(Inertia::execute_move(&after, b"2").is_none());
        // And back to the edge of the grid, which is a wall too.
        let back = play(&after, "6");
        assert_eq!((back.px, back.distance_moved), (0, 2));
        assert!(Inertia::execute_move(&back, b"6").is_none());
        assert!(Inertia::execute_move(&back, b"0").is_none());

        // Diagonally, collecting on the way.
        let state = game(&["Sbbb", "bgbb", "bbgb", "bbbb"]);
        let after = play(&state, "3");
        assert_eq!((after.px, after.py, after.distance_moved, after.gems), (3, 3, 3, 0));
    }

    #[test]
    fn a_mine_kills_and_only_undo_helps() {
        let state = game(&["Sbmbg", "bbbbb"]);
        let dead = play(&state, "2");
        assert!(dead.dead);
        assert_eq!((dead.px, dead.distance_moved), (2, 2));
        assert_eq!(dead.grid[2], MINE, "the mine stays in the grid");
        assert_eq!(Inertia::status(&dead), 0);
        for mv in ["2", "4", "6"] {
            assert!(Inertia::execute_move(&dead, mv.as_bytes()).is_none(), "{mv}");
        }
        let mut ui = Inertia::new_ui(Some(&state));
        assert!(matches!(
            Inertia::interpret_move(&dead, &mut ui, None, 0, 0, ffi::CURSOR_DOWN),
            Move::NoEffect
        ));
        assert!(!ui.just_made_move);

        // Collecting the last gem and dying in the same move is not a win.
        let state = game(&["Sbgbm", "bbbbb"]);
        let dead = play(&state, "2");
        assert!(dead.dead && dead.gems == 0);
        assert_eq!(Inertia::status(&dead), 0);
    }

    #[test]
    fn copies_of_a_state_are_never_dead() {
        // This is what the C's dup_game does, and the display relies on
        // it: the midend animates from a copy of the previous state.
        let dead = play(&game(&["Sbmbg", "bbbbb"]), "2");
        assert!(dead.dead);
        let copy = dead.clone();
        assert!(!copy.dead);
        assert_eq!((copy.px, copy.py, copy.gems), (dead.px, dead.py, dead.gems));
        // So asking the solver about a dead position revives the ball.
        let revived = play(&dead, "S6");
        assert!(!revived.dead && revived.cheated);
    }

    #[test]
    fn odd_moves_are_refused() {
        let state = game(&["Sbbbg", "bbbbb"]);
        for mv in ["8", "-1", "S", "99", "0", "6", "7"] {
            assert!(Inertia::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // atoi's reading: an empty or non-numeric move is direction 0,
        // which here runs into the top wall.
        assert!(Inertia::execute_move(&state, b"").is_none());
        assert!(Inertia::execute_move(&state, b"x").is_none());
        let lower = play(&state, "4");
        assert_eq!(play(&lower, "").py, 0, "direction 0 where there is room");
        assert_eq!(play(&lower, " 2x").px, 4);
    }

    #[test]
    fn text_format_draws_the_board() {
        let state = game(&["Sgm", "wbs"]);
        let expected = "\
+---+---+---+
|(@)| o | M |
+---+---+---+
|XXX|   |( )|
+---+---+---+
";
        assert_eq!(Inertia::text_format(&state), expected);
        // The ball on a stop shows between the brackets; the start square
        // is a stop.
        let moved = play(&state, "2");
        assert!(moved.dead);
        let text = Inertia::text_format(&moved);
        assert_eq!(text.lines().nth(1), Some("|( )|   |:-(|"));
        assert_eq!(text.len(), expected.len());
    }

    #[test]
    fn generated_grids_have_a_fifth_of_each_thing() {
        for (w, h, seed) in [(10, 8, "a"), (3, 2, "b"), (2, 3, "c"), (7, 7, "d"), (20, 16, "e"), (33, 5, "f")]
        {
            let (p, desc) = generate(w, h, seed);
            let count = |c: u8| desc.bytes().filter(|&d| d == c).count();
            let fifth = (w * h / 5) as usize;
            assert_eq!(count(WALL), fifth, "{desc}");
            assert_eq!(count(MINE), fifth, "{desc}");
            assert_eq!(count(STOP), fifth, "{desc}");
            assert_eq!(count(GEM), fifth, "{desc}");
            assert_eq!(count(START), 1, "{desc}");
            assert_eq!(count(POSSGEM), 0, "{desc}");
            assert_eq!(desc.len(), (w * h) as usize);
            let state = Inertia::new_game(&p, desc.as_bytes());
            assert_eq!(state.gems as usize, fifth);
        }
    }

    /// Follows the solver's hints to the end, optionally straying once.
    /// Returns the final state and how many moves it took.
    fn follow_hints(start: &State, stray_at: Option<usize>) -> (State, usize) {
        let mut state = play(start, &Inertia::solve(start, start, None).expect("solvable"));
        let mut moves = 0;
        while let Some(hint) = state.next_hint() {
            let mut dir = hint;
            if stray_at == Some(moves) {
                // Any other move that is possible and does not kill.
                if let Some(other) = (0..DIRECTIONS).find(|&d| {
                    d != hint
                        && Inertia::execute_move(&state, format!("{d}").as_bytes())
                            .is_some_and(|s| !s.dead && s.gems > 0 && s.soln.is_some())
                }) {
                    dir = other;
                }
            }
            state = play(&state, &format!("{dir}"));
            assert!(!state.dead, "the solver never walks into a mine");
            moves += 1;
            assert!(moves < 5000, "the route goes on for ever");
        }
        (state, moves)
    }

    #[test]
    fn every_generated_game_can_be_finished_by_following_the_solver() {
        let mut total = 0;
        for (w, h, seeds) in [(10, 8, 12), (3, 2, 8), (2, 5, 8), (15, 12, 4), (20, 16, 2), (40, 40, 1)] {
            for seed in 0..seeds {
                let (p, desc) = generate(w, h, &format!("route{seed}"));
                let start = Inertia::new_game(&p, desc.as_bytes());
                let (end, moves) = follow_hints(&start, None);
                assert_eq!(end.gems, 0, "{w}x{h} {desc}");
                assert!(end.cheated && end.soln.is_none());
                assert_eq!(Inertia::status(&end), 1);
                total += moves;
            }
        }
        assert!(total > 300);
    }

    #[test]
    fn straying_from_the_route_gets_a_new_one() {
        let mut strayed = 0;
        for seed in 0..10 {
            let (p, desc) = generate(10, 8, &format!("stray{seed}"));
            let start = Inertia::new_game(&p, desc.as_bytes());
            let (_, direct) = follow_hints(&start, None);
            for at in [0, 2, 5] {
                if at >= direct {
                    continue;
                }
                let (end, _) = follow_hints(&start, Some(at));
                assert_eq!(end.gems, 0, "{desc} straying at {at}");
                strayed += 1;
            }
        }
        assert!(strayed > 20);
    }

    #[test]
    fn the_route_is_followed_or_dropped() {
        // Gems to the right and below; stops everywhere it matters.
        let state = game(&["Sbgs", "bbbb", "gbbb", "sbbb"]);
        let solved = play(&state, &Inertia::solve(&state, &state, None).unwrap());
        assert!(solved.cheated);
        assert_eq!(solved.grid, state.grid, "asking the solver moves nothing");
        let route = solved.soln.clone().unwrap();
        assert!(route.len() >= 2);
        // The right move advances along the same route.
        let on = play(&solved, &format!("{}", route[0]));
        assert_eq!(on.solnpos, 1);
        assert!(Rc::ptr_eq(on.soln.as_ref().unwrap(), &route));
        // Dying drops it.
        let state = game(&["Sbgs", "bbbb", "gbbb", "mbbb"]);
        let solved = play(&state, "S24");
        let dead = play(&solved, "4");
        assert!(dead.dead && dead.soln.is_none() && dead.solnpos == 0);
        assert!(dead.cheated, "having asked is remembered");
        // A made-up route that turns out wrong is replaced by a real one.
        let state = game(&["Sbgs", "bbbb", "gbbb", "sbbb"]);
        let fooled = play(&play(&state, "S4444"), "2");
        assert_eq!(fooled.gems, 1);
        assert_eq!(fooled.solnpos, 0);
        let (end, _) = (play(&fooled, &format!("{}", fooled.next_hint().unwrap())), 0);
        assert!(end.gems == 0 || end.next_hint().is_some());
    }

    #[test]
    fn the_solver_says_when_it_cannot_help() {
        let message = |state: &State| Inertia::solve(state, state, None).map_err(|e| e.to_str().unwrap());
        // A gem behind a wall.
        let walled = game(&["Sbwg", "bbwb"]);
        assert_eq!(message(&walled), Err("Unable to find a solution from this starting point"));
        // A gem that can only be passed on the way into a mine.
        let trap = game(&["Sbgm", "wwww"]);
        assert_eq!(message(&trap), Err("Unable to find a solution from this starting point"));
        // Nothing left to collect.
        let done = play(&game(&["Sbgs", "wwww"]), "2");
        assert_eq!(message(&done), Err("Game is already solved"));
        // The simplest case. The route is a round trip, because the solver
        // builds a closed tour; the game ends before the way back is used.
        assert_eq!(message(&game(&["Sbgs", "wwww"])), Ok(String::from("S26")));
        assert_eq!(message(&game(&["Sbgb", "wwww"])), Ok(String::from("S26")));
        // Boxed in completely, with a gem elsewhere.
        let boxed = game(&["Swg", "wwb"]);
        assert_eq!(message(&boxed), Err("Unable to find a solution from this starting point"));
    }

    #[test]
    fn clicks_choose_the_nearest_of_eight_directions() {
        let state = game(&["bbbbb", "bbbbb", "bbSbb", "bbbbb", "bbbbg"]);
        let ds = DrawState {
            tilesize: 32,
            started: false,
            grid: Vec::new(),
            player_background: None,
            player_bg_saved: false,
            pbgx: 0,
            pbgy: 0,
        };
        let click = |x: i32, y: i32| {
            let mut ui = Inertia::new_ui(Some(&state));
            match Inertia::interpret_move(&state, &mut ui, Some(&ds), px(x), px(y), ffi::LEFT_BUTTON) {
                Move::Make(mv) => {
                    assert!(ui.just_made_move);
                    mv
                }
                Move::Unused => String::from("unused"),
                _ => String::from("other"),
            }
        };
        let rows: Vec<String> =
            (0..5).map(|y| (0..5).map(|x| click(x, y)).collect::<Vec<_>>().join(" ")).collect();
        assert_eq!(
            rows,
            ["7 7 0 1 1", "7 7 0 1 1", "6 6 unused 2 2", "5 5 4 3 3", "5 5 4 3 3"],
            "each square around the ball, by row"
        );
        // Far outside the grid still counts.
        assert_eq!(click(40, 2), "2");
        assert_eq!(click(2, -30), "0");
    }

    #[test]
    fn keys_map_to_directions() {
        let state = game(&["bbb", "bSb", "bbg"]);
        let press = |button: i32| {
            let mut ui = Inertia::new_ui(Some(&state));
            match Inertia::interpret_move(&state, &mut ui, None, 0, 0, button) {
                Move::Make(mv) => mv,
                Move::Unused => String::from("unused"),
                _ => String::from("other"),
            }
        };
        assert_eq!(press(ffi::CURSOR_UP), "0");
        assert_eq!(press(ffi::CURSOR_RIGHT), "2");
        assert_eq!(press(ffi::CURSOR_DOWN), "4");
        assert_eq!(press(ffi::CURSOR_LEFT), "6");
        let pad: Vec<String> = b"89632147".iter().map(|&k| press(keypad(k))).collect();
        assert_eq!(pad, ["0", "1", "2", "3", "4", "5", "6", "7"]);
        assert_eq!(press(keypad(b'5')), "unused");
        assert_eq!(press(b'8' as i32), "unused", "only the keypad's digits count");
        assert_eq!(press(ffi::CURSOR_SELECT), "unused", "no route to follow yet");
        assert_eq!(
            Inertia::current_key_label(&Inertia::new_ui(None), &state, ffi::CURSOR_SELECT).to_bytes(),
            b""
        );

        let solved = play(&state, "S3");
        let mut ui = Inertia::new_ui(Some(&solved));
        assert!(matches!(
            Inertia::interpret_move(&solved, &mut ui, None, 0, 0, ffi::CURSOR_SELECT2),
            Move::Make(mv) if mv == "3"
        ));
        assert_eq!(Inertia::current_key_label(&ui, &solved, ffi::CURSOR_SELECT).to_bytes(), b"Advance");
        assert_eq!(Inertia::current_key_label(&ui, &solved, ffi::CURSOR_UP).to_bytes(), b"");
    }

    #[test]
    fn deaths_are_counted_once_and_saved() {
        let state = game(&["Sbmbg", "bbbbb"]);
        let dead = play(&state, "2");
        let mut ui = Inertia::new_ui(Some(&state));

        // A move the player just made.
        ui.just_made_move = true;
        assert!(!Inertia::changed_state(&mut ui, Some(&state), &dead));
        assert_eq!((ui.deaths, ui.just_died, ui.just_made_move), (1, true, false));
        // Undo, then redo: the same death is not counted again.
        Inertia::changed_state(&mut ui, Some(&dead), &state);
        assert_eq!((ui.deaths, ui.just_died), (1, false));
        Inertia::changed_state(&mut ui, Some(&state), &dead);
        assert_eq!((ui.deaths, ui.just_died), (1, false));

        assert_eq!(Inertia::encode_ui(&ui).as_deref(), Some("D1"));
        let mut restored = Inertia::new_ui(Some(&state));
        Inertia::decode_ui(&mut restored, b"D17", Some(&state));
        assert_eq!(restored.deaths, 17);
        for junk in ["", "D", "17", "Dx", "d5"] {
            Inertia::decode_ui(&mut restored, junk.as_bytes(), Some(&state));
            assert_eq!(restored.deaths, 17, "{junk:?} is ignored");
        }
        Inertia::decode_ui(&mut restored, b"D-3 trailing", Some(&state));
        assert_eq!(restored.deaths, -3, "as sscanf reads it");
    }

    #[test]
    fn winning_is_reported_once_and_not_to_cheats() {
        let state = game(&["Sbgbs", "bbbbb"]);
        let won = play(&state, "2");
        let mut ui = Inertia::new_ui(Some(&state));
        assert!(Inertia::changed_state(&mut ui, Some(&state), &won));
        assert!(!Inertia::changed_state(&mut ui, Some(&won), &play(&won, "6")), "already finished");
        assert!(!Inertia::changed_state(&mut ui, None, &won));
        let cheat = play(&play(&state, "S2"), "2");
        assert_eq!(cheat.gems, 0);
        assert!(!Inertia::changed_state(&mut ui, Some(&state), &cheat));
        assert_eq!(Inertia::status(&cheat), 1);
    }

    #[test]
    fn animation_and_flashes() {
        let state = game(&["Sbbbgbbbbs", "bmbbbbbbbb"]);
        let mut ui = Inertia::new_ui(Some(&state));
        let far = play(&state, "2");
        assert_eq!(far.distance_moved, 9);
        // The time grows with the square root of the distance.
        let forwards = Inertia::anim_length(&state, &far, 1, &mut ui);
        assert!((forwards - 0.3).abs() < 1e-6);
        assert_eq!(ui.anim_length, forwards);
        // Undoing uses the distance of the move being undone.
        assert_eq!(Inertia::anim_length(&far, &state, -1, &mut ui), forwards);
        assert_eq!(Inertia::anim_length(&state, &far, -1, &mut ui), 0.0);

        assert_eq!(Inertia::flash_length(&state, &far, 1, &mut ui), FLASH_LENGTH);
        assert_eq!(ui.flashtype, FLASH_WIN);
        let dead = play(&state, "3");
        assert!(dead.dead);
        assert_eq!(Inertia::flash_length(&state, &dead, 1, &mut ui), FLASH_LENGTH);
        assert_eq!(ui.flashtype, FLASH_DEAD);
        assert_eq!(Inertia::flash_length(&far, &play(&far, "6"), 1, &mut ui), 0.0);
    }

    #[test]
    fn gem_candidates_are_squares_the_ball_can_get_back_from() {
        // The ball can run along the top row to the stop and back. The
        // square between the stop and the mine can be entered, but the
        // only way on from it is into the mine, so a gem there would be a
        // trap; and the square beyond the mine cannot be reached at all.
        let mut grid = b"Sbbsbmb".to_vec();
        grid.extend_from_slice(b"wwwwwww");
        let found = find_gem_candidates(7, 2, &mut grid);
        assert_eq!(&grid[..7], b"SGGsbmb");
        assert_eq!(found, 2);
    }
}
