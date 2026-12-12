//! Untangle: drag the points of a planar graph about until no two of its
//! edges cross.
//!
//! Ported from `untangle.c` in Simon Tatham's Portable Puzzle Collection.
//! (The graph editor that file can also be built as is not ported.)

use crate::ffi;
use crate::game::{ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits};
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const CIRCLE_RADIUS: i32 = 6;
/// How near a point a touch must be to pick it up. This is the Android
/// value; desktop builds of the C use a fifth of it.
const DRAG_THRESHOLD: i64 = CIRCLE_RADIUS as i64 * 10;
const PREFERRED_TILESIZE: i32 = 64;

const FLASH_TIME: f32 = 0.30;
const ANIM_TIME: f32 = 0.13;
const SOLVEANIM_TIME: f32 = 0.50;

const COL_SYSBACKGROUND: i32 = 0;
const COL_BACKGROUND: i32 = 1;
const COL_LINE: i32 = 2;
const COL_CROSSEDLINE: i32 = 3;
const COL_OUTLINE: i32 = 4;
const COL_POINT: i32 = 5;
const COL_DRAGPOINT: i32 = 6;
const COL_CURSORPOINT: i32 = 7;
const COL_NEIGHBOUR: i32 = 8;
const COL_FLASH1: i32 = 9;
const COL_FLASH2: i32 = 10;
const NCOLOURS: usize = 11;

/// Points per unit of area in the generator's grid.
const POINTDENSITY: i32 = 3;
const MAXDEGREE: i32 = 4;

/// A point with rational coordinates `x/d` and `y/d`.
///
/// Points are stored this way so that the game can be drawn at any size
/// and still be exact about whether two edges cross: a dragged point has
/// the drawing scale as its denominator. The numbers are C `long`s, which
/// are 64 bits wide on every platform the app is built for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Point {
    x: i64,
    y: i64,
    d: i64,
}

/// An edge between two points, lower index first.
type Edge = (i32, i32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    /// Number of points.
    pub n: i32,
}

#[derive(Clone, Debug)]
pub struct State {
    n: i32,
    /// Extent of the coordinate system only.
    w: i32,
    h: i32,
    pts: Vec<Point>,
    /// The edges, in order.
    edges: Rc<Vec<Edge>>,
    /// Which edges are crossed by another.
    crosses: Vec<bool>,
    completed: bool,
    cheated: bool,
    just_solved: bool,
}

pub struct Ui {
    /// Point being dragged; -1 if none. At most one of this and
    /// `cursorpoint` is valid at any time.
    dragpoint: i32,
    /// Point being highlighted but not dragged by the cursor; -1 if none.
    cursorpoint: i32,
    /// Where the dragged point has been dragged to so far.
    newpoint: Point,
    /// Reset in `changed_state`.
    just_dragged: bool,
    /// Set in `changed_state`.
    just_moved: bool,
    anim_length: f32,
    snap_to_grid: bool,
    show_crossed_edges: bool,
    vertex_numbers: bool,
}

pub struct DrawState {
    tilesize: i64,
    bg: i32,
    dragpoint: i32,
    cursorpoint: i32,
    x: Vec<i64>,
    y: Vec<i64>,
}

fn sign(v: i64) -> i32 {
    v.signum() as i32
}

/// `a * b + p * q` in 64 bits.
fn dotprod64(a: i64, b: i64, p: i64, q: i64) -> i64 {
    a.wrapping_mul(b).wrapping_add(p.wrapping_mul(q))
}

/// Determines whether the line segments between `a1` and `a2`, and
/// between `b1` and `b2`, intersect. Endpoints count: two segments that
/// only touch do cross.
fn cross(a1: Point, a2: Point, b1: Point, b2: Point) -> bool {
    // The condition for crossing is that b1 and b2 are on opposite sides
    // of the line a1-a2, and vice versa. We determine this by taking the
    // dot product of b1-a1 with a vector perpendicular to a2-a1, and
    // similarly with b2-a1, and seeing if they have different signs.

    // Construct the vector b1-a1. We don't have to worry too much about
    // the denominator, because we're only going to check the sign of this
    // vector; we just need to get the numerator right.
    let mut b1x = b1.x * a1.d - a1.x * b1.d;
    let mut b1y = b1.y * a1.d - a1.y * b1.d;
    // Now construct b2-a1, and a vector perpendicular to a2-a1, in the
    // same way.
    let mut b2x = b2.x * a1.d - a1.x * b2.d;
    let mut b2y = b2.y * a1.d - a1.y * b2.d;
    let mut px = a1.y * a2.d - a2.y * a1.d;
    let mut py = a2.x * a1.d - a1.x * a2.d;
    // Take the dot products.
    let mut d1 = dotprod64(b1x, px, b1y, py);
    let mut d2 = dotprod64(b2x, px, b2y, py);
    // If they have the same non-zero sign, the lines do not cross.
    if (sign(d1) > 0 && sign(d2) > 0) || (sign(d1) < 0 && sign(d2) < 0) {
        return false;
    }

    // If the dot products are both exactly zero, then the two line
    // segments are collinear. At this point the intersection condition
    // becomes whether or not they overlap within their line.
    if sign(d1) == 0 && sign(d2) == 0 {
        // Construct the vector a2-a1.
        px = a2.x * a1.d - a1.x * a2.d;
        py = a2.y * a1.d - a1.y * a2.d;
        // Determine the dot products of b1-a1 and b2-a1 with this.
        d1 = dotprod64(b1x, px, b1y, py);
        d2 = dotprod64(b2x, px, b2y, py);
        // If they're both strictly negative, the lines do not cross.
        if sign(d1) < 0 && sign(d2) < 0 {
            return false;
        }
        // Otherwise, take the dot product of a2-a1 with itself. If the
        // other two dot products both exceed this, the lines do not
        // cross.
        //
        // The three products are not over the same denominator when the
        // points' denominators differ (d1 is over b1.d*a1.d and d3 over
        // a1.d*a2.d, each times a1.d*a2.d), so they are brought to a
        // common one first. Upstream compares them as they are, and so
        // can call two separate collinear edges crossed.
        let d3 = dotprod64(px, px, py, py);
        if d1.wrapping_mul(a2.d) > d3.wrapping_mul(b1.d) && d2.wrapping_mul(a2.d) > d3.wrapping_mul(b2.d) {
            return false;
        }
    }

    // We've eliminated the only important special case, and we have
    // determined that b1 and b2 are on opposite sides of the line a1-a2.
    // Now do the same thing the other way round and we're done.
    b1x = a1.x * b1.d - b1.x * a1.d;
    b1y = a1.y * b1.d - b1.y * a1.d;
    b2x = a2.x * b1.d - b1.x * a2.d;
    b2y = a2.y * b1.d - b1.y * a2.d;
    px = b1.y * b2.d - b2.y * b1.d;
    py = b2.x * b1.d - b1.x * b2.d;
    d1 = dotprod64(b1x, px, b1y, py);
    d2 = dotprod64(b2x, px, b2y, py);
    if (sign(d1) > 0 && sign(d2) > 0) || (sign(d1) < 0 && sign(d2) < 0) {
        return false;
    }

    // The lines must cross.
    true
}

/// Integer square root, rounded down.
fn squarert(n: u64) -> u64 {
    let mut d = n;
    let mut a = 0u64;
    let mut b = 1u64 << 30; // largest available power of 4
    loop {
        a >>= 1;
        let di = 2 * a + b;
        if di <= d {
            d -= di;
            a += b;
        }
        b >>= 2;
        if b == 0 {
            return a;
        }
    }
}

/// The side of the square grid that `n` points are chosen from.
fn coordlimit(n: i32) -> i64 {
    squarert((n.wrapping_mul(POINTDENSITY)) as i64 as u64) as i64
}

fn edge(a: i32, b: i32) -> Edge {
    assert!(a != b);
    (a.min(b), a.max(b))
}

fn isedge(edges: &[Edge], a: i32, b: i32) -> bool {
    edges.binary_search(&edge(a, b)).is_ok()
}

/// Whether two edges have a point in common.
fn share_point(e: Edge, e2: Edge) -> bool {
    e2.0 == e.0 || e2.0 == e.1 || e2.1 == e.0 || e2.1 == e.1
}

/// The starting layout: `n` points evenly round a circle.
fn make_circle(n: i32, w: i64) -> Vec<Point> {
    let d = PREFERRED_TILESIZE as i64;
    // Leave a little space outside the circle.
    let c = d * w / 2;
    let r = d * w * 3 / 7;
    (0..n as i64)
        .map(|i| {
            let angle = (i * 2) as f64 * core::f64::consts::PI / n as f64;
            let x = r as f64 * unsafe { sys::sin(angle) };
            let y = -(r as f64) * unsafe { sys::cos(angle) };
            Point { x: (c as f64 + x + 0.5) as i64, y: (c as f64 + y + 0.5) as i64, d }
        })
        .collect()
}

/// Writes a set of edges as `a-b,a-b,...`, renumbering the points through
/// `mapping`, and in sorted order so that the order gives nothing away.
fn encode_graph(edges: &BTreeSet<Edge>, mapping: &[i64]) -> String {
    let mut mapped: Vec<Edge> =
        edges.iter().map(|&(a, b)| edge(mapping[a as usize] as i32, mapping[b as usize] as i32)).collect();
    mapped.sort_unstable();
    let mut ret = String::new();
    for (i, (a, b)) in mapped.into_iter().enumerate() {
        let _ = write!(ret, "{}{a}-{b}", if i > 0 { "," } else { "" });
    }
    ret
}

fn write_point(out: &mut String, index: usize, pt: Point) {
    let _ = write!(out, "P{}:{},{}/{}", index, pt.x, pt.y, pt.d);
}

/// Reads an integer as `sscanf` does: optional white space and sign, then
/// at least one digit.
fn scan_long(s: &[u8]) -> Option<(i64, &[u8])> {
    let mut i = 0;
    while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
        i += 1;
    }
    let negative = s.get(i) == Some(&b'-');
    if matches!(s.get(i), Some(b'+' | b'-')) {
        i += 1;
    }
    let n = digits(&s[i..]);
    if n == 0 {
        return None;
    }
    // Out of range values stick at the limits, as in the C library.
    let mut value: i64 = 0;
    for &c in &s[i..i + n] {
        let digit = (c - b'0') as i64;
        value = value.saturating_mul(10);
        value = if negative { value.saturating_sub(digit) } else { value.saturating_add(digit) };
    }
    Some((value, &s[i + n..]))
}

/// Reads `%d:%ld,%ld/%ld`: a point's index and its new position. Returns
/// them with what follows.
fn scan_point(s: &[u8]) -> Option<(i32, Point, &[u8])> {
    let (p, s) = scan_long(s)?;
    let (x, s) = scan_long(s.strip_prefix(b":")?)?;
    let (y, s) = scan_long(s.strip_prefix(b",")?)?;
    let (d, s) = scan_long(s.strip_prefix(b"/")?)?;
    Some((p as i32, Point { x, y, d }, s))
}

impl State {
    /// Works out which edges are crossed, and notices completion.
    fn mark_crossings(&mut self) {
        let mut ok = true;
        self.crosses.fill(false);

        // Check correctness: for every pair of edges, see whether they
        // cross.
        for (i, &e) in self.edges.iter().enumerate() {
            for (j, &e2) in self.edges.iter().enumerate().skip(i + 1) {
                if share_point(e, e2) {
                    continue;
                }
                let pt = |v: i32| self.pts[v as usize];
                if cross(pt(e2.0), pt(e2.1), pt(e.0), pt(e.1)) {
                    ok = false;
                    self.crosses[i] = true;
                    self.crosses[j] = true;
                }
            }
        }

        // e == None if we've gone through all the edge pairs without
        // finding a crossing.
        if ok {
            self.completed = true;
        }
    }

    /// A point's position on screen.
    fn screen(&self, i: i32, tilesize: i64) -> (i64, i64) {
        let pt = self.pts[i as usize];
        (pt.x * tilesize / pt.d, pt.y * tilesize / pt.d)
    }

    /// The nearest point to a touch, if any is near enough.
    fn point_under_mouse(&self, tilesize: i64, x: i32, y: i32) -> i32 {
        let mut best = -1;
        let mut bestd = 0;
        for i in 0..self.n {
            let (px, py) = self.screen(i, tilesize);
            let (dx, dy) = (px - x as i64, py - y as i64);
            let d = dx * dx + dy * dy;
            if best == -1 || bestd > d {
                best = i;
                bestd = d;
            }
        }
        if bestd <= DRAG_THRESHOLD * DRAG_THRESHOLD {
            best
        } else {
            -1
        }
    }

    /// Whether a point is inside the playing area.
    fn in_bounds(&self, pt: Point) -> bool {
        !(pt.x < 0 || pt.x >= self.w as i64 * pt.d || pt.y < 0 || pt.y >= self.h as i64 * pt.d)
    }
}

impl Ui {
    fn place_dragged_point(&mut self, state: &State, tilesize: i64, x: i32, y: i32) {
        if self.snap_to_grid {
            // Snap to a grid with as many squares each way as there are
            // gaps between the points: enough to solve any puzzle on.
            let d = state.n - 1;
            // Calculate position in terms of the snapping grid.
            let x = (d.wrapping_mul(x) as i64 / (state.w as i64 * tilesize)) as i32;
            let y = (d.wrapping_mul(y) as i64 / (state.h as i64 * tilesize)) as i32;
            // Convert to standard co-ordinates, applying a half-square
            // offset.
            self.newpoint = Point {
                x: ((x * 2 + 1) * state.w) as i64,
                y: ((y * 2 + 1) * state.h) as i64,
                d: (d * 2) as i64,
            };
        } else {
            self.newpoint = Point { x: x as i64, y: y as i64, d: tilesize };
        }
    }

    /// Ends a drag. Returns the move, unless the point was dropped
    /// outside the playing area.
    fn drop_point(&mut self, state: &State, p: i32) -> Move {
        // Check that the point is still within the bounds of the game
        // area. If it's been dragged outside, the drag is cancelled.
        if !state.in_bounds(self.newpoint) {
            return Move::UiUpdate;
        }
        // We aren't cancelling the drag. Construct a move string
        // indicating where this point is going to.
        self.just_dragged = true;
        let mut mv = String::new();
        write_point(&mut mv, p as usize, self.newpoint);
        Move::Make(mv)
    }
}

/// The square of a vector's length, with the division done in integers
/// as the C does it.
fn normsq(pt: Point) -> f32 {
    ((pt.x * pt.x + pt.y * pt.y) / (pt.d * pt.d)) as f32
}

/// A point part of the way from `a` to `b`.
fn mix(a: Point, b: Point, distance: f32) -> Point {
    Point {
        d: a.d * b.d,
        x: ((a.x * b.d) as f32 + distance * (b.x * a.d - a.x * b.d) as f32) as i64,
        y: ((a.y * b.d) as f32 + distance * (b.y * a.d - a.y * b.d) as f32) as i64,
    }
}

/// One of the eight rotations and reflections of the plane, as a matrix.
fn symmetry(i: usize) -> [i32; 4] {
    let mut matrix = [0; 4];
    matrix[i & 1] = if i & 2 != 0 { 1 } else { -1 };
    matrix[3 - (i & 1)] = if i & 4 != 0 { 1 } else { -1 };
    matrix
}

/// A solution point under a symmetry about the middle of the area.
fn transformed(matrix: &[i32; 4], pt: Point, cx: f32, cy: f32) -> (f32, f32) {
    let px = pt.x as f32 / pt.d as f32 - cx;
    let py = pt.y as f32 / pt.d as f32 - cy;
    let ox = matrix[0] as f32 * px + matrix[1] as f32 * py;
    let oy = matrix[2] as f32 * px + matrix[3] as f32 * py;
    (ox + cx, oy + cy)
}

pub struct Untangle;

impl Game for Untangle {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Untangle";
    const WINHELP_TOPIC: &'static CStr = c"games.untangle";
    const HTMLHELP_TOPIC: &'static CStr = c"untangle";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILESIZE;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::SOLVE_ANIMATES;
    const HAS_PREFS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;

    fn default_params() -> Params {
        Params { n: 10 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let n = *[6, 10, 15, 20, 25].get(usize::try_from(i).ok()?)?;
        Some((format!("{n} points"), Params { n }))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.n = atoi(string);
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        format!("{}", params.n)
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![ConfigItem::String { name: c"Number of points", kw: None, value: format!("{}", params.n) }]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { n: atoi(cfg.string(0)) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.n < 4 {
            return Some(c"Number of points must be at least four");
        }
        if params.n > i32::MAX / 3 {
            return Some(c"Number of points must not be unreasonably large");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let n = params.n as usize;
        let w = coordlimit(params.n);

        // Choose n points from this grid.
        let mut tmp: Vec<i64> = (0..w * w).collect();
        rs.shuffle(&mut tmp);
        let pts: Vec<Point> = tmp[..n].iter().map(|&t| Point { x: t % w, y: t / w, d: 1 }).collect();

        // Now start adding edges between the points.
        //
        // At all times, we attempt to add an edge to the lowest-degree
        // vertex we currently have, and we try the other vertices as
        // candidate second endpoints in order of distance from this one.
        // We stop as soon as we find an edge which
        //
        //  (a) does not increase any vertex's degree beyond MAXDEGREE
        //  (b) does not cross any existing edges
        //  (c) does not intersect any actual point.
        //
        // `vertices` holds (degree, index) for every vertex, in order.
        let mut degree = vec![0i32; n];
        let mut vertices: Vec<(i32, i32)> = (0..n as i32).map(|i| (0, i)).collect();
        let mut edges: BTreeSet<Edge> = BTreeSet::new();
        // A vertex that has been tried with every other vertex and found
        // no edge can never be given one later, since edges are only ever
        // added and degrees only ever rise. The C tries such vertices
        // again each time round, which makes large graphs very slow to
        // generate; skipping them changes nothing else.
        let mut exhausted = vec![false; n];
        let mut vlist: Vec<(i32, i32)> = Vec::with_capacity(n);
        loop {
            let mut added = false;

            for i in 0..n {
                let (deg, j) = vertices[i];
                if deg >= MAXDEGREE {
                    break; // nothing left to add!
                }
                if exhausted[j as usize] {
                    continue;
                }

                // Sort the other vertices into order of their distance
                // from this one. Don't bother looking below i, because
                // we've already tried those edges the other way round.
                // Also here we rule out target vertices with too high a
                // degree, and (of course) ones to which we already have
                // an edge.
                vlist.clear();
                for &(kdeg, ki) in &vertices[i + 1..] {
                    if kdeg >= MAXDEGREE || edges.contains(&edge(ki, j)) {
                        continue;
                    }
                    let dx = (pts[ki as usize].x - pts[j as usize].x) as i32;
                    let dy = (pts[ki as usize].y - pts[j as usize].y) as i32;
                    vlist.push((dx.wrapping_mul(dx).wrapping_add(dy.wrapping_mul(dy)), ki));
                }
                vlist.sort_unstable();

                let (a, b) = (pts[j as usize], |v: i32| pts[v as usize]);
                let found = vlist.iter().map(|&(_, ki)| ki).find(|&ki| {
                    // Check to see whether this edge intersects any
                    // existing edge or point.
                    let on_a_point = (0..n as i32).any(|p| p != ki && p != j && cross(b(ki), a, b(p), b(p)));
                    !on_a_point
                        && !edges.iter().any(|&(ea, eb)| {
                            ea != ki && ea != j && eb != ki && eb != j && cross(b(ki), a, b(ea), b(eb))
                        })
                });
                let Some(ki) = found else {
                    exhausted[j as usize] = true;
                    continue;
                };

                // We're done! Add this edge, modify the degrees of the two
                // vertices involved, and break.
                edges.insert(edge(j, ki));
                added = true;
                for v in [j, ki] {
                    let at = vertices.binary_search(&(degree[v as usize], v)).expect("vertex in the list");
                    vertices.remove(at);
                    degree[v as usize] += 1;
                    let at =
                        vertices.binary_search(&(degree[v as usize], v)).expect_err("vertex listed twice");
                    vertices.insert(at, (degree[v as usize], v));
                }
                break;
            }

            if !added {
                break; // we're done.
            }
        }

        // That's our graph. Now shuffle the points, making sure that they
        // come out with at least one crossed line when arranged in a
        // circle (so that the puzzle isn't immediately solved!).
        let mut tmp: Vec<i64> = (0..n as i64).collect();
        let mut pts2 = make_circle(params.n, w);
        loop {
            rs.shuffle(&mut tmp);
            let at = |v: i32| pts2[tmp[v as usize] as usize];
            let crossing = edges.iter().enumerate().any(|(i, &e)| {
                edges
                    .iter()
                    .skip(i + 1)
                    .any(|&e2| !share_point(e, e2) && cross(at(e2.0), at(e2.1), at(e.0), at(e.1)))
            });
            if crossing {
                break; // we've found a crossing
            }
        }

        // We're done. Encode the output graph as a string.
        let desc = encode_graph(&edges, &tmp);

        // Encode the solution we started with as an aux_info string.
        for (i, pt) in pts.iter().enumerate() {
            let mut pt = *pt;
            if pt.d & 1 != 0 {
                pt.x *= 2;
                pt.y *= 2;
                pt.d *= 2;
            }
            pt.x += pt.d / 2;
            pt.y += pt.d / 2;
            pts2[tmp[i] as usize] = pt;
        }
        let mut aux = String::from("S");
        for (i, &pt) in pts2.iter().enumerate() {
            aux.push(';');
            write_point(&mut aux, i, pt);
        }

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let mut desc = desc;
        while !desc.is_empty() {
            let a = atoi(desc);
            if a < 0 || a >= params.n {
                return Some(c"Number out of range in game description");
            }
            desc = &desc[digits(desc)..];
            let Some(rest) = desc.strip_prefix(b"-") else {
                return Some(c"Expected '-' after number in game description");
            };
            desc = rest;

            let b = atoi(desc);
            if b < 0 || b >= params.n {
                return Some(c"Number out of range in game description");
            }
            desc = &desc[digits(desc)..];
            if !desc.is_empty() {
                let Some(rest) = desc.strip_prefix(b",") else {
                    return Some(c"Expected ',' after number in game description");
                };
                desc = rest;
            }
            if a == b {
                return Some(c"Node linked to itself in game description");
            }
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let n = params.n;
        let w = coordlimit(n);
        let mut edges: BTreeSet<Edge> = BTreeSet::new();
        let mut desc = desc;
        while !desc.is_empty() {
            let a = atoi(desc);
            assert!(a >= 0 && a < n);
            desc = &desc[digits(desc)..];
            desc = desc.strip_prefix(b"-").expect("'-' between the ends of an edge");
            let b = atoi(desc);
            assert!(b >= 0 && b < n);
            desc = &desc[digits(desc)..];
            if !desc.is_empty() {
                desc = desc.strip_prefix(b",").expect("',' between edges");
            }
            edges.insert(edge(a, b));
        }
        let edges: Vec<Edge> = edges.into_iter().collect();
        let mut state = State {
            n,
            w: w as i32,
            h: w as i32,
            pts: make_circle(n, w as i32 as i64),
            crosses: vec![false; edges.len()],
            edges: Rc::new(edges),
            completed: false,
            cheated: false,
            just_solved: false,
        };
        state.mark_crossings(); // sets up `crosses` and `completed`
        state
    }

    fn solve(_orig: &State, currstate: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let Some(aux) = aux else {
            return Err(c"Solution not known for this puzzle");
        };
        const BAD_AUX: &CStr = c"Internal error: aux_info badly formatted";

        // Decode the aux_info to get the original point positions.
        let mut pts = Vec::with_capacity(currstate.n as usize);
        let mut aux = aux.get(1..).unwrap_or(&[]); // eat 'S'
        for i in 0..currstate.n {
            let Some((p, pt, rest)) = aux.strip_prefix(b";P").and_then(scan_point) else {
                return Err(BAD_AUX);
            };
            if p != i {
                return Err(BAD_AUX);
            }
            pts.push(pt);
            aux = rest;
        }

        // Now go through eight possible symmetries of the point set. For
        // each one, work out the sum of the Euclidean distances between
        // the points' current positions and their new ones. We're
        // squaring distances here, which means we're at risk of integer
        // overflow, so floats are used instead.
        let cx = currstate.w as f32 / 2.0;
        let cy = currstate.h as f32 / 2.0;
        let mut besti = 0;
        let mut bestd = 0.0f32;
        for i in 0..8 {
            let matrix = symmetry(i);
            let mut d = 0.0f32;
            for (&pt, &now) in pts.iter().zip(&currstate.pts) {
                let sx = now.x as f32 / now.d as f32;
                let sy = now.y as f32 / now.d as f32;
                let (ox, oy) = transformed(&matrix, pt, cx, cy);
                let (dx, dy) = (ox - sx, oy - sy);
                d += dx * dx + dy * dy;
            }
            if i == 0 || bestd > d {
                besti = i;
                bestd = d;
            }
        }

        // Now we know which symmetry is best. Do it.
        let matrix = symmetry(besti);
        let mut ret = String::from("S");
        for (i, &pt) in pts.iter().enumerate() {
            let (ox, oy) = transformed(&matrix, pt, cx, cy);
            // Use some generous-ish denominator. Note that the
            // denominator must be even, because the original points were
            // placed half way between the lines of an integer grid.
            let d = 2;
            let out = Point { x: (ox * d as f32 + 0.5) as i64, y: (oy * d as f32 + 0.5) as i64, d };
            ret.push(';');
            write_point(&mut ret, i, out);
        }
        Ok(ret)
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            dragpoint: -1,
            cursorpoint: -1,
            newpoint: Point { x: 0, y: 0, d: 1 },
            just_dragged: false,
            just_moved: false,
            anim_length: 0.0,
            snap_to_grid: false,
            show_crossed_edges: false,
            vertex_numbers: false,
        }
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Boolean {
                name: c"Snap points to a grid",
                kw: Some(c"snap-to-grid"),
                value: ui.snap_to_grid,
            },
            ConfigItem::Boolean {
                name: c"Show edges that cross another edge",
                kw: Some(c"show-crossed-edges"),
                value: ui.show_crossed_edges,
            },
            ConfigItem::Choices {
                name: c"Display style for vertices",
                kw: Some(c"vertex-style"),
                names: c":Circles:Numbers",
                kws: Some(c":circle:number"),
                selected: ui.vertex_numbers as i32,
            },
        ]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.snap_to_grid = cfg.boolean(0);
        ui.show_crossed_edges = cfg.boolean(1);
        ui.vertex_numbers = cfg.choice(2) != 0;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        ui.dragpoint = -1;
        ui.just_moved = ui.just_dragged;
        ui.just_dragged = false;
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let n = state.n;
        let Some(ds) = ds else { return Move::Unused };
        let ts = ds.tilesize;
        let stripped = button & !ffi::MOD_MASK;

        if (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&button) {
            // Begin drag. We drag the vertex _nearest_ to the pointer,
            // just in case one is nearly on top of another and we want to
            // drag the latter. However, we drag nothing at all if the
            // nearest vertex is outside DRAG_THRESHOLD.
            let p = state.point_under_mouse(ts, x, y);
            if p >= 0 {
                ui.dragpoint = p;
                ui.cursorpoint = -1; // eliminate the cursor point, if any
                ui.place_dragged_point(state, ts, x, y);
                return Move::UiUpdate;
            }
            Move::NoEffect
        } else if (ffi::LEFT_DRAG..=ffi::RIGHT_DRAG).contains(&button) {
            if ui.dragpoint < 0 {
                return Move::NoEffect;
            }
            ui.place_dragged_point(state, ts, x, y);
            Move::UiUpdate
        } else if (ffi::LEFT_RELEASE..=ffi::RIGHT_RELEASE).contains(&button) {
            if ui.dragpoint < 0 {
                return Move::NoEffect;
            }
            let p = ui.dragpoint;
            ui.dragpoint = -1; // terminate drag, no matter what
            ui.cursorpoint = -1; // also eliminate the cursor point
            ui.drop_point(state, p)
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            if ui.dragpoint < 0 {
                // We're selecting a point with the cursor keys.
                //
                // If no point is currently highlighted, we assume the "0"
                // point is highlighted to begin. Then, we search all the
                // points and find the nearest one (by Euclidean distance)
                // in the quadrant corresponding to the cursor key
                // direction.
                if ui.cursorpoint < 0 {
                    ui.cursorpoint = 0;
                }
                let cur = state.pts[ui.cursorpoint as usize];
                let mut best = -1;
                let mut bestd = 0.0f32;
                for i in 0..n {
                    if i == ui.cursorpoint {
                        continue;
                    }
                    // Compute the vector p - cur. Check that it lies in
                    // the correct quadrant.
                    let p = state.pts[i as usize];
                    let delta =
                        Point { x: p.x * cur.d - cur.x * p.d, y: p.y * cur.d - cur.y * p.d, d: cur.d * p.d };
                    if delta.x == 0 && delta.y == 0 {
                        continue; // overlaps cursor point - skip
                    }
                    let right_direction = match button {
                        ffi::CURSOR_UP => delta.y <= -delta.x && delta.y <= delta.x,
                        ffi::CURSOR_DOWN => delta.y >= -delta.x && delta.y >= delta.x,
                        ffi::CURSOR_LEFT => delta.y >= delta.x && delta.y <= -delta.x,
                        _ => delta.y <= delta.x && delta.y >= -delta.x,
                    };
                    if !right_direction {
                        continue;
                    }
                    // Compute squared Euclidean distance.
                    let distsq = normsq(delta);
                    if best == -1 || distsq < bestd {
                        best = i;
                        bestd = distsq;
                    }
                }
                if best >= 0 {
                    ui.cursorpoint = best;
                    return Move::UiUpdate;
                }
                Move::Unused
            } else {
                // Dragging a point with the cursor keys.
                let movement_increment = (ts / 2) as i32;
                let (dx, dy) = match button {
                    ffi::CURSOR_UP => (0, -movement_increment),
                    ffi::CURSOR_DOWN => (0, movement_increment),
                    ffi::CURSOR_LEFT => (-movement_increment, 0),
                    _ => (movement_increment, 0),
                };
                // This code has a slightly inconvenient interaction with
                // the snap to grid feature: if the point being dragged
                // originates on a non-grid point which is in the bottom
                // half or right half (or both) of a grid cell (a 75%
                // probability), then dragging point right (if it
                // originates from the right half) or down (if it
                // originates from the bottom half) will cause the point
                // to move one more grid cell than intended in that
                // direction.
                let np = ui.newpoint;
                ui.place_dragged_point(
                    state,
                    ts,
                    (np.x * ts / np.d + dx as i64) as i32,
                    (np.y * ts / np.d + dy as i64) as i32,
                );
                Move::UiUpdate
            }
        } else if button == ffi::CURSOR_SELECT {
            if ui.dragpoint < 0 && ui.cursorpoint >= 0 {
                // begin drag
                ui.dragpoint = ui.cursorpoint;
                ui.cursorpoint = -1;
                let (px, py) = state.screen(ui.dragpoint, ts);
                ui.newpoint = Point { x: px, y: py, d: ts };
                Move::UiUpdate
            } else if ui.dragpoint >= 0 {
                // end drag
                let p = ui.dragpoint;
                ui.cursorpoint = ui.dragpoint;
                ui.dragpoint = -1; // terminate drag, no matter what
                ui.drop_point(state, p)
            } else {
                ui.cursorpoint = 0;
                Move::UiUpdate
            }
        } else if stripped == ffi::CURSOR_SELECT2 || stripped == b'\t' as i32 {
            // Use spacebar or tab to cycle through the points. Shift
            // reverses cycle direction.
            if ui.dragpoint >= 0 {
                return Move::NoEffect;
            }
            if ui.cursorpoint < 0 {
                ui.cursorpoint = 0;
                return Move::UiUpdate;
            }
            // cursorpoint is valid - increment it
            let direction = if button & ffi::MOD_SHFT != 0 { -1 } else { 1 };
            ui.cursorpoint = (ui.cursorpoint + direction + n) % n;
            Move::UiUpdate
        } else {
            Move::Unused
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        ret.just_solved = false;

        let mut mv = mv;
        while !mv.is_empty() {
            if let Some(rest) = mv.strip_prefix(b"S") {
                mv = rest.strip_prefix(b";").unwrap_or(rest);
                ret.cheated = true;
                ret.just_solved = true;
            }
            let (p, pt, rest) = mv.strip_prefix(b"P").and_then(scan_point)?;
            if p < 0 || p >= ret.n || pt.d <= 0 {
                return None;
            }
            ret.pts[p as usize] = pt;
            mv = rest.strip_prefix(b";").unwrap_or(rest);
        }

        ret.mark_crossings();
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let size = (coordlimit(params.n) * tilesize as i64) as i32;
        (size, size)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize as i64;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        // COL_BACKGROUND is what we use as the normal background colour.
        // Unusually, though, it isn't colour #0: COL_SYSBACKGROUND, a
        // bit darker, takes that place. This means that if the user
        // resizes an Untangle window so as to change its aspect ratio,
        // the still-square playable area will be distinguished from the
        // dead space around it.
        fe.mkhighlight_raw(&mut ret, COL_BACKGROUND, -1, COL_SYSBACKGROUND);
        for (colour, rgb) in [
            (COL_LINE, [0.0, 0.0, 0.0]),
            (COL_CROSSEDLINE, [1.0, 0.0, 0.0]),
            (COL_OUTLINE, [0.0, 0.0, 0.0]),
            (COL_POINT, [0.0, 0.0, 1.0]),
            (COL_DRAGPOINT, [1.0, 1.0, 1.0]),
            (COL_CURSORPOINT, [0.5, 0.5, 0.5]),
            (COL_NEIGHBOUR, [1.0, 0.0, 0.0]),
            (COL_FLASH1, [0.5, 0.5, 0.5]),
            (COL_FLASH2, [1.0, 1.0, 1.0]),
        ] {
            ret[colour as usize * 3..colour as usize * 3 + 3].copy_from_slice(&rgb);
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let n = state.n as usize;
        DrawState { tilesize: 0, bg: -1, dragpoint: -1, cursorpoint: -1, x: vec![-1; n], y: vec![-1; n] }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        oldstate: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        animtime: f32,
        flashtime: f32,
    ) {
        // There's no terribly sensible way to do partial redraws of this
        // game, so the whole thing is redrawn every time.
        let bg = if flashtime == 0.0 {
            COL_BACKGROUND
        } else if (flashtime * 4.0 / FLASH_TIME) as i32 % 2 == 0 {
            COL_FLASH1
        } else {
            COL_FLASH2
        };

        // To prevent excessive spinning on redraw during a completion
        // flash, first check to see if _either_ the flash background
        // colour has changed _or_ at least one point has moved _or_ a
        // drag has begun or ended, and abandon the redraw if neither is
        // the case.
        //
        // Also in this loop we work out the coordinates of all the points
        // for this redraw.
        let mut points_moved = false;
        for i in 0..state.n as usize {
            let mut p = state.pts[i];
            if ui.dragpoint == i as i32 {
                p = ui.newpoint;
            }
            if let Some(old) = oldstate {
                p = mix(old.pts[i], p, animtime / ui.anim_length);
            }
            let x = p.x * ds.tilesize / p.d;
            let y = p.y * ds.tilesize / p.d;
            if ds.x[i] != x || ds.y[i] != y {
                points_moved = true;
            }
            ds.x[i] = x;
            ds.y[i] = y;
        }

        if ds.bg == bg && ds.dragpoint == ui.dragpoint && ds.cursorpoint == ui.cursorpoint && !points_moved {
            return; // nothing to do
        }

        ds.dragpoint = ui.dragpoint;
        ds.cursorpoint = ui.cursorpoint;
        ds.bg = bg;

        let size = (coordlimit(state.n) * ds.tilesize) as i32;
        dr.rect(0, 0, size, size, bg);

        // Draw the edges.
        let crosses = &oldstate.unwrap_or(state).crosses;
        for (i, &(a, b)) in state.edges.iter().enumerate() {
            let colour = if ui.show_crossed_edges && crosses[i] { COL_CROSSEDLINE } else { COL_LINE };
            let (a, b) = (a as usize, b as usize);
            dr.line(ds.x[a] as i32, ds.y[a] as i32, ds.x[b] as i32, ds.y[b] as i32, colour);
        }

        // Draw the points.
        //
        // When dragging, we vary the point colours to highlight the drag
        // point and neighbour points. The draw order is defined so that
        // the most relevant points (i.e., the dragged point and cursor
        // point) are drawn last, so they appear on top of other points.
        for thisc in [COL_POINT, COL_NEIGHBOUR, COL_CURSORPOINT, COL_DRAGPOINT] {
            for i in 0..state.n {
                let c = if ui.dragpoint == i {
                    COL_DRAGPOINT
                } else if ui.cursorpoint == i {
                    COL_CURSORPOINT
                } else if ui.dragpoint >= 0 && isedge(&state.edges, ui.dragpoint, i) {
                    COL_NEIGHBOUR
                } else {
                    COL_POINT
                };
                if c != thisc {
                    continue;
                }
                let (x, y) = (ds.x[i as usize] as i32, ds.y[i as usize] as i32);
                if ui.vertex_numbers {
                    dr.circle(x, y, CIRCLE_RADIUS * 2, bg, bg);
                    dr.text(
                        x,
                        y,
                        ffi::FONT_VARIABLE,
                        CIRCLE_RADIUS * 3,
                        ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                        c,
                        &format!("{i}"),
                    );
                } else {
                    dr.circle(x, y, CIRCLE_RADIUS, c, COL_OUTLINE);
                }
            }
        }

        dr.update(0, 0, size, size);
    }

    fn anim_length(old: &State, new: &State, dir: i32, ui: &mut Ui) -> f32 {
        if ui.just_moved {
            return 0.0;
        }
        let solved = if dir < 0 { old } else { new }.just_solved;
        ui.anim_length = if solved { SOLVEANIM_TIME } else { ANIM_TIME };
        ui.anim_length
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
        state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        let pt = if ui.dragpoint >= 0 {
            ui.newpoint
        } else if ui.cursorpoint >= 0 {
            state.pts[ui.cursorpoint as usize]
        } else {
            return None;
        };
        let cx = (ds.tilesize * pt.x / pt.d) as i32;
        let cy = (ds.tilesize * pt.y / pt.d) as i32;
        Some((cx - CIRCLE_RADIUS, cy - CIRCLE_RADIUS, 2 * CIRCLE_RADIUS + 1, 2 * CIRCLE_RADIUS + 1))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::numbers;
    let ts = ds.tilesize;
    let (width, height) = ((state.w as i64 * ts) as i32, (state.h as i64 * ts) as i32);
    if width <= 0 || height <= 0 {
        return;
    }
    let place = |i: i32| {
        let (x, y) = state.screen(i, ts);
        (x as i32, y as i32)
    };
    // Where a point is, in hundredths of the way across and down.
    let share = |(x, y): (i32, i32)| (x * 100 / width, y * 100 / height);
    for i in 0..state.n {
        let here = place(i);
        let mut near: Vec<i32> = Vec::new();
        let (mut lines, mut crossed) = (0, 0);
        for (e, &(a, b)) in state.edges.iter().enumerate() {
            if a == i || b == i {
                near.push(if a == i { b } else { a });
                lines += 1;
                crossed += state.crosses[e] as i32;
            }
        }
        let (across, down) = share(here);
        let text = format!(
            "point {i}, {across} percent across, {down} percent down, joined to {}, {crossed} of {lines} lines crossed",
            numbers(near.iter().copied())
        );
        let side = CIRCLE_RADIUS * 4;
        let left = (here.0 - side / 2).clamp(0, (width - side).max(0));
        let top = (here.1 - side / 2).clamp(0, (height - side).max(0));
        let item = board.thing(i, (left, top, side.min(width), side.min(height)), text);
        // A touch takes the nearest point, which is another where two
        // lie together.
        if state.point_under_mouse(ts, here.0, here.1) != i {
            continue;
        }
        let mut go = |name: &str, to: (i32, i32)| {
            let inside = to.0 >= 0 && to.0 < width && to.1 >= 0 && to.1 < height;
            if inside && share(to) != share(here) {
                item.action(
                    name,
                    alloc::vec![
                        (here.0, here.1, ffi::LEFT_BUTTON),
                        (to.0, to.1, ffi::LEFT_DRAG),
                        (to.0, to.1, ffi::LEFT_RELEASE),
                    ],
                );
            }
        };
        if !near.is_empty() {
            let (sx, sy) = near.iter().fold((0, 0), |sum, &j| (sum.0 + place(j).0, sum.1 + place(j).1));
            let count = near.len() as i32;
            go("Move among the points it is joined to", (sx / count, sy / count));
        }
        let step = (width / 8, height / 8);
        go("Move up", (here.0, here.1 - step.1));
        go("Move down", (here.0, here.1 + step.1));
        go("Move left", (here.0 - step.0, here.1));
        go("Move right", (here.0 + step.0, here.1));
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Untangle", State, DrawState, Ui, describe);

crate::export_game!(untangle, Untangle);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_untangle: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_untangle) }
    }

    fn pt(x: i64, y: i64) -> Point {
        Point { x, y, d: 1 }
    }

    fn game(n: i32, desc: &str) -> State {
        let p = Params { n };
        assert_eq!(Untangle::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Untangle::new_game(&p, desc.as_bytes())
    }

    fn generate(n: i32, seed: &str) -> (Params, NewDesc) {
        let p = Params { n };
        assert_eq!(Untangle::validate_params(&p, true), None);
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Untangle::new_desc(&p, &mut rs, false);
        assert_eq!(Untangle::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (p, made)
    }

    fn play(state: &State, mv: &str) -> State {
        Untangle::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn drawstate(state: &State, tilesize: i64) -> DrawState {
        let n = state.n as usize;
        DrawState { tilesize, bg: -1, dragpoint: -1, cursorpoint: -1, x: vec![-1; n], y: vec![-1; n] }
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            _ => panic!("expected a move"),
        }
    }

    /// The points of an aux string or Solve move.
    fn parse_points(s: &str) -> Vec<Point> {
        s.strip_prefix("S;")
            .expect("starts with S")
            .split(';')
            .enumerate()
            .map(|(i, part)| {
                let (p, point, rest) = scan_point(part.strip_prefix('P').unwrap().as_bytes()).unwrap();
                assert_eq!(p as usize, i);
                assert!(rest.is_empty());
                point
            })
            .collect()
    }

    fn parse_edges(desc: &str) -> Vec<Edge> {
        desc.split(',')
            .map(|e| {
                let (a, b) = e.split_once('-').unwrap();
                (a.parse().unwrap(), b.parse().unwrap())
            })
            .collect()
    }

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for (p, seeds, steps) in [
            (None, 8, 250),
            (Some("6"), 6, 250),
            (Some("15"), 4, 200),
            (Some("20"), 4, 200),
            (Some("25"), 4, 150),
        ] {
            for seed in 0..seeds {
                compare(c(), &untangle, p, &format!("seed{seed}"), seed, steps, "\t ");
            }
        }
    }

    #[test]
    fn matches_c_on_small_and_odd_sizes() {
        for p in ["4", "5", "7", "8", "9", "11", "13", "17", "31"] {
            for seed in 0..5 {
                compare(c(), &untangle, Some(p), &format!("odd{seed}"), seed, 150, "\t ");
            }
        }
    }

    #[test]
    fn matches_c_on_large_graphs() {
        // Large graphs are where the crossing test needs all 64 bits.
        for (p, steps) in [("60", 60), ("100", 40), ("150", 25), ("200", 16), ("300", 8), ("450", 4)] {
            compare(c(), &untangle, Some(p), "big", 1, steps, "\t ");
        }
    }

    /// A deterministic stream of small numbers for scripted play.
    fn stream(seed: u64) -> impl FnMut(u64) -> u64 {
        let mut rng = seed.wrapping_mul(0x9e3779b97f4a7c15) | 1;
        move |limit| {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng >> 11) % limit
        }
    }

    #[test]
    fn matches_c_when_dragging_points_about() {
        // Whole drags: press near somewhere, wander, release, sometimes
        // outside the playing area (which cancels the drag).
        for (p, seed) in [("6", 0u64), ("10", 1), ("10", 2), ("15", 3), ("25", 4), ("40", 5), ("120", 6)] {
            let name = format!("drag{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), &name);
                let mut next = stream(seed + 1);
                for _ in 0..60 {
                    let button = if next(4) == 0 { ffi::RIGHT_BUTTON } else { ffi::LEFT_BUTTON };
                    let mut at = |range: u64| next(range) as i32 - 40;
                    s.key(at(500), at(500), button);
                    for _ in 0..3 {
                        s.key(at(600), at(600), button + (ffi::LEFT_DRAG - ffi::LEFT_BUTTON));
                    }
                    s.key(at(560), at(560), button + (ffi::LEFT_RELEASE - ffi::LEFT_BUTTON));
                    match next(12) {
                        0 => s.key(0, 0, b'u' as i32),
                        1 => s.solve(),
                        _ => {}
                    }
                }
                s.transcript()
            };
            assert_same(&format!("{p} {name}"), &run(c()), &run(&untangle));
        }
    }

    #[test]
    fn matches_c_with_the_keyboard() {
        // Choosing points with the arrows, tab and space, picking them up
        // with Enter, moving them with the arrows and dropping them.
        for (p, seed) in [("6", 0u64), ("10", 1), ("10", 2), ("16", 3), ("25", 4), ("50", 5)] {
            let name = format!("keys{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), &name);
                let mut next = stream(seed + 7);
                const ARROWS: [i32; 4] =
                    [ffi::CURSOR_UP, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_RIGHT];
                for _ in 0..400 {
                    match next(24) {
                        0..=11 => s.key(0, 0, ARROWS[next(4) as usize]),
                        12..=15 => s.key(0, 0, ffi::CURSOR_SELECT),
                        16 => s.key(0, 0, ffi::CURSOR_SELECT2),
                        17 => s.key(0, 0, b'\t' as i32),
                        18 => s.key(0, 0, ffi::CURSOR_SELECT2 | ffi::MOD_SHFT),
                        19 => s.key(0, 0, b'\t' as i32 | ffi::MOD_SHFT),
                        20 => s.key(0, 0, b'u' as i32),
                        21 => s.key(0, 0, b'r' as i32),
                        22 => {
                            // A touch in the middle of keyboard use.
                            let (x, y) = (next(400) as i32, next(400) as i32);
                            s.key(x, y, ffi::LEFT_BUTTON);
                            s.key(x + 20, y - 15, ffi::LEFT_RELEASE);
                        }
                        _ => s.key(0, 0, ARROWS[next(4) as usize] | ffi::MOD_SHFT),
                    }
                }
                s.transcript()
            };
            assert_same(&format!("{p} {name}"), &run(c()), &run(&untangle));
        }
    }

    #[test]
    fn matches_c_through_solve_undo_and_saved_games() {
        for (p, seed) in [("6", "a"), ("10", "b"), ("25", "c"), ("80", "d"), ("250", "e")] {
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), seed);
                s.key(100, 100, ffi::LEFT_BUTTON);
                s.key(180, 140, ffi::LEFT_DRAG);
                s.key(181, 141, ffi::LEFT_RELEASE);
                s.solve();
                let status = s.status();
                let save = s.save();
                s.key(0, 0, b'u' as i32);
                s.key(0, 0, b'u' as i32);
                s.key(0, 0, b'r' as i32);
                s.solve();
                s.load(&save).unwrap();
                s.key(90, 200, ffi::LEFT_BUTTON);
                s.key(91, 210, ffi::LEFT_RELEASE);
                (status, s.status(), s.transcript())
            };
            let (c_run, r_run) = (run(c()), run(&untangle));
            assert_same(&format!("{p} {seed}"), &c_run.2, &r_run.2);
            assert_eq!((c_run.0, c_run.1), (r_run.0, r_run.1));
            assert_eq!(r_run.0, 1, "Solve untangles the graph");
        }
    }

    // ---- The crossing test ----

    #[test]
    fn segments_that_cross_touch_or_miss() {
        // A plain X.
        assert!(cross(pt(0, 0), pt(4, 4), pt(0, 4), pt(4, 0)));
        // Parallel, and apart.
        assert!(!cross(pt(0, 0), pt(4, 0), pt(0, 1), pt(4, 1)));
        // Would cross if extended.
        assert!(!cross(pt(0, 0), pt(4, 4), pt(5, 0), pt(3, 2)));
        assert!(!cross(pt(0, 0), pt(1, 1), pt(0, 4), pt(4, 0)));
        // A T junction counts: an end of one lies on the other.
        assert!(cross(pt(0, 0), pt(4, 0), pt(2, 0), pt(2, 3)));
        assert!(cross(pt(2, 0), pt(2, 3), pt(0, 0), pt(4, 0)));
        // So does a shared end point.
        assert!(cross(pt(0, 0), pt(4, 0), pt(4, 0), pt(6, 5)));
        // Collinear: overlapping, touching, nested and apart.
        assert!(cross(pt(0, 0), pt(4, 0), pt(2, 0), pt(6, 0)));
        assert!(cross(pt(0, 0), pt(4, 0), pt(4, 0), pt(6, 0)));
        assert!(cross(pt(0, 0), pt(9, 9), pt(3, 3), pt(5, 5)));
        assert!(cross(pt(3, 3), pt(5, 5), pt(0, 0), pt(9, 9)));
        assert!(!cross(pt(0, 0), pt(4, 0), pt(5, 0), pt(6, 0)));
        assert!(!cross(pt(5, 0), pt(6, 0), pt(0, 0), pt(4, 0)));
        assert!(!cross(pt(0, 0), pt(2, 2), pt(-3, -3), pt(-1, -1)));
        // A point (an edge of no length) on and off a segment, as the
        // generator uses to keep edges clear of other points.
        assert!(cross(pt(0, 0), pt(6, 3), pt(4, 2), pt(4, 2)));
        assert!(!cross(pt(0, 0), pt(6, 3), pt(4, 3), pt(4, 3)));
        assert!(!cross(pt(0, 0), pt(6, 3), pt(8, 4), pt(8, 4)));
    }

    #[test]
    fn crossing_is_judged_on_the_fractions_not_the_numerators() {
        // The same segments written over different denominators.
        let a1 = Point { x: 0, y: 0, d: 64 };
        let a2 = Point { x: 256, y: 256, d: 64 }; // (4,4)
        let b1 = Point { x: 0, y: 12, d: 3 }; // (0,4)
        let b2 = Point { x: 28, y: 0, d: 7 }; // (4,0)
        assert!(cross(a1, a2, b1, b2));
        let b2 = Point { x: 7, y: 21, d: 7 }; // (1,3): stops short of the diagonal
        assert!(!cross(a1, a2, b1, b2));
        let b2 = Point { x: 14, y: 14, d: 7 }; // (2,2): ends on it
        assert!(cross(a1, a2, b1, b2));
    }

    #[test]
    fn separate_edges_along_one_line_do_not_cross_whatever_their_denominators() {
        // Upstream gets this one wrong: (5,1)-(5,1.5) and (5,2.5)-(5,2).
        let a1 = Point { x: 5, y: 1, d: 1 };
        let a2 = Point { x: 500, y: 150, d: 100 };
        let b1 = Point { x: 10, y: 5, d: 2 };
        let b2 = Point { x: 5, y: 2, d: 1 };
        assert!(!cross(a1, a2, b1, b2));
        assert!(!cross(a2, a1, b2, b1));
        assert!(!cross(b1, b2, a1, a2));
        // And when they do meet or overlap.
        let b2 = Point { x: 15, y: 4, d: 3 }; // (5,1.333)
        assert!(cross(a1, a2, b1, b2));
        let b2 = Point { x: 15, y: 4, d: 3 };
        let b1 = Point { x: 10, y: 3, d: 2 }; // (5,1.5): just touching
        assert!(cross(a1, a2, b1, b2));
        assert!(cross(a1, a2, Point { x: 50, y: 15, d: 10 }, Point { x: 35, y: 21, d: 7 }));
        assert!(!cross(a1, a2, Point { x: 50, y: 16, d: 10 }, Point { x: 35, y: 21, d: 7 }));
    }

    #[test]
    fn crossing_is_right_where_the_products_pass_32_bits() {
        // Coordinates like those of a graph of a thousand points drawn
        // large: the intermediate products need well over 32 bits. The
        // answers are checked against the same question scaled down.
        let scale = 640;
        for (a1, a2, b1, b2) in [
            ((0, 0), (50, 50), (0, 50), (50, 0)),
            ((0, 0), (50, 50), (0, 50), (24, 25)),
            ((0, 0), (50, 50), (0, 50), (25, 25)),
            ((3, 7), (41, 12), (20, 0), (22, 50)),
            ((3, 7), (41, 12), (20, 10), (22, 50)),
            ((0, 0), (54, 54), (53, 54), (54, 53)),
            ((0, 0), (10, 0), (11, 0), (54, 0)),
            ((0, 0), (10, 0), (10, 0), (54, 0)),
        ] {
            let small = |p: (i64, i64)| pt(p.0, p.1);
            let large =
                |p: (i64, i64)| Point { x: p.0 * scale + scale / 2, y: p.1 * scale + scale / 2, d: scale };
            assert_eq!(
                cross(large(a1), large(a2), large(b1), large(b2)),
                cross(small(a1), small(a2), small(b1), small(b2)),
                "{a1:?} {a2:?} {b1:?} {b2:?}"
            );
        }
    }

    #[test]
    fn crossing_does_not_depend_on_order() {
        let mut next = stream(99);
        for _ in 0..4000 {
            let mut p = || {
                let d = [1, 2, 64, 100][next(4) as usize];
                Point { x: next(12) as i64 * d / 2, y: next(12) as i64 * d / 2, d }
            };
            let (a1, a2, b1, b2) = (p(), p(), p(), p());
            if (a1.x * a2.d == a2.x * a1.d && a1.y * a2.d == a2.y * a1.d)
                || (b1.x * b2.d == b2.x * b1.d && b1.y * b2.d == b2.y * b1.d)
            {
                continue; // a segment of no length is only ever the second one
            }
            let answer = cross(a1, a2, b1, b2);
            assert_eq!(cross(a2, a1, b1, b2), answer, "{a1:?} {a2:?} {b1:?} {b2:?}");
            assert_eq!(cross(a1, a2, b2, b1), answer);
            assert_eq!(cross(b1, b2, a1, a2), answer, "{a1:?} {a2:?} {b1:?} {b2:?}");
        }
    }

    // ---- Small helpers ----

    #[test]
    fn integer_square_roots_round_down() {
        for n in 0..5000u64 {
            let r = squarert(n);
            assert!(r * r <= n && (r + 1) * (r + 1) > n, "{n}");
        }
        assert_eq!(squarert(1 << 30), 1 << 15);
        assert_eq!(squarert((1 << 31) - 1), 46340);
    }

    #[test]
    fn the_grid_has_three_places_per_point() {
        assert_eq!(coordlimit(4), 3);
        assert_eq!(coordlimit(6), 4);
        assert_eq!(coordlimit(10), 5);
        assert_eq!(coordlimit(25), 8);
        assert_eq!(coordlimit(1000), 54);
    }

    #[test]
    fn the_starting_circle_is_centred_with_the_first_point_at_the_top() {
        let pts = make_circle(8, 4);
        assert_eq!(pts.len(), 8);
        assert_eq!(pts[0], Point { x: 128, y: 128 - 109, d: 64 });
        assert_eq!(pts[2], Point { x: 128 + 109, y: 128, d: 64 });
        assert_eq!(pts[4], Point { x: 128, y: 128 + 109, d: 64 });
        assert_eq!(pts[6], Point { x: 128 - 109, y: 128, d: 64 });
        for p in &pts {
            let (dx, dy) = (p.x - 128, p.y - 128);
            let r2 = dx * dx + dy * dy;
            assert!((108 * 108..=111 * 111).contains(&r2), "{p:?}");
        }
    }

    #[test]
    fn numbers_are_read_as_sscanf_reads_them() {
        assert_eq!(scan_long(b"12,"), Some((12, &b","[..])));
        assert_eq!(scan_long(b"  -7x"), Some((-7, &b"x"[..])));
        assert_eq!(scan_long(b"+5"), Some((5, &b""[..])));
        assert_eq!(scan_long(b"-"), None);
        assert_eq!(scan_long(b"x1"), None);
        assert_eq!(scan_long(b""), None);
        assert_eq!(scan_long(b"99999999999999999999999"), Some((i64::MAX, &b""[..])));
        assert_eq!(scan_long(b"-99999999999999999999999"), Some((i64::MIN, &b""[..])));
        assert_eq!(scan_point(b"3:10,-20/64;P4"), Some((3, Point { x: 10, y: -20, d: 64 }, &b";P4"[..])));
        assert_eq!(scan_point(b"3:10,20"), None);
        assert_eq!(scan_point(b"3 :10,20/1"), None);
        assert_eq!(scan_point(b"3: 10, 20/ 1"), Some((3, Point { x: 10, y: 20, d: 1 }, &b""[..])));
    }

    // ---- Parameters and descriptions ----

    #[test]
    fn params_round_trip_and_are_checked() {
        let mut p = Untangle::default_params();
        assert_eq!(p.n, 10);
        Untangle::decode_params(&mut p, b"37");
        assert_eq!(p.n, 37);
        assert_eq!(Untangle::encode_params(&p, true), "37");
        let names: Vec<String> = (0..).map_while(Untangle::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(names, ["6 points", "10 points", "15 points", "20 points", "25 points"]);
        assert_eq!(Untangle::fetch_preset(-1), None);

        let check = |n| Untangle::validate_params(&Params { n }, true).map(|m| m.to_str().unwrap());
        assert_eq!(check(3), Some("Number of points must be at least four"));
        assert_eq!(check(0), Some("Number of points must be at least four"));
        assert_eq!(check(-5), Some("Number of points must be at least four"));
        assert_eq!(check(4), None);
        assert_eq!(check(100_000), None);
        assert_eq!(check(i32::MAX / 3), None);
        assert_eq!(check(i32::MAX / 3 + 1), Some("Number of points must not be unreasonably large"));
    }

    #[test]
    fn descriptions_are_checked() {
        let check = |desc: &str| {
            Untangle::validate_desc(&Params { n: 5 }, desc.as_bytes()).map(|m| m.to_str().unwrap())
        };
        assert_eq!(check("0-1,1-2,2-3,3-4,0-4"), None);
        assert_eq!(check(""), None);
        assert_eq!(check("0-5"), Some("Number out of range in game description"));
        assert_eq!(check("5-0"), Some("Number out of range in game description"));
        assert_eq!(check("-1-2"), Some("Number out of range in game description"));
        assert_eq!(check("0,1"), Some("Expected '-' after number in game description"));
        assert_eq!(check("0-1;1-2"), Some("Expected ',' after number in game description"));
        assert_eq!(check("0-1 "), Some("Expected ',' after number in game description"));
        assert_eq!(check("2-2"), Some("Node linked to itself in game description"));
        // As upstream: a missing number reads as nought, and a trailing
        // comma is let through.
        assert_eq!(check("1-"), None);
        assert_eq!(check("1-,2-3"), None);
        assert_eq!(check("0-1,"), None);
    }

    #[test]
    fn a_new_game_puts_the_points_on_the_circle_and_marks_crossings() {
        // A square with both diagonals, numbered round the circle: the
        // diagonals cross and nothing else does.
        let s = game(4, "0-1,1-2,2-3,0-3,0-2,1-3");
        assert_eq!(*s.edges, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]);
        assert_eq!(s.crosses, [false, true, false, false, true, false]);
        assert!(!s.completed);
        assert_eq!((s.w, s.h), (3, 3));
        assert_eq!(s.pts, make_circle(4, 3));
        // A plain ring is already untangled.
        let s = game(5, "0-1,1-2,2-3,3-4,0-4");
        assert!(s.completed);
        assert_eq!(Untangle::status(&s), 1);
        // Edges may come in any order and either way round, and repeats
        // are dropped.
        let s = game(4, "3-1,2-0,1-3,0-2");
        assert_eq!(*s.edges, [(0, 2), (1, 3)]);
        assert_eq!(s.crosses, [true, true]);
    }

    // ---- The generator ----

    /// Checks everything a generated puzzle promises.
    fn check_generated(n: i32, seed: &str) {
        let (p, made) = generate(n, seed);
        let edges = parse_edges(&made.desc);
        let solution = parse_points(made.aux.as_deref().unwrap());
        assert_eq!(solution.len(), n as usize);

        // Sorted, each edge once, lower end first.
        assert!(edges.windows(2).all(|w| w[0] < w[1]), "{}", made.desc);
        assert!(edges.iter().all(|&(a, b)| a < b && b < n));

        // No vertex has more than four edges.
        let mut degree = vec![0; n as usize];
        for &(a, b) in &edges {
            degree[a as usize] += 1;
            degree[b as usize] += 1;
        }
        assert!(degree.iter().all(|&d| d <= MAXDEGREE), "{degree:?}");
        assert!(
            degree.iter().filter(|&&d| d > 0).count() >= n as usize - 1,
            "nearly every point is joined up"
        );

        // The solution's points are distinct, inside the area, and at
        // the middles of grid squares.
        let w = coordlimit(n);
        for (i, a) in solution.iter().enumerate() {
            assert_eq!(a.d, 2);
            assert!(
                a.x % 2 == 1 && a.y % 2 == 1 && a.x > 0 && a.x < 2 * w && a.y > 0 && a.y < 2 * w,
                "{a:?}"
            );
            assert!(solution[i + 1..].iter().all(|b| b != a));
        }

        // In the solution no two edges cross and no edge runs through a
        // point.
        let at = |v: i32| solution[v as usize];
        for (i, &e) in edges.iter().enumerate() {
            for &e2 in &edges[i + 1..] {
                assert!(share_point(e, e2) || !cross(at(e.0), at(e.1), at(e2.0), at(e2.1)), "{e:?} {e2:?}");
            }
            for v in 0..n {
                assert!(v == e.0 || v == e.1 || !cross(at(e.0), at(e.1), at(v), at(v)), "{e:?} through {v}");
            }
        }

        // The game starts tangled, and the solution untangles it.
        let s = Untangle::new_game(&p, made.desc.as_bytes());
        assert!(!s.completed && s.crosses.iter().any(|&c| c));
        let solved = play(&s, made.aux.as_deref().unwrap());
        assert!(solved.completed && solved.cheated && solved.just_solved);
        assert!(solved.crosses.iter().all(|&c| !c));
    }

    #[test]
    fn generated_puzzles_are_planar_and_start_tangled() {
        for n in [4, 5, 6, 7, 10, 15, 20, 25, 33, 50] {
            for seed in 0..6 {
                check_generated(n, &format!("gen{seed}"));
            }
        }
        check_generated(120, "large");
        check_generated(300, "larger");
    }

    #[test]
    fn generated_graphs_cannot_take_another_edge() {
        // The generator stops only when no edge can be added, so every
        // pair of unjoined points with room for an edge must be blocked
        // by a crossing or by a point in the way.
        for (n, seed) in [(6, "m0"), (10, "m1"), (25, "m2"), (40, "m3")] {
            let (_, made) = generate(n, seed);
            let edges = parse_edges(&made.desc);
            let solution = parse_points(made.aux.as_deref().unwrap());
            let at = |v: i32| solution[v as usize];
            let degree = |v: i32| edges.iter().filter(|e| e.0 == v || e.1 == v).count() as i32;
            for a in 0..n {
                for b in a + 1..n {
                    if edges.contains(&(a, b)) || degree(a) >= MAXDEGREE || degree(b) >= MAXDEGREE {
                        continue;
                    }
                    let blocked = (0..n).any(|v| v != a && v != b && cross(at(a), at(b), at(v), at(v)))
                        || edges
                            .iter()
                            .any(|&e| !share_point(e, (a, b)) && cross(at(a), at(b), at(e.0), at(e.1)));
                    assert!(blocked, "{n} {seed}: {a}-{b} could have been added");
                }
            }
        }
    }

    #[test]
    fn the_same_seed_gives_the_same_puzzle() {
        let (_, a) = generate(20, "again");
        let (_, b) = generate(20, "again");
        let (_, other) = generate(20, "another");
        assert_eq!(a.desc, b.desc);
        assert_eq!(a.aux, b.aux);
        assert_ne!(a.desc, other.desc);
    }

    // ---- Solving ----

    #[test]
    fn solve_needs_the_stored_solution() {
        let s = game(4, "0-2,1-3");
        assert_eq!(
            Untangle::solve(&s, &s, None).unwrap_err().to_str().unwrap(),
            "Solution not known for this puzzle"
        );
        for bad in [
            "",
            "S",
            "S;P0:1,1/2",
            "S;P1:1,1/2;P0:1,1/2;P2:3,3/2;P3:1,3/2",
            "S;P0:1,1;P1:3,1/2;P2:3,3/2;P3:1,3/2",
        ] {
            assert_eq!(
                Untangle::solve(&s, &s, Some(bad.as_bytes())).unwrap_err().to_str().unwrap(),
                "Internal error: aux_info badly formatted",
                "{bad}"
            );
        }
    }

    #[test]
    fn solve_picks_the_symmetry_nearest_the_current_layout() {
        for (n, seed) in [(6, "s0"), (10, "s1"), (15, "s2"), (25, "s3"), (60, "s4")] {
            let (p, made) = generate(n, seed);
            let aux = made.aux.as_deref().unwrap();
            let s = Untangle::new_game(&p, made.desc.as_bytes());
            let mv = Untangle::solve(&s, &s, Some(aux.as_bytes())).unwrap();
            let solved = play(&s, &mv);
            assert!(solved.completed && solved.cheated, "{n} {seed}");

            // Once there, asking again changes nothing: the layout it is
            // already in is the nearest.
            assert_eq!(Untangle::solve(&s, &solved, Some(aux.as_bytes())).unwrap(), mv);

            // From each mirror image and rotation of the solution, the
            // solver chooses that same image.
            let original = parse_points(aux);
            let w = coordlimit(n);
            for i in 0..8 {
                let m = symmetry(i);
                let image: Vec<Point> = original
                    .iter()
                    .map(|q| {
                        // Doubled coordinates about the doubled centre.
                        let (x, y) = (q.x - w, q.y - w);
                        Point {
                            x: m[0] as i64 * x + m[1] as i64 * y + w,
                            y: m[2] as i64 * x + m[3] as i64 * y + w,
                            d: 2,
                        }
                    })
                    .collect();
                let mut there = s.clone();
                there.pts.clone_from(&image);
                let mv = Untangle::solve(&s, &there, Some(aux.as_bytes())).unwrap();
                assert_eq!(parse_points(&mv), image, "{n} {seed} symmetry {i}");
            }
        }
    }

    #[test]
    fn the_eight_symmetries_are_all_different() {
        let all: Vec<[i32; 4]> = (0..8).map(symmetry).collect();
        for (i, m) in all.iter().enumerate() {
            assert_eq!((m[0] * m[3] - m[1] * m[2]).abs(), 1, "{m:?}");
            assert!(all[i + 1..].iter().all(|o| o != m));
        }
        assert_eq!(symmetry(6), [1, 0, 0, 1], "the identity is among them");
    }

    // ---- Moves ----

    #[test]
    fn moves_are_parsed_strictly() {
        let s = game(4, "0-2,1-3");
        let after = play(&s, "P1:5,7/2");
        assert_eq!(after.pts[1], Point { x: 5, y: 7, d: 2 });
        assert_eq!(after.pts[0], s.pts[0]);
        assert!(!after.cheated && !after.just_solved);
        // Several points at once, with or without the S.
        let after = play(&s, "P0:1,1/2;P3:2,2/2");
        assert_eq!((after.pts[0], after.pts[3]), (Point { x: 1, y: 1, d: 2 }, Point { x: 2, y: 2, d: 2 }));
        let after = play(&s, "S;P0:1,1/2");
        assert!(after.cheated && after.just_solved);
        let after = play(&s, "SP0:1,1/2");
        assert!(after.cheated);
        // The mark of a solve wears off with the next move, but not the
        // record of having cheated.
        let later = play(&after, "P0:1,2/2");
        assert!(later.cheated && !later.just_solved);
        // An empty move is allowed and changes nothing.
        assert_eq!(play(&s, "").pts, s.pts);

        for bad in [
            "S",
            "S;",
            "P4:1,1/2",
            "P-1:1,1/2",
            "P0:1,1/0",
            "P0:1,1/-2",
            "P0:1,1",
            "P0:1/2",
            "X",
            "P0:1,1/2;Q",
            "P0:1,1/2;;P1:1,1/2",
            " P0:1,1/2",
        ] {
            assert!(Untangle::execute_move(&s, bad.as_bytes()).is_none(), "{bad}");
        }
    }

    #[test]
    fn untangling_by_hand_completes_the_game() {
        // Two crossed edges: move one end across.
        let s = game(4, "0-2,1-3");
        assert!(!s.completed);
        // Points sit at the top, right, bottom and left. Swap 1 to the
        // top left so that 1-3 passes left of 0-2... which still crosses
        // nothing only if it clears the vertical 0-2.
        let moved = play(&s, "P1:10,96/64");
        assert!(moved.completed && !moved.cheated);
        assert_eq!(moved.crosses, [false, false]);
        // Completion sticks even if it is tangled again.
        let again = play(&moved, &format!("P1:{},{}/{}", s.pts[1].x, s.pts[1].y, s.pts[1].d));
        assert_eq!(again.crosses, [true, true]);
        assert!(again.completed);

        let mut ui = Untangle::new_ui(Some(&s));
        assert!(Untangle::changed_state(&mut ui, Some(&s), &moved), "an honest finish is celebrated");
        assert!(!Untangle::changed_state(&mut ui, Some(&moved), &again));
        assert_eq!(Untangle::flash_length(&s, &moved, 1, &mut ui), FLASH_TIME);
        assert_eq!(Untangle::flash_length(&moved, &again, 1, &mut ui), 0.0);
        let cheat = play(&s, "S;P1:10,96/64");
        assert_eq!(Untangle::flash_length(&s, &cheat, 1, &mut ui), 0.0);
        assert!(!Untangle::changed_state(&mut ui, Some(&s), &cheat));
    }

    // ---- Touch and keyboard ----

    #[test]
    fn a_touch_picks_up_the_nearest_point_within_reach() {
        let s = game(8, "0-4,2-6");
        let ds = drawstate(&s, 64);
        // Point 0 is at the top of the circle: (128, 19) at this size.
        assert_eq!(s.screen(0, 64), (128, 19));
        assert_eq!(s.point_under_mouse(64, 128, 19), 0);
        assert_eq!(s.point_under_mouse(64, 128, 79), 0, "sixty pixels away is near enough");
        assert_eq!(s.point_under_mouse(64, 128, 128), -1, "the middle is out of reach of all of them");
        assert_eq!(s.point_under_mouse(64, 200, 40), 1, "the nearer of two candidates");
        // At a larger scale the reach is the same number of pixels.
        assert_eq!(s.point_under_mouse(128, 256, 99), -1);
        assert_eq!(s.point_under_mouse(128, 256, 98), 0);

        let mut ui = Untangle::new_ui(Some(&s));
        assert!(matches!(
            Untangle::interpret_move(&s, &mut ui, Some(&ds), 128, 128, ffi::LEFT_BUTTON),
            Move::NoEffect
        ));
        assert_eq!(ui.dragpoint, -1);
        // Dragging and releasing with nothing held does nothing.
        assert!(matches!(
            Untangle::interpret_move(&s, &mut ui, Some(&ds), 10, 10, ffi::LEFT_DRAG),
            Move::NoEffect
        ));
        assert!(matches!(
            Untangle::interpret_move(&s, &mut ui, Some(&ds), 10, 10, ffi::LEFT_RELEASE),
            Move::NoEffect
        ));
        // Without a drawing state there is no scale to work at.
        assert!(matches!(
            Untangle::interpret_move(&s, &mut ui, None, 128, 19, ffi::LEFT_BUTTON),
            Move::Unused
        ));
    }

    #[test]
    fn a_drag_moves_a_point_to_where_it_is_dropped() {
        let s = game(8, "0-4,2-6");
        let ds = drawstate(&s, 64);
        let mut ui = Untangle::new_ui(Some(&s));
        ui.cursorpoint = 3;
        assert!(matches!(
            Untangle::interpret_move(&s, &mut ui, Some(&ds), 130, 25, ffi::LEFT_BUTTON),
            Move::UiUpdate
        ));
        assert_eq!((ui.dragpoint, ui.cursorpoint), (0, -1));
        assert_eq!(ui.newpoint, Point { x: 130, y: 25, d: 64 }, "the point jumps to the finger at once");
        assert!(matches!(
            Untangle::interpret_move(&s, &mut ui, Some(&ds), 60, 70, ffi::LEFT_DRAG),
            Move::UiUpdate
        ));
        assert_eq!(ui.newpoint, Point { x: 60, y: 70, d: 64 });
        // The release position is not used: the last drag position is.
        let mv = made(Untangle::interpret_move(&s, &mut ui, Some(&ds), 61, 71, ffi::LEFT_RELEASE));
        assert_eq!(mv, "P0:60,70/64");
        assert_eq!(ui.dragpoint, -1);
        assert!(ui.just_dragged);

        // The move is not animated, since the point is already there.
        let after = play(&s, &mv);
        Untangle::changed_state(&mut ui, Some(&s), &after);
        assert!(ui.just_moved && !ui.just_dragged);
        assert_eq!(Untangle::anim_length(&s, &after, 1, &mut ui), 0.0);
        // Undoing it later is.
        Untangle::changed_state(&mut ui, Some(&after), &s);
        assert_eq!(Untangle::anim_length(&after, &s, -1, &mut ui), ANIM_TIME);
        assert_eq!(ui.anim_length, ANIM_TIME);
        // And a Solve moves more slowly, in both directions.
        let solved = play(&s, "S;P0:60,70/64");
        assert_eq!(Untangle::anim_length(&s, &solved, 1, &mut ui), SOLVEANIM_TIME);
        assert_eq!(Untangle::anim_length(&solved, &s, -1, &mut ui), SOLVEANIM_TIME);
    }

    #[test]
    fn dropping_a_point_outside_the_area_cancels_the_drag() {
        let s = game(8, "0-4,2-6");
        let ds = drawstate(&s, 64);
        let size = 4 * 64;
        for (x, y, inside) in [
            (-1, 50, false),
            (50, -1, false),
            (size, 50, false),
            (50, size, false),
            (0, 0, true),
            (size - 1, size - 1, true),
        ] {
            let mut ui = Untangle::new_ui(Some(&s));
            Untangle::interpret_move(&s, &mut ui, Some(&ds), 128, 19, ffi::LEFT_BUTTON);
            Untangle::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::LEFT_DRAG);
            let mv = Untangle::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::LEFT_RELEASE);
            assert_eq!(ui.dragpoint, -1, "the drag ends either way");
            if inside {
                assert_eq!(made(mv), format!("P0:{x},{y}/64"));
            } else {
                assert!(matches!(mv, Move::UiUpdate), "{x},{y}");
                assert!(!ui.just_dragged);
            }
        }
    }

    #[test]
    fn snapping_puts_points_at_the_middles_of_grid_squares() {
        // Eight points: a 7 by 7 snapping grid over the 4 by 4 area.
        let s = game(8, "0-4,2-6");
        let ds = drawstate(&s, 64);
        let mut ui = Untangle::new_ui(Some(&s));
        ui.snap_to_grid = true;
        Untangle::interpret_move(&s, &mut ui, Some(&ds), 128, 19, ffi::LEFT_BUTTON);
        assert_eq!(ui.newpoint, Point { x: 7 * 4, y: 4, d: 14 }, "fourth column, first row");
        Untangle::interpret_move(&s, &mut ui, Some(&ds), 255, 0, ffi::LEFT_DRAG);
        assert_eq!(ui.newpoint, Point { x: 13 * 4, y: 4, d: 14 });
        Untangle::interpret_move(&s, &mut ui, Some(&ds), 36, 37, ffi::LEFT_DRAG);
        assert_eq!(ui.newpoint, Point { x: 4, y: 3 * 4, d: 14 }, "squares are 36 and a bit pixels");
        let mv = made(Untangle::interpret_move(&s, &mut ui, Some(&ds), 0, 0, ffi::LEFT_RELEASE));
        assert_eq!(mv, "P0:4,12/14");
        // Any puzzle can be solved on that grid, so no two snapped
        // positions coincide and all are inside.
        let after = play(&s, &mv);
        assert!(after.in_bounds(after.pts[0]));
    }

    #[test]
    fn the_keyboard_chooses_points_by_direction() {
        let s = game(8, "0-4,2-6");
        let ds = drawstate(&s, 64);
        let mut ui = Untangle::new_ui(Some(&s));
        let press = |ui: &mut Ui, button: i32| Untangle::interpret_move(&s, ui, Some(&ds), 0, 0, button);

        // With nothing chosen the arrows start from point 0, at the top.
        assert!(matches!(press(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate));
        assert_eq!(
            ui.cursorpoint, 2,
            "the nearest within 45 degrees of straight down, not the one directly below"
        );
        ui.cursorpoint = -1;
        assert!(matches!(press(&mut ui, ffi::CURSOR_UP), Move::Unused), "nothing is above the top point");
        assert_eq!(ui.cursorpoint, 0, "but the top point is now chosen");
        press(&mut ui, ffi::CURSOR_RIGHT);
        assert_eq!(ui.cursorpoint, 1);
        press(&mut ui, ffi::CURSOR_LEFT);
        assert_eq!(ui.cursorpoint, 0);
        press(&mut ui, ffi::CURSOR_LEFT);
        assert_eq!(ui.cursorpoint, 7);

        // Tab and space go round in number order; Shift goes backwards.
        ui.cursorpoint = -1;
        press(&mut ui, b'\t' as i32);
        assert_eq!(ui.cursorpoint, 0);
        press(&mut ui, b'\t' as i32 | ffi::MOD_SHFT);
        assert_eq!(ui.cursorpoint, 7);
        press(&mut ui, ffi::CURSOR_SELECT2);
        press(&mut ui, ffi::CURSOR_SELECT2);
        assert_eq!(ui.cursorpoint, 1);
        press(&mut ui, ffi::CURSOR_SELECT2 | ffi::MOD_SHFT);
        assert_eq!(ui.cursorpoint, 0);
        assert!(matches!(press(&mut ui, b'x' as i32), Move::Unused));
    }

    #[test]
    fn the_keyboard_carries_a_point_half_a_tile_at_a_time() {
        let s = game(8, "0-4,2-6");
        let ds = drawstate(&s, 64);
        let mut ui = Untangle::new_ui(Some(&s));
        let press = |ui: &mut Ui, button: i32| Untangle::interpret_move(&s, ui, Some(&ds), 0, 0, button);

        // Enter with nothing chosen chooses point 0; again picks it up.
        assert!(matches!(press(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert_eq!((ui.cursorpoint, ui.dragpoint), (0, -1));
        assert!(matches!(press(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert_eq!((ui.cursorpoint, ui.dragpoint), (-1, 0));
        assert_eq!(ui.newpoint, Point { x: 128, y: 19, d: 64 });
        // Tab does nothing while carrying.
        assert!(matches!(press(&mut ui, b'\t' as i32), Move::NoEffect));

        press(&mut ui, ffi::CURSOR_DOWN);
        press(&mut ui, ffi::CURSOR_DOWN);
        press(&mut ui, ffi::CURSOR_LEFT);
        assert_eq!(ui.newpoint, Point { x: 96, y: 83, d: 64 });
        press(&mut ui, ffi::CURSOR_RIGHT);
        press(&mut ui, ffi::CURSOR_UP);
        assert_eq!(ui.newpoint, Point { x: 128, y: 51, d: 64 });
        let mv = made(press(&mut ui, ffi::CURSOR_SELECT));
        assert_eq!(mv, "P0:128,51/64");
        assert_eq!((ui.cursorpoint, ui.dragpoint), (0, -1), "the dropped point stays chosen");

        // Carried off the top, the drop is refused and the point stays
        // where it was.
        press(&mut ui, ffi::CURSOR_SELECT);
        press(&mut ui, ffi::CURSOR_UP);
        assert_eq!(ui.newpoint.y, -13);
        assert!(matches!(press(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate));
        assert_eq!((ui.cursorpoint, ui.dragpoint), (0, -1));
    }

    #[test]
    fn the_cursor_location_follows_the_chosen_or_carried_point() {
        let s = game(8, "0-4,2-6");
        let ds = drawstate(&s, 64);
        let p = Params { n: 8 };
        let mut ui = Untangle::new_ui(Some(&s));
        assert_eq!(Untangle::cursor_location(&ui, &ds, &s, &p), None);
        ui.cursorpoint = 2;
        assert_eq!(Untangle::cursor_location(&ui, &ds, &s, &p), Some((237 - 6, 128 - 6, 13, 13)));
        ui.cursorpoint = -1;
        ui.dragpoint = 2;
        ui.newpoint = Point { x: 40, y: 50, d: 64 };
        assert_eq!(Untangle::cursor_location(&ui, &ds, &s, &p), Some((34, 44, 13, 13)));
    }

    // ---- Preferences and sizes ----

    #[test]
    fn preferences_are_offered() {
        let ui = Untangle::new_ui(None);
        let prefs = Untangle::get_prefs(&ui);
        assert_eq!(prefs.len(), 3);
        assert!(
            matches!(&prefs[0], ConfigItem::Boolean { kw: Some(kw), value: false, .. } if *kw == c"snap-to-grid")
        );
        assert!(
            matches!(&prefs[1], ConfigItem::Boolean { kw: Some(kw), value: false, .. } if *kw == c"show-crossed-edges")
        );
        assert!(
            matches!(&prefs[2], ConfigItem::Choices { kw: Some(kw), selected: 0, .. } if *kw == c"vertex-style")
        );
    }

    #[test]
    fn the_board_is_square_and_grows_with_the_point_count() {
        assert_eq!(Untangle::compute_size(&Params { n: 6 }, 64, None), (256, 256));
        assert_eq!(Untangle::compute_size(&Params { n: 10 }, 64, None), (320, 320));
        assert_eq!(Untangle::compute_size(&Params { n: 25 }, 20, None), (160, 160));
        assert_eq!(Untangle::compute_size(&Params { n: 1000 }, 10, None), (540, 540));
    }

    #[test]
    fn copies_of_a_state_share_the_edge_list() {
        let s = game(8, "0-4,2-6");
        let t = play(&s, "P0:1,1/2");
        assert!(Rc::ptr_eq(&s.edges, &t.edges));
    }
}
