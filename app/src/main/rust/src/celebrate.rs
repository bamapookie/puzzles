//! Celebrations: the scene a puzzle plays over its finished board.
//!
//! These are the app's own; the original has nothing like them. When a
//! game is finished by play, and the app has asked for what only it
//! shows (`ffi::APP_EXTRAS_ON`), the mid-end plays the puzzle's scene:
//! on every frame it has the board drawn afresh and then calls the
//! scene to draw over it, with the time since the scene began. When the
//! scene's time is up its last frame stays, until the next key or touch
//! takes it away and shows the finished board as it is.
//!
//! A scene is drawn with the puzzle's own drawing functions and a
//! palette of its own (`PARTY` and what follows it), which the app
//! supplies past every puzzle's colours; `assets/palette_roles.json`
//! says what they are. This module is the kit the scenes share: things
//! that fly, fall, burst and drift, all worked out from the time alone,
//! so that any frame can be drawn without the ones before it.

use crate::ffi::{drawing, game_drawstate, game_state, game_ui};
use crate::game::Drawing;
use crate::sys;
use core::ffi::CStr;

/// A puzzle's celebration.
pub struct Scene {
    /// The puzzle's name, as in its `game` structure.
    pub name: &'static CStr,
    /// How long the scene runs for this finished game, in seconds.
    pub length: unsafe fn(state: *const game_state) -> f32,
    /// Whether the scene plays as well when a move leaves the game like
    /// this, finished or not (Mines, when a mine goes off).
    pub also: Option<unsafe fn(state: *const game_state) -> bool>,
    /// Draws the scene at `t` seconds, over the board just drawn.
    pub draw: unsafe fn(
        dr: *mut drawing,
        ds: *const game_drawstate,
        state: *const game_state,
        ui: *const game_ui,
        t: f32,
    ),
}

/// Makes a [`Scene`] from a puzzle's own types: `length(&State) -> f32`
/// and `draw(&mut Drawing, &DrawState, &State, &Ui, f32)`.
#[macro_export]
macro_rules! scene {
    ($name:expr, $state:ty, $ds:ty, $ui:ty, $length:path, $draw:path) => {
        $crate::scene!(@make $name, $state, $ds, $ui, $length, $draw, None)
    };
    ($name:expr, $state:ty, $ds:ty, $ui:ty, $length:path, $draw:path, $also:path) => {
        $crate::scene!(@make $name, $state, $ds, $ui, $length, $draw, {
            unsafe fn also(state: *const $crate::ffi::game_state) -> bool {
                // SAFETY: the mid-end passes this puzzle's own state.
                unsafe { $also(&*(state as *const $state)) }
            }
            Some(also)
        })
    };
    (@make $name:expr, $state:ty, $ds:ty, $ui:ty, $length:path, $draw:path, $also:expr) => {
        $crate::celebrate::Scene {
            name: $name,
            also: $also,
            length: {
                unsafe fn length(state: *const $crate::ffi::game_state) -> f32 {
                    // SAFETY: the mid-end passes this puzzle's own state.
                    unsafe { $length(&*(state as *const $state)) }
                }
                length
            },
            draw: {
                unsafe fn draw(
                    dr: *mut $crate::ffi::drawing,
                    ds: *const $crate::ffi::game_drawstate,
                    state: *const $crate::ffi::game_state,
                    ui: *const $crate::ffi::game_ui,
                    t: f32,
                ) {
                    // SAFETY: the mid-end passes its drawing, and this
                    // puzzle's own drawstate, state and UI.
                    unsafe {
                        $draw(
                            &mut $crate::game::Drawing::from_raw(dr),
                            &*(ds as *const $ds),
                            &*(state as *const $state),
                            &*(ui as *const $ui),
                            t,
                        )
                    }
                }
                draw
            },
        }
    };
}

/// Every puzzle that has a scene.
static SCENES: &[&Scene] = &[
    &crate::puzzles::mosaic::SCENE,
    &crate::puzzles::blackbox::SCENE,
    &crate::puzzles::guess::SCENE,
    &crate::puzzles::inertia::SCENE,
    &crate::puzzles::magnets::SCENE,
    &crate::puzzles::pattern::SCENE,
    &crate::puzzles::unequal::SCENE,
    &crate::puzzles::untangle::SCENE,
    &crate::puzzles::pegs::SCENE,
    &crate::puzzles::flip::SCENE,
    &crate::puzzles::cube::SCENE,
    &crate::puzzles::twiddle::SCENE,
    &crate::puzzles::sixteen::SCENE,
    &crate::puzzles::fifteen::SCENE,
    &crate::puzzles::galaxies::SCENE,
    &crate::puzzles::map::SCENE,
    &crate::puzzles::filling::SCENE,
    &crate::puzzles::unruly::SCENE,
    &crate::puzzles::singles::SCENE,
    &crate::puzzles::range::SCENE,
    &crate::puzzles::dominosa::SCENE,
    &crate::puzzles::palisade::SCENE,
    &crate::puzzles::slant::SCENE,
    &crate::puzzles::bridges::SCENE,
    &crate::puzzles::netslide::SCENE,
    &crate::puzzles::rect::SCENE,
    &crate::puzzles::solo::SCENE,
    &crate::puzzles::keen::SCENE,
    &crate::puzzles::flood::SCENE,
    &crate::puzzles::signpost::SCENE,
    &crate::puzzles::loopy::SCENE,
    &crate::puzzles::lightup::SCENE,
    &crate::puzzles::mines::SCENE,
    &crate::puzzles::net::SCENE,
    &crate::puzzles::pearl::SCENE,
    &crate::puzzles::samegame::SCENE,
    &crate::puzzles::tents::SCENE,
    &crate::puzzles::towers::SCENE,
    &crate::puzzles::tracks::SCENE,
    &crate::puzzles::undead::SCENE,
];

/// The scene of the puzzle called `name`, if it has one.
pub fn scene_for(name: &CStr) -> Option<&'static Scene> {
    SCENES.iter().copied().find(|s| s.name == name)
}

/// The first of the colours the app supplies for scenes, the same for
/// every puzzle: far past any puzzle's own.
pub const PARTY: i32 = 200;
pub const WHITE: i32 = PARTY;
pub const BLACK: i32 = PARTY + 1;
pub const GOLD: i32 = PARTY + 2;
pub const RED: i32 = PARTY + 3;
pub const ORANGE: i32 = PARTY + 4;
pub const GREEN: i32 = PARTY + 5;
pub const BLUE: i32 = PARTY + 6;
pub const PURPLE: i32 = PARTY + 7;
pub const SKY: i32 = PARTY + 8;
pub const PINK: i32 = PARTY + 9;
/// Smoke, stone and dust: a mid grey and a pale one.
pub const GREY: i32 = PARTY + 10;
pub const PALE: i32 = PARTY + 11;
pub const WOOD: i32 = PARTY + 12;
pub const NIGHT: i32 = PARTY + 13;
/// The board's own background and ink, whatever the puzzle calls them.
pub const GROUND: i32 = PARTY + 14;
pub const INK: i32 = PARTY + 15;
/// What a finished line, wire or track turns as the scene passes along
/// it, and a tint of it for whole squares.
pub const VICTORY: i32 = PARTY + 16;
pub const TINT: i32 = PARTY + 17;
/// How many there are.
pub const PARTY_COLOURS: i32 = 18;

/// The bright ones, for confetti and fireworks.
pub const BRIGHT: [i32; 8] = [GOLD, RED, ORANGE, GREEN, BLUE, PURPLE, SKY, PINK];

/// `t` as a fraction of the way from `from` to `to`, kept within 0 to 1.
pub fn phase(t: f32, from: f32, to: f32) -> f32 {
    if to <= from {
        return if t >= to { 1.0 } else { 0.0 };
    }
    ((t - from) / (to - from)).clamp(0.0, 1.0)
}

/// Starts fast and settles: for things that arrive.
pub fn ease_out(p: f32) -> f32 {
    1.0 - (1.0 - p) * (1.0 - p)
}

/// Starts slowly: for things that fall or leave.
pub fn ease_in(p: f32) -> f32 {
    p * p
}

/// A number from 0 up to 1 that is always the same for the same `seed`
/// and `n`: scenes have no memory, so what looks random is worked out.
pub fn chance(seed: u32, n: u32) -> f32 {
    let mut x = seed.wrapping_mul(0x9E37_79B9).wrapping_add(n.wrapping_mul(0x85EB_CA6B)) ^ 0x2545_F491;
    x ^= x >> 15;
    x = x.wrapping_mul(0x2C1B_3C6D);
    x ^= x >> 12;
    x = x.wrapping_mul(0x297A_2D39);
    x ^= x >> 15;
    (x >> 8) as f32 / (1u32 << 24) as f32
}

pub fn sin(a: f32) -> f32 {
    unsafe { sys::sinf(a) }
}

pub fn cos(a: f32) -> f32 {
    unsafe { sys::cosf(a) }
}

pub const TURN: f32 = core::f32::consts::TAU;

/// A filled shape given as points about (`cx`, `cy`), each a pair of
/// fractions of `size`, turned by `angle` (in radians, clockwise on the
/// screen).
pub fn shape(
    dr: &mut Drawing,
    cx: f32,
    cy: f32,
    size: f32,
    angle: f32,
    points: &[(f32, f32)],
    fill: i32,
    outline: i32,
) {
    let (s, c) = (sin(angle), cos(angle));
    let mut coords = alloc::vec::Vec::with_capacity(points.len() * 2);
    for &(px, py) in points {
        coords.push((cx + size * (px * c - py * s)) as i32);
        coords.push((cy + size * (px * s + py * c)) as i32);
    }
    dr.polygon(&coords, fill, outline);
}

/// A star of five points, `r` from centre to tip.
pub fn star(dr: &mut Drawing, cx: f32, cy: f32, r: f32, angle: f32, colour: i32) {
    let mut points = [(0.0, 0.0); 10];
    for (i, p) in points.iter_mut().enumerate() {
        let a = TURN * i as f32 / 10.0 - TURN / 4.0;
        let reach = if i % 2 == 0 { 1.0 } else { 0.42 };
        *p = (reach * cos(a), reach * sin(a));
    }
    shape(dr, cx, cy, r, angle, &points, colour, colour);
}

/// A firework at (`cx`, `cy`): `n` sparks flying out to `reach` and
/// falling a little as they fade, `p` of the way through its life.
pub fn burst(dr: &mut Drawing, cx: f32, cy: f32, reach: f32, p: f32, n: u32, seed: u32, colour: i32) {
    if p <= 0.0 || p >= 1.0 {
        return;
    }
    let out = ease_out(p);
    let size = (reach * 0.09 * (1.0 - p)).max(1.0);
    for i in 0..n {
        let a = TURN * (i as f32 + chance(seed, i) * 0.7) / n as f32;
        let far = reach * out * (0.55 + 0.45 * chance(seed, i + 100));
        let x = cx + far * cos(a);
        let y = cy + far * sin(a) + reach * 0.35 * p * p;
        dr.circle(x as i32, y as i32, size as i32, colour, colour);
    }
}

/// A puff of smoke or dust at (`cx`, `cy`), `size` across at its
/// largest: it swells, rises and thins away as `p` goes from 0 to 1.
pub fn puff(dr: &mut Drawing, cx: f32, cy: f32, size: f32, p: f32, seed: u32, colour: i32) {
    if p <= 0.0 || p >= 1.0 {
        return;
    }
    let grow = ease_out(p);
    for i in 0..5 {
        let a = TURN * (i as f32 + chance(seed, i)) / 5.0;
        let far = size * 0.32 * grow;
        let r = size * 0.24 * (1.0 - p) * (0.7 + 0.6 * chance(seed, i + 50));
        if r >= 1.0 {
            let (x, y) = (cx + far * cos(a), cy + far * sin(a) - size * 0.3 * grow);
            dr.circle(x as i32, y as i32, r as i32, colour, colour);
        }
    }
}

/// Confetti falling over the rectangle given: `n` pieces, each let go
/// at its own moment in the first `spread` seconds and taking `fall`
/// seconds to come down. `t` is the time since the first was let go.
#[allow(clippy::too_many_arguments)]
pub fn confetti(
    dr: &mut Drawing,
    x: f32,
    y: f32,
    w: f32,
    h: f32,
    t: f32,
    spread: f32,
    fall: f32,
    n: u32,
    seed: u32,
) {
    let size = (w.min(h) / 40.0).max(2.0);
    for i in 0..n {
        let p = (t - spread * chance(seed, i)) / fall;
        if p <= 0.0 || p >= 1.0 {
            continue;
        }
        let sway = size * 3.0 * sin(TURN * (p * 2.0 + chance(seed, i + 300)));
        let px = x + w * chance(seed, i + 100) + sway;
        let py = y - size + (h + 2.0 * size) * p;
        let colour = BRIGHT[(chance(seed, i + 200) * BRIGHT.len() as f32) as usize % BRIGHT.len()];
        let a = TURN * (p * 3.0 + chance(seed, i + 400));
        shape(dr, px, py, size, a, &[(-1.0, -0.5), (1.0, -0.5), (1.0, 0.5), (-1.0, 0.5)], colour, colour);
    }
}

/// A way across the board for something to travel: straight runs from
/// each point to the next.
pub struct Path {
    points: alloc::vec::Vec<(f32, f32)>,
    /// How far along the path each point is.
    along: alloc::vec::Vec<f32>,
}

impl Path {
    pub fn new(points: alloc::vec::Vec<(f32, f32)>) -> Path {
        let mut along = alloc::vec![0.0f32; points.len()];
        for i in 1..points.len() {
            let (dx, dy) = (points[i].0 - points[i - 1].0, points[i].1 - points[i - 1].1);
            along[i] = along[i - 1] + unsafe { sys::sqrt((dx * dx + dy * dy) as f64) as f32 };
        }
        Path { points, along }
    }

    /// Whether there is nowhere to go.
    pub fn is_empty(&self) -> bool {
        self.points.len() < 2
    }

    /// The length of the whole path.
    pub fn total(&self) -> f32 {
        self.along.last().copied().unwrap_or(0.0)
    }

    /// Draws the path from `from` to `to` along it as a line `thick`
    /// wide with round joints, `offset` to the right of the way it goes
    /// (0 for the path itself; a pair of rails is one each side).
    pub fn trace(&self, dr: &mut Drawing, from: f32, to: f32, offset: f32, thick: f32, colour: i32) {
        let (from, to) = (from.max(0.0), to.min(self.total()));
        if self.is_empty() || to <= from {
            return;
        }
        let aside = |s: f32| {
            let (x, y, a) = self.place(s);
            (x - offset * sin(a), y + offset * cos(a))
        };
        // The corners between `from` and `to`, and the two ends. Each
        // run is drawn from just after one to just before the next, so
        // that it faces the way of its own run.
        let mut stops = alloc::vec![from];
        stops.extend(self.along.iter().copied().filter(|&s| s > from && s < to));
        stops.push(to);
        let nudge = 0.001 * self.total();
        let r = (thick / 2.0) as i32;
        for pair in stops.windows(2) {
            if pair[1] - pair[0] <= 2.0 * nudge {
                continue;
            }
            let (ax, ay) = aside(pair[0] + nudge);
            let (bx, by) = aside(pair[1] - nudge);
            dr.thick_line(thick, ax, ay, bx, by, colour);
            if r >= 1 {
                dr.circle(ax as i32, ay as i32, r, colour, colour);
                dr.circle(bx as i32, by as i32, r, colour, colour);
            }
        }
    }

    /// Where something `s` along the path is, and the angle it faces.
    pub fn place(&self, s: f32) -> (f32, f32, f32) {
        let n = self.points.len();
        if n < 2 {
            let (x, y) = self.points.first().copied().unwrap_or((0.0, 0.0));
            return (x, y, 0.0);
        }
        let s = s.clamp(0.0, self.total());
        let i = (1..n - 1).find(|&i| self.along[i] >= s).unwrap_or(n - 1);
        let (a, b) = (self.points[i - 1], self.points[i]);
        let span = self.along[i] - self.along[i - 1];
        let f = if span > 0.0 { (s - self.along[i - 1]) / span } else { 0.0 };
        let angle = unsafe { sys::atan2((b.1 - a.1) as f64, (b.0 - a.0) as f64) as f32 };
        (a.0 + (b.0 - a.0) * f, a.1 + (b.1 - a.1) * f, angle)
    }
}

/// A twinkle at (`cx`, `cy`): four thin rays that open to `r` and close
/// again as `p` goes from 0 to 1.
pub fn glint(dr: &mut Drawing, cx: f32, cy: f32, r: f32, p: f32, colour: i32) {
    if p <= 0.0 || p >= 1.0 {
        return;
    }
    let reach = r * (1.0 - (2.0 * p - 1.0) * (2.0 * p - 1.0));
    const RAYS: [(f32, f32); 8] = [
        (0.0, -1.0),
        (0.16, -0.16),
        (1.0, 0.0),
        (0.16, 0.16),
        (0.0, 1.0),
        (-0.16, 0.16),
        (-1.0, 0.0),
        (-0.16, -0.16),
    ];
    if reach >= 1.5 {
        shape(dr, cx, cy, reach, 0.0, &RAYS, colour, colour);
    }
}

/// A flame standing on (`cx`, `base`), `size` tall: it flickers with `t`.
pub fn flame(dr: &mut Drawing, cx: f32, base: f32, size: f32, t: f32, seed: u32) {
    let lick = 0.12 * sin(TURN * (t * 3.1 + chance(seed, 0)));
    let tall = 0.85 + 0.15 * sin(TURN * (t * 4.3 + chance(seed, 1)));
    let outer =
        [(-0.38, 0.0), (-0.42, -0.35), (-0.12, -0.55), (lick, -tall), (0.2, -0.5), (0.42, -0.3), (0.36, 0.0)];
    shape(dr, cx, base, size, 0.0, &outer, ORANGE, ORANGE);
    let inner = [(-0.2, 0.0), (-0.2, -0.25), (lick * 0.5, -tall * 0.55), (0.2, -0.22), (0.18, 0.0)];
    shape(dr, cx, base, size, 0.0, &inner, GOLD, GOLD);
}

/// A crescent moon about (`cx`, `cy`), `r` in radius, its horns to the
/// right.
pub fn crescent(dr: &mut Drawing, cx: f32, cy: f32, r: f32, colour: i32) {
    let mut points = [(0.0, 0.0); 22];
    for i in 0..11 {
        // Round the outside from the top horn to the bottom one, and
        // back up a shallower curve inside.
        let a = TURN * (0.2 + 0.6 * i as f32 / 10.0);
        points[i] = (cos(a), sin(a));
        let b = TURN * (0.7 - 0.4 * i as f32 / 10.0);
        points[11 + i] = (0.6 + 0.992 * cos(b), 0.992 * sin(b));
    }
    shape(dr, cx, cy, r, 0.0, &points, colour, colour);
}

/// A square of the board marked as right: a rounded ring in the victory
/// colour just inside it, which lands `since` seconds after its moment
/// (nothing before it) and stays; with `sparkle`, a glint as it lands.
pub fn mark(dr: &mut Drawing, left: i32, top: i32, ts: i32, since: f32, sparkle: bool) {
    if since <= 0.0 || ts < 6 {
        return;
    }
    // It comes in a little large and settles.
    let settle = ease_out(phase(since, 0.0, 0.2));
    let inset = ((ts as f32) * (0.02 + 0.08 * settle)) as i32;
    let thick = (ts / 12).max(2);
    dr.frame(left + inset, top + inset, ts - 2 * inset, ts - 2 * inset, thick, VICTORY);
    if sparkle {
        let (cx, cy) = (left as f32 + ts as f32 / 2.0, top as f32 + ts as f32 / 2.0);
        glint(dr, cx, cy, ts as f32 * 0.8, since / 0.6, GOLD);
    }
}
