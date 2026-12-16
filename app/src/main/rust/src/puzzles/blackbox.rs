//! Black Box: find the hidden balls by firing lasers into the box and
//! watching where they come out.
//!
//! Ported from `blackbox.c` in Simon Tatham's Portable Puzzle Collection.
//!
//! Terminology:
//!
//! The 'arena' is the inner area where the balls are placed. This is
//! indexed from (0,0) to (w-1,h-1) but its offset in the grid is (1,1).
//!
//! The 'range' (firing range) is the bit around the edge where the lasers
//! are fired from. This is indexed from 0 to 2*(w+h) - 1, starting at the
//! top left ((1,0) on the grid) and moving clockwise.
//!
//! The 'grid' is just the big array containing arena and range; its four
//! corners are unused.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, bin2hex, digits, hex2bin, obfuscate_bitmap, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;

const PREFERRED_TILE_SIZE: i32 = 32;
const FLASH_FRAME: f32 = 0.2;
const CUR_ANIM: f32 = 0.2;

const COL_BACKGROUND: i32 = 0;
const COL_COVER: i32 = 1;
const COL_LOCK: i32 = 2;
const COL_TEXT: i32 = 3;
const COL_FLASHTEXT: i32 = 4;
const COL_HIGHLIGHT: i32 = 5;
const COL_LOWLIGHT: i32 = 6;
const COL_GRID: i32 = 7;
const COL_BALL: i32 = 8;
const COL_BALL_REVEALED: i32 = 9;
const COL_WRONG: i32 = 10;
const COL_BUTTON: i32 = 11;
const COL_CURSOR: i32 = 12;
const NCOLOURS: usize = 13;

const BALL_CORRECT: u32 = 0x01;
const BALL_GUESS: u32 = 0x02;
const BALL_LOCK: u32 = 0x04;

const LASER_FLAGMASK: u32 = 0x1f800;
const LASER_OMITTED: u32 = 0x0800;
const LASER_REFLECT: u32 = 0x1000;
const LASER_HIT: u32 = 0x2000;
const LASER_WRONG: u32 = 0x4000;
const LASER_FLASHED: u32 = 0x8000;
const LASER_EMPTY: u32 = !0;

/// Needs to be disjoint from both the ball and the laser flags.
const FLAG_CURSOR: u32 = 0x10000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
    pub minballs: i32,
    pub maxballs: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    w: i32,
    h: i32,
    minballs: i32,
    maxballs: i32,
    nballs: i32,
    nlasers: i32,
    /// (w+2) by (h+2), to allow for the laser firing range.
    grid: Vec<u32>,
    /// One per laser.
    exits: Vec<u32>,
    /// Number of the next laser to be fired.
    laserno: u32,
    nguesses: i32,
    nright: i32,
    nwrong: i32,
    nmissed: i32,
    reveal: bool,
    justwrong: bool,
}

pub struct Ui {
    flash_laserno: i32,
    errors: i32,
    newmove: bool,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    /// 0 = never, 1 = always, 2 = if animating.
    flash_laser: i32,
}

pub struct DrawState {
    tilesize: i32,
    crad: i32,
    rrad: i32,
    w: i32,
    /// As the game state's grid.
    grid: Vec<u32>,
    started: bool,
    reveal: bool,
    isflash: bool,
    flash_laserno: i32,
}

impl DrawState {
    fn todraw(&self, x: i32) -> i32 {
        self.tilesize * x + self.tilesize / 2
    }
    fn fromdraw(&self, x: i32) -> i32 {
        (x + self.tilesize / 2) / self.tilesize - 1
    }
    fn at(&mut self, x: i32, y: i32) -> &mut u32 {
        &mut self.grid[(y * (self.w + 2) + x) as usize]
    }
}

const PRESETS: [Params; 5] = [
    Params { w: 5, h: 5, minballs: 3, maxballs: 3 },
    Params { w: 8, h: 8, minballs: 5, maxballs: 5 },
    Params { w: 8, h: 8, minballs: 3, maxballs: 6 },
    Params { w: 10, h: 10, minballs: 5, maxballs: 5 },
    Params { w: 10, h: 10, minballs: 4, maxballs: 10 },
];

// These numbers are used as array indexes.
const DIR_UP: i32 = 0;
const DIR_RIGHT: i32 = 1;
const DIR_DOWN: i32 = 2;
const DIR_LEFT: i32 = 3;

const OFFSETS: [(i32, i32); 4] = [(0, -1), (1, 0), (0, 1), (-1, 0)];

/// Moves one step in direction `o`, which may be out of range either way.
fn offset(gx: &mut i32, gy: &mut i32, o: i32) {
    let (dx, dy) = OFFSETS[o.rem_euclid(4) as usize];
    *gx += dx;
    *gy += dy;
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Look {
    Left,
    Forward,
    Right,
}

impl State {
    fn at(&self, x: i32, y: i32) -> u32 {
        self.grid[(y * (self.w + 2) + x) as usize]
    }

    fn at_mut(&mut self, x: i32, y: i32) -> &mut u32 {
        &mut self.grid[(y * (self.w + 2) + x) as usize]
    }

    fn rangecheck(&self, x: i64) -> bool {
        x >= 0 && x < self.nlasers as i64
    }

    fn can_reveal(&self) -> bool {
        self.nguesses >= self.minballs && self.nguesses <= self.maxballs && !self.reveal && !self.justwrong
    }

    /// The grid square and inward direction of a laser.
    fn range2grid(&self, rangeno: i32) -> Option<(i32, i32, i32)> {
        let mut rangeno = rangeno;
        if rangeno < 0 {
            return None;
        }

        if rangeno < self.w {
            // Top row; from (1,0) to (w,0).
            return Some((rangeno + 1, 0, DIR_DOWN));
        }
        rangeno -= self.w;
        if rangeno < self.h {
            // RHS; from (w+1, 1) to (w+1, h).
            return Some((self.w + 1, rangeno + 1, DIR_LEFT));
        }
        rangeno -= self.h;
        if rangeno < self.w {
            // Bottom row; from (1, h+1) to (w, h+1); counts backwards.
            return Some((self.w - rangeno, self.h + 1, DIR_UP));
        }
        rangeno -= self.w;
        if rangeno < self.h {
            // LHS; from (0, 1) to (0, h); counts backwards.
            return Some((0, self.h - rangeno, DIR_RIGHT));
        }
        None
    }

    /// The laser at a grid square, if it is in the firing range.
    fn grid2range(&self, x: i32, y: i32) -> Option<i32> {
        let (x1, y1) = (self.w + 1, self.h + 1);

        if x > 0 && x < x1 && y > 0 && y < y1 {
            return None; // in arena
        }
        if x < 0 || x > x1 || y < 0 || y > y1 {
            return None; // outside grid
        }
        if (x == 0 || x == x1) && (y == 0 || y == y1) {
            return None; // one of 4 corners
        }

        Some(if y == 0 {
            x - 1 // top line
        } else if x == x1 {
            y - 1 + self.w // RHS
        } else if y == y1 {
            (self.w - x) + self.w + self.h // bottom, counting backwards
        } else {
            (self.h - y) + self.w + self.w + self.h // LHS, counting backwards
        })
    }

    /// Given a position and a direction, checks whether we can see a ball
    /// in front of us, or to our front-left or front-right.
    fn isball(&self, gx: i32, gy: i32, direction: i32, lookwhere: Look) -> bool {
        let (mut gx, mut gy) = (gx, gy);
        offset(&mut gx, &mut gy, direction);
        match lookwhere {
            Look::Left => offset(&mut gx, &mut gy, direction - 1),
            Look::Right => offset(&mut gx, &mut gy, direction + 1),
            Look::Forward => {}
        }

        // If we're off the grid (into the firing range) there's never a
        // ball.
        if gx < 1 || gy < 1 || gx > self.w || gy > self.h {
            return false;
        }

        self.at(gx, gy) & BALL_CORRECT != 0
    }

    /// Where a laser fired from (x, y) ends up: `LASER_HIT`,
    /// `LASER_REFLECT`, or the number of the laser it comes out at.
    fn fire_laser_internal(&self, x: i32, y: i32, direction: i32) -> u32 {
        let (mut x, mut y, mut direction) = (x, y, direction);
        let lno = self.grid2range(x, y).expect("laser not in range");

        // Deal with strange initial reflection rules (that stop you
        // turning down the laser range).

        // Instant hit is prioritised over instant reflection; upstream
        // could not find a definite rule for this.
        if self.isball(x, y, direction, Look::Forward) {
            return LASER_HIT;
        }

        if self.isball(x, y, direction, Look::Left) || self.isball(x, y, direction, Look::Right) {
            return LASER_REFLECT;
        }
        // Move us onto the grid.
        offset(&mut x, &mut y, direction);

        loop {
            if let Some(exitno) = self.grid2range(x, y) {
                return if lno == exitno { LASER_REFLECT } else { exitno as u32 };
            }
            // Paranoia. This obviously should never happen.
            assert!(self.at(x, y) & BALL_CORRECT == 0);

            if self.isball(x, y, direction, Look::Forward) {
                // We're facing a ball; send back a reflection.
                return LASER_HIT;
            }

            if self.isball(x, y, direction, Look::Left) {
                // Ball to our left; rotate clockwise and look again.
                direction = (direction + 1) % 4;
                continue;
            }
            if self.isball(x, y, direction, Look::Right) {
                // Ball to our right; rotate anti-clockwise and look again.
                direction = (direction + 3) % 4;
                continue;
            }
            // Otherwise, we have no balls ahead of us so just move one
            // step.
            offset(&mut x, &mut y, direction);
        }
    }

    fn laser_exit(&self, entryno: i32) -> u32 {
        let (x, y, direction) = self.range2grid(entryno).expect("bad laser");
        self.fire_laser_internal(x, y, direction)
    }

    fn fire_laser(&mut self, entryno: i32) {
        let (x, y, direction) = self.range2grid(entryno).expect("bad laser");
        let exitno = self.fire_laser_internal(x, y, direction);

        if exitno == LASER_HIT || exitno == LASER_REFLECT {
            self.exits[entryno as usize] = exitno;
            *self.at_mut(x, y) = exitno;
        } else {
            let newno = self.laserno;
            self.laserno += 1;
            let (xend, yend, _) = self.range2grid(exitno as i32).expect("bad exit");
            *self.at_mut(x, y) = newno;
            *self.at_mut(xend, yend) = newno;
            self.exits[entryno as usize] = exitno;
            self.exits[exitno as usize] = entryno as u32;
        }
    }

    /// A copy in which the player's guesses are the real balls.
    fn with_guesses_as_balls(&self) -> State {
        let mut guesses = self.clone();
        for x in 1..=self.w {
            for y in 1..=self.h {
                let square = guesses.at_mut(x, y);
                *square &= !BALL_CORRECT;
                if *square & BALL_GUESS != 0 {
                    *square |= BALL_CORRECT;
                }
            }
        }
        guesses
    }

    /// A random number below `n` that depends only on the grid, so that
    /// repeating the same marking gives the same answer instead of a
    /// different one.
    fn pick(&self, n: u32) -> u32 {
        let seed: Vec<u8> = self.grid.iter().flat_map(|v| v.to_ne_bytes()).collect();
        RandomState::new(&seed).upto(n as _) as u32
    }

    /// Checks that the guessed balls in the state match up with the real
    /// balls for all possible lasers (i.e. not just the ones that the
    /// player might have already guessed). This is required because any
    /// layout with more than 4 balls might have multiple valid solutions.
    /// Returns true for a 'correct' (i.e. consistent) layout.
    fn check_guesses(&mut self, cagey: bool) -> bool {
        if cagey {
            // First, check that each laser the player has already fired is
            // consistent with the layout. If not, show them one error
            // they've made and reveal no further information.
            //
            // Failing that, check to see whether the player would have
            // been able to fire any laser which distinguished the real
            // solution from their guess. If so, show them one such laser
            // and reveal no further information.
            let guesses = self.with_guesses_as_balls();

            let contradicts = |i: i32| {
                guesses.exits[i as usize] != LASER_EMPTY && guesses.exits[i as usize] != guesses.laser_exit(i)
            };
            let n = (0..guesses.nlasers).filter(|&i| contradicts(i)).count() as u32;
            if n > 0 {
                // At least one of the player's existing lasers contradicts
                // their ball placement. Pick a random one, highlight it,
                // and return.
                let n = guesses.pick(n);
                let i = (0..guesses.nlasers).filter(|&i| contradicts(i)).nth(n as usize).unwrap();
                self.exits[i as usize] |= LASER_WRONG;
                let tmp = self.laser_exit(i);
                if self.rangecheck(tmp as i32 as i64) {
                    self.exits[tmp as usize] |= LASER_WRONG;
                }
                self.justwrong = true;
                return false;
            }

            let would_differ = |state: &State, i: i32| {
                guesses.exits[i as usize] == LASER_EMPTY && state.laser_exit(i) != guesses.laser_exit(i)
            };
            let n = (0..guesses.nlasers).filter(|&i| would_differ(self, i)).count() as u32;
            if n > 0 {
                // At least one of the player's unfired lasers would
                // demonstrate their ball placement to be wrong. Pick a
                // random one, highlight it, and return.
                let n = guesses.pick(n);
                let i = (0..guesses.nlasers).filter(|&i| would_differ(self, i)).nth(n as usize).unwrap();
                self.fire_laser(i);
                self.exits[i as usize] |= LASER_OMITTED;
                let tmp = self.laser_exit(i);
                if self.rangecheck(tmp as i32 as i64) {
                    self.exits[tmp as usize] |= LASER_OMITTED;
                }
                self.justwrong = true;
                return false;
            }
        }

        // Duplicate the state (to solution), and clear out its lasers.
        let mut solution = self.clone();
        for i in 0..solution.nlasers {
            let (x, y, _) = solution.range2grid(i).expect("bad laser");
            *solution.at_mut(x, y) = 0;
            solution.exits[i as usize] = LASER_EMPTY;
        }

        // Duplicate solution to guess, with the guesses as its balls.
        let mut guesses = solution.with_guesses_as_balls();

        // For each laser (on both game states), fire it if it hasn't been
        // fired.
        for i in 0..solution.nlasers {
            if solution.exits[i as usize] == LASER_EMPTY {
                solution.fire_laser(i);
            }
            if guesses.exits[i as usize] == LASER_EMPTY {
                guesses.fire_laser(i);
            }
        }

        // Check each game state's laser against the other; if any differ,
        // the layouts are not equivalent.
        let mut ret = true;
        for i in 0..solution.nlasers {
            let (x, y, _) = solution.range2grid(i).expect("bad laser");
            let iu = i as usize;

            if solution.exits[iu] != guesses.exits[iu] {
                // If the original state didn't have this shot fired, and
                // it would be wrong between the guess and the solution,
                // add it.
                if self.exits[iu] == LASER_EMPTY {
                    self.exits[iu] = solution.exits[iu];
                    if self.exits[iu] == LASER_REFLECT || self.exits[iu] == LASER_HIT {
                        *self.at_mut(x, y) = self.exits[iu];
                    } else {
                        // Add a new shot, incrementing state's laser count.
                        let newno = self.laserno;
                        self.laserno += 1;
                        let (ex, ey, _) = self.range2grid(self.exits[iu] as i32).expect("bad exit");
                        *self.at_mut(x, y) = newno;
                        *self.at_mut(ex, ey) = newno;
                    }
                    self.exits[iu] |= LASER_OMITTED;
                } else {
                    self.exits[iu] |= LASER_WRONG;
                }
                ret = false;
            }
        }

        if ret && self.nguesses >= self.minballs && self.nguesses <= self.maxballs {
            // Fix up the original state so the 'correct' balls end up
            // matching the guesses, as we've just proved that they were
            // equivalent.
            for x in 1..=self.w {
                for y in 1..=self.h {
                    let square = self.at_mut(x, y);
                    if *square & BALL_GUESS != 0 {
                        *square |= BALL_CORRECT;
                    } else {
                        *square &= !BALL_CORRECT;
                    }
                }
            }
        }

        // Fill in nright and nwrong.
        self.nright = 0;
        self.nwrong = 0;
        self.nmissed = 0;
        for x in 1..=self.w {
            for y in 1..=self.h {
                let bs = self.at(x, y) & (BALL_GUESS | BALL_CORRECT);
                if bs == (BALL_GUESS | BALL_CORRECT) {
                    self.nright += 1;
                } else if bs == BALL_GUESS {
                    self.nwrong += 1;
                } else if bs == BALL_CORRECT {
                    self.nmissed += 1;
                }
            }
        }
        self.reveal = true;
        ret
    }

    fn won(&self) -> bool {
        self.nwrong == 0 && self.nmissed == 0 && self.nright >= self.minballs
    }
}

/// Reads "x,y" as `sscanf("%d,%d")` would, leaving -1 where it fails.
fn scan_pair(s: &[u8]) -> (i32, i32) {
    let Some((x, rest)) = scan_int(s) else { return (-1, -1) };
    let y = rest.strip_prefix(b",").and_then(scan_int).map_or(-1, |(y, _)| y);
    (x, y)
}

fn draw_square_cursor(dr: &mut Drawing, ds: &DrawState, dx: i32, dy: i32) {
    let coff = ds.tilesize / 8;
    dr.rect_outline(dx + coff, dy + coff, ds.tilesize - coff * 2, ds.tilesize - coff * 2, COL_CURSOR);
}

fn draw_arena_tile(
    dr: &mut Drawing,
    gs: &State,
    ds: &mut DrawState,
    ui: &Ui,
    ax: i32,
    ay: i32,
    force: bool,
    isflash: bool,
) {
    let ts = ds.tilesize;
    let (gx, gy) = (ax + 1, ay + 1);
    let mut gs_tile = gs.at(gx, gy);
    let ds_tile = *ds.at(gx, gy);
    let (dx, dy) = (ds.todraw(gx), ds.todraw(gy));

    if ui.cur_visible && ui.cur_x == gx && ui.cur_y == gy {
        gs_tile |= FLAG_CURSOR;
    }

    if gs_tile != ds_tile || gs.reveal != ds.reveal || force {
        let bg = if gs.reveal {
            COL_BACKGROUND
        } else if gs_tile & BALL_LOCK != 0 {
            COL_LOCK
        } else {
            COL_COVER
        };

        dr.rect(dx, dy, ts, ts, bg);
        dr.rect_outline(dx, dy, ts, ts, COL_GRID);

        let bcol = if gs.reveal {
            // Guessed balls are always black; if they're incorrect they'll
            // have a red cross added later. Missing balls are red.
            if gs_tile & BALL_GUESS != 0 {
                if isflash {
                    bg
                } else {
                    COL_BALL_REVEALED
                }
            } else if gs_tile & BALL_CORRECT != 0 {
                if isflash {
                    bg
                } else {
                    COL_WRONG
                }
            } else {
                bg
            }
        } else {
            // Guesses are black/black, all else background.
            if gs_tile & BALL_GUESS != 0 {
                COL_BALL
            } else {
                bg
            }
        };
        let cursor = gs_tile & FLAG_CURSOR != 0;
        let ocol = if cursor && bcol != bg { COL_CURSOR } else { bcol };

        dr.circle(dx + ts / 2, dy + ts / 2, ds.crad - 1, ocol, ocol);
        dr.circle(dx + ts / 2, dy + ts / 2, ds.crad - 3, bcol, bcol);

        if cursor && bcol == bg {
            draw_square_cursor(dr, ds, dx, dy);
        }

        if gs.reveal && gs_tile & BALL_GUESS != 0 && gs_tile & BALL_CORRECT == 0 {
            let (x1, y1) = (dx + 3, dy + 3);
            let (x2, y2) = (dx + ts - 3, dy + ts - 3);

            // Incorrect guess; draw a red cross over the ball.
            dr.polygon(
                &[x1 - 1, y1 + 1, x1 + 1, y1 - 1, x2 + 1, y2 - 1, x2 - 1, y2 + 1],
                COL_WRONG,
                COL_WRONG,
            );
            dr.polygon(
                &[x2 + 1, y1 + 1, x2 - 1, y1 - 1, x1 - 1, y2 - 1, x1 + 1, y2 + 1],
                COL_WRONG,
                COL_WRONG,
            );
        }
        dr.update(dx, dy, ts, ts);
    }
    *ds.at(gx, gy) = gs_tile;
}

fn draw_laser_tile(dr: &mut Drawing, gs: &State, ds: &mut DrawState, ui: &Ui, lno: i32, force: bool) {
    let ts = ds.tilesize;
    let (gx, gy, _) = gs.range2grid(lno).expect("bad laser");
    let mut gs_tile = gs.at(gx, gy);
    let ds_tile = *ds.at(gx, gy);
    let (dx, dy) = (ds.todraw(gx), ds.todraw(gy));

    let exit = gs.exits[lno as usize];
    let wrong = exit & LASER_WRONG;
    let omitted = exit & LASER_OMITTED;
    let exitno = exit & !LASER_FLAGMASK;

    let reflect = gs_tile & LASER_REFLECT != 0;
    let hit = gs_tile & LASER_HIT != 0;
    let laserval = (gs_tile & !LASER_FLAGMASK) as i32;

    if lno == ds.flash_laserno {
        gs_tile |= LASER_FLASHED;
    } else if exit & (LASER_HIT | LASER_REFLECT) == 0 {
        if exitno == ds.flash_laserno as u32 {
            gs_tile |= LASER_FLASHED;
        }
    }
    let flash = gs_tile & LASER_FLASHED != 0;

    gs_tile |= wrong | omitted;

    if ui.cur_visible && ui.cur_x == gx && ui.cur_y == gy {
        gs_tile |= FLAG_CURSOR;
    }

    if gs_tile != ds_tile || force {
        dr.rect(dx, dy, ts, ts, COL_BACKGROUND);
        dr.rect_outline(dx, dy, ts, ts, COL_GRID);

        if gs_tile & !(LASER_WRONG | LASER_OMITTED | FLAG_CURSOR) != 0 {
            let tcol = if flash {
                COL_FLASHTEXT
            } else if omitted != 0 {
                COL_WRONG
            } else {
                COL_TEXT
            };

            let text = if reflect {
                String::from("R")
            } else if hit {
                String::from("H")
            } else {
                format!("{laserval}")
            };

            if wrong != 0 {
                dr.circle(dx + ts / 2, dy + ts / 2, ds.rrad, COL_WRONG, COL_WRONG);
                dr.circle(dx + ts / 2, dy + ts / 2, ds.rrad - ts / 16, COL_BACKGROUND, COL_WRONG);
            }

            if reflect || hit {
                dr.text(
                    dx + ts / 2,
                    dy + ts / 2,
                    ffi::FONT_VARIABLE,
                    ts / 2,
                    ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                    tcol,
                    &text,
                );
            } else {
                // The numbers only pair the lasers up.
                dr.label(
                    dx + ts / 2,
                    dy + ts / 2,
                    ffi::FONT_VARIABLE,
                    ts / 2,
                    ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                    tcol,
                    &text,
                );
            }
        }
        if gs_tile & FLAG_CURSOR != 0 {
            draw_square_cursor(dr, ds, dx, dy);
        }

        dr.update(dx, dy, ts, ts);
    }
    *ds.at(gx, gy) = gs_tile;
}

pub struct BlackBox;

impl Game for BlackBox {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Black Box";
    const WINHELP_TOPIC: &'static CStr = c"games.blackbox";
    const HTMLHELP_TOPIC: &'static CStr = c"blackbox";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_UI_ENCODING: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        Params { w: 8, h: 8, minballs: 5, maxballs: 5 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        let name = if p.minballs == p.maxballs {
            format!("{}x{}, {} balls", p.w, p.h, p.minballs)
        } else {
            format!("{}x{}, {}-{} balls", p.w, p.h, p.minballs, p.maxballs)
        };
        Some((name, p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        *params = Self::default_params();

        let mut p = string;
        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            let field = match c {
                b'w' => &mut params.w,
                b'h' => &mut params.h,
                b'm' => &mut params.minballs,
                b'M' => &mut params.maxballs,
                _ => continue,
            };
            *field = atoi(p);
            p = &p[digits(p)..];
        }
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        format!("w{}h{}m{}M{}", params.w, params.h, params.minballs, params.maxballs)
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let balls = if params.minballs == params.maxballs {
            format!("{}", params.minballs)
        } else {
            format!("{}-{}", params.minballs, params.maxballs)
        };
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::String { name: c"No. of balls", kw: None, value: balls },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        // Allow 'a-b' for a range, otherwise assume a single number.
        let balls = cfg.string(2);
        let range = scan_int(balls).and_then(|(min, rest)| {
            let (max, _) = scan_int(rest.strip_prefix(b"-")?)?;
            Some((min, max))
        });
        let (minballs, maxballs) = range.unwrap_or((atoi(balls), atoi(balls)));
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), minballs, maxballs }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must both be at least two");
        }
        // The next one is just for ease of coding stuff into bytes, and
        // could be worked around if required.
        if params.w > 255 || params.h > 255 {
            return Some(c"Widths and heights greater than 255 are not supported");
        }
        if params.minballs < 0 {
            return Some(c"Negative number of balls");
        }
        if params.minballs < 1 {
            return Some(c"Number of balls must be at least one");
        }
        if params.minballs > params.maxballs {
            return Some(c"Minimum number of balls may not be greater than maximum");
        }
        if params.minballs >= params.w * params.h {
            return Some(c"Too many balls to fit in grid");
        }
        None
    }

    // We store: width | height | ball1x | ball1y | [ ball2x | ball2y | [...] ]
    // all as bytes; validate_params has already checked this won't
    // overflow a byte. Then we obfuscate it.

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let mut nballs = params.minballs;
        if params.maxballs > params.minballs {
            nballs += rs.upto((params.maxballs - params.minballs + 1) as _) as i32;
        }

        let mut grid = vec![false; (params.w * params.h) as usize];
        let mut bmp = Vec::with_capacity(nballs as usize * 2 + 2);
        bmp.push(params.w as u8);
        bmp.push(params.h as u8);

        for _ in 0..nballs {
            let (x, y) = loop {
                let x = rs.upto(params.w as _) as i32;
                let y = rs.upto(params.h as _) as i32;
                if !grid[(y * params.w + x) as usize] {
                    break (x, y);
                }
            };
            grid[(y * params.w + x) as usize] = true;
            bmp.push(x as u8);
            bmp.push(y as u8);
        }

        obfuscate_bitmap(&mut bmp, false);
        NewDesc { desc: bin2hex(&bmp), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let dlen = desc.len() as i32;

        // The bitmap is 2+(nballs*2) long; the hex version is double that.
        let nballs = ((dlen / 2) - 2) / 2;

        if dlen < 4 || dlen % 4 != 0 || nballs < params.minballs || nballs > params.maxballs {
            return Some(c"Game description is wrong length");
        }

        let mut bmp = hex2bin(desc, nballs as usize * 2 + 2);
        obfuscate_bitmap(&mut bmp, true);
        // Check general grid size, and that each ball will fit on that
        // grid.
        let fits = bmp[2..].chunks(2).all(|ball| (ball[0] as i32) < params.w && (ball[1] as i32) < params.h);
        if bmp[0] as i32 != params.w || bmp[1] as i32 != params.h || !fits {
            return Some(c"Game description is corrupted");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let nballs = ((desc.len() as i32 / 2) - 2) / 2;

        let mut bmp = hex2bin(desc, nballs as usize * 2 + 2);
        obfuscate_bitmap(&mut bmp, true);

        let (w, h) = (bmp[0] as i32, bmp[1] as i32);
        let nlasers = 2 * (w + h);
        let mut state = State {
            w,
            h,
            minballs: params.minballs,
            maxballs: params.maxballs,
            nballs,
            nlasers,
            grid: vec![0; ((w + 2) * (h + 2)) as usize],
            exits: vec![LASER_EMPTY; nlasers as usize],
            laserno: 1,
            nguesses: 0,
            nright: 0,
            nwrong: 0,
            nmissed: 0,
            reveal: false,
            justwrong: false,
        };
        for ball in bmp[2..].chunks(2) {
            *state.at_mut(ball[0] as i32 + 1, ball[1] as i32 + 1) = BALL_CORRECT;
        }
        state
    }

    fn solve(_orig: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        Ok(String::from("S"))
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0;
        Ui {
            flash_laserno: LASER_EMPTY as i32,
            errors: 0,
            newmove: false,
            cur_x: 1,
            cur_y: 1,
            cur_visible: visible,
            flash_laser: 0,
        }
    }

    fn encode_ui(ui: &Ui) -> Option<String> {
        // The error counter needs preserving across a serialisation.
        Some(format!("E{}", ui.errors))
    }

    fn decode_ui(ui: &mut Ui, encoding: &[u8], _state: Option<&State>) {
        if let Some((errors, _)) = encoding.strip_prefix(b"E").and_then(scan_int) {
            ui.errors = errors;
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // If we've encountered a `justwrong' state as a result of actually
        // making a move, increment the ui error counter.
        if new.justwrong && ui.newmove {
            ui.errors += 1;
        }
        ui.newmove = false;
        new.reveal && old.is_some_and(|old| !old.reveal) && new.won()
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        let select = button == ffi::CURSOR_SELECT;
        let select2 = button == ffi::CURSOR_SELECT2;
        if (select || select2) && ui.cur_visible && !state.reveal {
            let (gx, gy) = (ui.cur_x, ui.cur_y);
            if gx == 0 && gy == 0 && select {
                return c"Check";
            }
            if gx >= 1 && gx <= state.w && gy >= 1 && gy <= state.h {
                // Cursor somewhere in the arena.
                let square = state.at(gx, gy);
                if select && square & BALL_LOCK == 0 {
                    return if square & BALL_GUESS != 0 { c"Clear" } else { c"Ball" };
                }
                if select2 {
                    return if square & BALL_LOCK != 0 { c"Unlock" } else { c"Lock" };
                }
            }
            if let Some(rangeno) = state.grid2range(gx, gy) {
                if select && state.exits[rangeno as usize] == LASER_EMPTY {
                    return c"Fire";
                }
                if select2 {
                    // Row or column lock or unlock.
                    let locked = |x: i32, y: i32| (state.at(x, y) & BALL_LOCK != 0) as i32;
                    let (n, half) = if gy == 0 || gy > state.h {
                        ((1..=state.h).map(|y| locked(gx, y)).sum::<i32>(), state.h / 2)
                    } else {
                        ((1..=state.w).map(|x| locked(x, gy)).sum::<i32>(), state.w / 2)
                    };
                    return if n > half { c"Unlock" } else { c"Lock" };
                }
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
        #[derive(PartialEq)]
        enum Action {
            None,
            ToggleBall,
            ToggleLock,
            Fire,
            Reveal,
            ToggleColumnLock,
            ToggleRowLock,
        }
        let mut button = button;
        let (mut gx, mut gy) = (-1, -1);
        let mut wouldflash = 0;
        let mut action = Action::None;
        // The C returns a null pointer here, which the mid-end treats
        // exactly like "unused".
        let mut nullret = Move::Unused;

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let (mut cx, mut cy) = (ui.cur_x, ui.cur_y);

            move_cursor(button, &mut cx, &mut cy, state.w + 2, state.h + 2, false, None);
            if (cx == 0 && cy == 0 && !state.can_reveal())
                || (cx == 0 && cy == state.h + 1)
                || (cx == state.w + 1 && cy == 0)
                || (cx == state.w + 1 && cy == state.h + 1)
            {
                return Move::Unused; // disallow moving cursor to corners.
            }
            ui.cur_x = cx;
            ui.cur_y = cy;
            ui.cur_visible = true;
            return Move::UiUpdate;
        }

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let Some(ds) = ds else { return Move::Unused };
            gx = ds.fromdraw(x);
            gy = ds.fromdraw(y);
            ui.cur_visible = false;
            wouldflash = 1;
        } else if button == ffi::LEFT_RELEASE {
            ui.flash_laser = 0;
            return Move::UiUpdate;
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if ui.cur_visible {
                gx = ui.cur_x;
                gy = ui.cur_y;
                ui.flash_laser = 0;
                wouldflash = 2;
            } else {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            // Fix up 'button' for the below logic.
            button = if button == ffi::CURSOR_SELECT2 { ffi::RIGHT_BUTTON } else { ffi::LEFT_BUTTON };
        }

        let mut rangeno = -1;
        if gx != -1 && gy != -1 {
            if gx == 0 && gy == 0 && (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&button) {
                action = Action::Reveal;
            }
            if gx >= 1 && gx <= state.w && gy >= 1 && gy <= state.h {
                if button == ffi::LEFT_BUTTON {
                    if state.at(gx, gy) & BALL_LOCK == 0 {
                        action = Action::ToggleBall;
                    }
                } else {
                    action = Action::ToggleLock;
                }
            }
            if let Some(r) = state.grid2range(gx, gy) {
                rangeno = r;
                if button == ffi::LEFT_BUTTON {
                    action = Action::Fire;
                } else if gy == 0 || gy > state.h {
                    action = Action::ToggleColumnLock; // and use gx
                } else {
                    action = Action::ToggleRowLock; // and use gy
                }
            }
        }

        let mv = match action {
            Action::ToggleBall => format!("T{gx},{gy}"),
            Action::ToggleLock => format!("LB{gx},{gy}"),
            Action::ToggleColumnLock => format!("LC{gx}"),
            Action::ToggleRowLock => format!("LR{gy}"),
            Action::Fire => {
                let exit = state.exits[rangeno as usize];
                if state.reveal && exit == LASER_EMPTY {
                    return nullret;
                }
                ui.flash_laserno = rangeno;
                ui.flash_laser = wouldflash;
                nullret = Move::UiUpdate;
                if exit != LASER_EMPTY {
                    return Move::UiUpdate;
                }
                format!("F{rangeno}")
            }
            Action::Reveal => {
                if !state.can_reveal() {
                    return nullret;
                }
                if ui.cur_visible {
                    ui.cur_x = 1;
                    ui.cur_y = 1;
                }
                String::from("R")
            }
            Action::None => return nullret,
        };
        if state.reveal {
            return nullret;
        }
        ui.newmove = true;
        Move::Make(mv)
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let mut ret = from.clone();

        if ret.justwrong {
            ret.justwrong = false;
            for exit in ret.exits.iter_mut() {
                if *exit != LASER_EMPTY {
                    *exit &= !(LASER_OMITTED | LASER_WRONG);
                }
            }
        }

        if mv == b"S" {
            ret.check_guesses(false);
            return Some(ret);
        }

        if from.reveal {
            return None;
        }

        let (&kind, rest) = mv.split_first()?;
        match kind {
            b'T' => {
                let (gx, gy) = scan_pair(rest);
                if gx < 1 || gy < 1 || gx > ret.w || gy > ret.h {
                    return None;
                }
                if ret.at(gx, gy) & BALL_GUESS != 0 {
                    ret.nguesses -= 1;
                    *ret.at_mut(gx, gy) &= !BALL_GUESS;
                } else {
                    ret.nguesses += 1;
                    *ret.at_mut(gx, gy) |= BALL_GUESS;
                }
            }

            b'F' => {
                let rangeno = scan_int(rest).map_or(-1, |(n, _)| n);
                if !ret.rangecheck(rangeno as i64) {
                    return None;
                }
                if ret.exits[rangeno as usize] != LASER_EMPTY {
                    return None;
                }
                ret.fire_laser(rangeno);
            }

            b'R' => {
                if ret.nguesses < ret.minballs || ret.nguesses > ret.maxballs {
                    return None;
                }
                ret.check_guesses(true);
            }

            b'L' => {
                let (&which, rest) = rest.split_first()?;
                // A whole row or column is unlocked if more than half of
                // it is locked, and locked otherwise.
                let set_locks = |ret: &mut State, squares: &[(i32, i32)], half: i32| {
                    let lcount =
                        squares.iter().filter(|&&(x, y)| ret.at(x, y) & BALL_LOCK != 0).count() as i32;
                    for &(x, y) in squares {
                        if lcount > half {
                            *ret.at_mut(x, y) &= !BALL_LOCK;
                        } else {
                            *ret.at_mut(x, y) |= BALL_LOCK;
                        }
                    }
                };
                match which {
                    b'B' => {
                        let (gx, gy) = scan_pair(rest);
                        if gx < 1 || gy < 1 || gx > ret.w || gy > ret.h {
                            return None;
                        }
                        *ret.at_mut(gx, gy) ^= BALL_LOCK;
                    }
                    b'C' => {
                        let gx = scan_int(rest).map_or(-1, |(n, _)| n);
                        if gx < 1 || gx > ret.w {
                            return None;
                        }
                        let column: Vec<(i32, i32)> = (1..=ret.h).map(|gy| (gx, gy)).collect();
                        let half = ret.h / 2;
                        set_locks(&mut ret, &column, half);
                    }
                    b'R' => {
                        let gy = scan_int(rest).map_or(-1, |(n, _)| n);
                        if gy < 1 || gy > ret.h {
                            return None;
                        }
                        let row: Vec<(i32, i32)> = (1..=ret.w).map(|gx| (gx, gy)).collect();
                        let half = ret.w / 2;
                        set_locks(&mut ret, &row, half);
                    }
                    _ => return None,
                }
            }

            _ => return None,
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        // Border is ts/2, to make things easier. Thus we have (width) + 2
        // (firing range*2) + 1 (border*2) tiles across, and similarly
        // height + 2 + 1 tiles down.
        ((params.w + 3) * tilesize, (params.h + 3) * tilesize)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
        ds.crad = (tilesize - 1) / 2;
        ds.rrad = (3 * tilesize) / 8;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);

        let mut set = |colour: i32, rgb: [f32; 3]| ret[colour as usize * 3..][..3].copy_from_slice(&rgb);
        set(COL_BALL, [0.0, 0.0, 0.0]);
        set(COL_BALL_REVEALED, [0.0, 0.0, 0.0]);
        set(COL_WRONG, [1.0, 0.0, 0.0]);
        set(COL_BUTTON, [0.0, 1.0, 0.0]);
        set(COL_CURSOR, [1.0, 0.0, 0.0]);
        set(COL_TEXT, [0.0, 0.0, 0.0]);
        set(COL_FLASHTEXT, [0.0, 1.0, 0.0]);

        for i in 0..3 {
            let background = ret[COL_BACKGROUND as usize * 3 + i];
            ret[COL_GRID as usize * 3 + i] = background * 0.9;
            ret[COL_LOCK as usize * 3 + i] = background * 0.7;
            ret[COL_COVER as usize * 3 + i] = background * 0.5;
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            tilesize: 0,
            crad: 0,
            rrad: 0,
            w: state.w,
            grid: vec![0; ((state.w + 2) * (state.h + 2)) as usize],
            started: false,
            reveal: false,
            isflash: false,
            flash_laserno: LASER_EMPTY as i32,
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        _oldstate: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        animtime: f32,
        flashtime: f32,
    ) {
        let ts = ds.tilesize;
        let mut isflash = false;
        let mut force = false;

        if flashtime > 0.0 {
            let frame = (flashtime / FLASH_FRAME) as i32;
            isflash = frame % 2 == 0;
        }

        if !ds.started {
            let (x0, y0) = (ds.todraw(0) - 1, ds.todraw(0) - 1);
            let (x1, y1) = (ds.todraw(state.w + 2), ds.todraw(state.h + 2));

            // Clockwise around the outline starting at the point behind
            // (1,1).
            // In the app's look the outline is all one colour.
            let (hi, lo) =
                if dr.modern() { (COL_LOWLIGHT, COL_LOWLIGHT) } else { (COL_HIGHLIGHT, COL_LOWLIGHT) };
            dr.line(x0 + ts, y0 + ts, x0 + ts, y0, hi);
            dr.line(x0 + ts, y0, x1 - ts, y0, hi);
            dr.line(x1 - ts, y0, x1 - ts, y0 + ts, lo);
            dr.line(x1 - ts, y0 + ts, x1, y0 + ts, hi);
            dr.line(x1, y0 + ts, x1, y1 - ts, lo);
            dr.line(x1, y1 - ts, x1 - ts, y1 - ts, lo);
            dr.line(x1 - ts, y1 - ts, x1 - ts, y1, lo);
            dr.line(x1 - ts, y1, x0 + ts, y1, lo);
            dr.line(x0 + ts, y1, x0 + ts, y1 - ts, hi);
            dr.line(x0 + ts, y1 - ts, x0, y1 - ts, lo);
            dr.line(x0, y1 - ts, x0, y0 + ts, hi);
            dr.line(x0, y0 + ts, x0 + ts, y0 + ts, hi);

            dr.update(0, 0, ts * (state.w + 3), ts * (state.h + 3));
            force = true;
            ds.started = true;
        }

        if isflash != ds.isflash {
            force = true;
        }

        // Draw the arena.
        for x in 0..state.w {
            for y in 0..state.h {
                draw_arena_tile(dr, state, ds, ui, x, y, force, isflash);
            }
        }

        // Draw the lasers.
        ds.flash_laserno = LASER_EMPTY as i32;
        if ui.flash_laser == 1 || (ui.flash_laser == 2 && animtime > 0.0) {
            ds.flash_laserno = ui.flash_laserno;
        }

        for i in 0..2 * (state.w + state.h) {
            draw_laser_tile(dr, state, ds, ui, i, force);
        }

        // Draw the 'finish' button.
        let corner = ds.todraw(0);
        if state.can_reveal() {
            let outline =
                if ui.cur_visible && ui.cur_x == 0 && ui.cur_y == 0 { COL_CURSOR } else { COL_BALL };
            dr.clip(corner - 1, corner - 1, ts + 1, ts + 1);
            dr.circle(corner + ds.crad - 1, corner + ds.crad - 1, ds.crad - 1, outline, outline);
            dr.circle(corner + ds.crad - 1, corner + ds.crad - 1, ds.crad - 3, COL_BUTTON, COL_BUTTON);
            dr.unclip();
        } else {
            dr.rect(corner - 1, corner - 1, ts, ts, COL_BACKGROUND);
        }
        dr.update(corner, corner, ts, ts);
        ds.reveal = state.reveal;
        ds.isflash = isflash;

        let mut status = if ds.reveal {
            if state.won() {
                String::from("CORRECT!")
            } else {
                format!("{} wrong and {} missed balls.", state.nwrong, state.nmissed)
            }
        } else if state.justwrong {
            String::from("Wrong! Guess again.")
        } else if state.nguesses > state.maxballs {
            format!("{} too many balls marked.", state.nguesses - state.maxballs)
        } else if state.nguesses >= state.minballs {
            String::from("Click button to verify guesses.")
        } else if state.maxballs == state.minballs {
            format!("Balls marked: {} / {}", state.nguesses, state.minballs)
        } else {
            format!("Balls marked: {} / {}-{}.", state.nguesses, state.minballs, state.maxballs)
        };
        if ui.errors == 1 {
            status.push_str(" (1 incorrect attempt)");
        } else if ui.errors != 0 {
            status.push_str(&format!(" ({} incorrect attempts)", ui.errors));
        }
        dr.status_bar(&status);
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, ui: &mut Ui) -> f32 {
        if ui.flash_laser == 2 {
            CUR_ANIM
        } else {
            0.0
        }
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.reveal && new.reveal {
            4.0 * FLASH_FRAME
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
        ui.cur_visible.then(|| (ds.todraw(ui.cur_x), ds.todraw(ui.cur_y), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        if state.reveal {
            // We return nonzero whenever the solution has been revealed,
            // even (on spoiler grounds) if it wasn't guessed correctly.
            if state.won() {
                1
            } else {
                -1
            }
        } else {
            0
        }
    }
}

crate::export_game!(blackbox, BlackBox);

// ----------------------------------------------------------------------
// The celebration.

use crate::celebrate as party;

/// How long one laser takes to be drawn, and the longest the whole
/// show of them runs.
const SCENE_BEAM: f32 = 0.6;
const SCENE_SHOW: f32 = 4.5;

/// What a laser fired from the edge does, as the celebration draws it.
struct Beam {
    /// The squares it passes through, the one it is fired from first.
    squares: Vec<(i32, i32)>,
    /// Whether it ends on a ball (and not back out at the edge).
    hit: bool,
}

impl State {
    /// The way of the laser fired from `entry`: the same walk as
    /// `fire_laser_internal`, keeping the squares.
    fn beam(&self, entry: i32) -> Beam {
        let (mut x, mut y, mut direction) = self.range2grid(entry).expect("a laser");
        let mut squares = vec![(x, y)];
        let ahead = |x: i32, y: i32, direction: i32| {
            let (mut ax, mut ay) = (x, y);
            offset(&mut ax, &mut ay, direction);
            (ax, ay)
        };
        if self.isball(x, y, direction, Look::Forward) {
            squares.push(ahead(x, y, direction));
            return Beam { squares, hit: true };
        }
        if self.isball(x, y, direction, Look::Left) || self.isball(x, y, direction, Look::Right) {
            // Turned back before it is in: a nudge in and out again.
            return Beam { squares, hit: false };
        }
        offset(&mut x, &mut y, direction);
        loop {
            squares.push((x, y));
            if self.grid2range(x, y).is_some() {
                return Beam { squares, hit: false };
            }
            if self.isball(x, y, direction, Look::Forward) {
                squares.push(ahead(x, y, direction));
                return Beam { squares, hit: true };
            }
            if self.isball(x, y, direction, Look::Left) {
                direction = (direction + 1) % 4;
                continue;
            }
            if self.isball(x, y, direction, Look::Right) {
                direction = (direction + 3) % 4;
                continue;
            }
            offset(&mut x, &mut y, direction);
        }
    }

    /// Every laser worth showing, each way through the box once: a laser
    /// that comes out elsewhere is the same line as the one fired back
    /// from there.
    fn beams(&self) -> Vec<Beam> {
        (0..self.nlasers)
            .filter(|&entry| match self.laser_exit(entry) {
                LASER_HIT | LASER_REFLECT => true,
                exit => exit as i32 > entry,
            })
            .map(|entry| self.beam(entry))
            .collect()
    }
}

/// The gap between one laser starting and the next.
fn scene_gap(beams: usize) -> f32 {
    if beams < 2 {
        0.0
    } else {
        (SCENE_BEAM * 0.6).min((SCENE_SHOW - SCENE_BEAM) / (beams - 1) as f32)
    }
}

fn scene_length(state: &State) -> f32 {
    let beams = state.beams().len();
    SCENE_SWELL + scene_gap(beams) * beams.saturating_sub(1) as f32 + SCENE_BEAM + 1.2
}

/// How long the balls take to swell before the first laser is fired.
const SCENE_SWELL: f32 = 0.5;

/// Each ball swells to the size of its influence: a circle through the
/// middles of the squares diagonally next to it, which is exactly where a
/// passing laser turns away, so that the lasers are seen to bounce off
/// its edge. Then every laser that makes the puzzle is fired in turn
/// round the box and stays drawn, with a sparkle where one ends on a
/// ball and where one is sent back the way it came.
fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let (w, h) = (state.w, state.h);
    if ts < 4 || w < 1 {
        return;
    }
    let side = ts as f32;
    let middle = |(x, y): (i32, i32)| (ds.todraw(x) as f32 + side / 2.0, ds.todraw(y) as f32 + side / 2.0);
    let thick = (side / 9.0).max(2.0);
    let reach = side * core::f32::consts::SQRT_2 - thick / 2.0;

    // The balls, swollen, and kept within the box so that the numbers
    // round it stay readable.
    let swell = party::ease_out(party::phase(t, 0.0, SCENE_SWELL));
    let radius = ds.crad as f32 + (reach - ds.crad as f32) * swell;
    dr.clip(ds.todraw(1), ds.todraw(1), w * ts, h * ts);
    for y in 1..=h {
        for x in 1..=w {
            if state.at(x, y) & BALL_CORRECT != 0 {
                let (cx, cy) = middle((x, y));
                dr.circle(cx as i32, cy as i32, radius as i32, COL_BALL_REVEALED, COL_BALL_REVEALED);
            }
        }
    }
    dr.unclip();

    let beams = state.beams();
    let gap = scene_gap(beams.len());
    for (i, beam) in beams.iter().enumerate() {
        let since = t - SCENE_SWELL - gap * i as f32;
        if since <= 0.0 {
            continue;
        }
        let colour = party::BRIGHT[i % party::BRIGHT.len()];
        let p = party::phase(since, 0.0, SCENE_BEAM);
        let mut points: Vec<(f32, f32)> = beam.squares.iter().map(|&s| middle(s)).collect();
        points.dedup();
        let n = points.len();
        if n < 2 {
            // Sent back at the edge, before it is in: a stub to the edge
            // of the box and a sparkle there.
            let (x, y, direction) = state
                .range2grid(state.grid2range(beam.squares[0].0, beam.squares[0].1).unwrap_or(0))
                .unwrap_or((0, 0, 0));
            let (dx, dy) = OFFSETS[direction.rem_euclid(4) as usize];
            let from = middle((x, y));
            let edge = (from.0 + dx as f32 * side / 2.0, from.1 + dy as f32 * side / 2.0);
            let out = if p < 0.5 { p * 2.0 } else { 1.0 };
            dr.thick_line(
                thick,
                from.0,
                from.1,
                from.0 + (edge.0 - from.0) * out,
                from.1 + (edge.1 - from.1) * out,
                colour,
            );
            party::glint(dr, edge.0, edge.1, side * 0.8, (since - SCENE_BEAM / 2.0) / 0.6, party::GOLD);
            continue;
        }
        if beam.hit {
            // It ends on the edge of the swollen ball (or of the box, if
            // the ball is right inside where it is fired from).
            let (a, b) = (points[n - 2], points[n - 1]);
            let straight = n >= 3 && {
                let before = points[n - 3];
                (before.0 - a.0) * (a.1 - b.1) == (before.1 - a.1) * (a.0 - b.0)
            };
            if n == 2 {
                points[1] = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
            } else if straight {
                let (ux, uy) = ((a.0 - b.0) / side, (a.1 - b.1) / side);
                points[n - 2] = (b.0 + ux * reach, b.1 + uy * reach);
                points.pop();
            } else {
                points.pop();
            }
        }
        let path = party::Path::new(points.clone());
        let total = path.total().max(1.0);
        let drawn = total * p;
        path.trace(dr, 0.0, drawn, 0.0, thick, colour);
        let (hx, hy, _) = path.place(drawn);
        if p < 1.0 {
            dr.circle(hx as i32, hy as i32, (thick * 1.3) as i32, party::WHITE, party::WHITE);
        }
        // A sparkle as the laser gets there: where it ends on a ball,
        // and where it is turned right round.
        let mut along = 0.0f32;
        for k in 1..points.len() {
            let (dx, dy) = (points[k].0 - points[k - 1].0, points[k].1 - points[k - 1].1);
            along += dx.abs() + dy.abs();
            let last = k + 1 == points.len();
            let turned_back = !last && points[k - 1] == points[k + 1];
            if (last && beam.hit) || turned_back {
                let arrived = SCENE_BEAM * along / total;
                party::glint(dr, points[k].0, points[k].1, side * 0.8, (since - arrived) / 0.6, party::GOLD);
            }
        }
    }
    dr.update(0, 0, (w + 3) * ts, (h + 3) * ts);
}

pub static SCENE: party::Scene = crate::scene!(c"Black Box", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_blackbox: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_blackbox) }
    }

    /// A game with balls at the given arena coordinates.
    fn game(w: i32, h: i32, balls: &[(i32, i32)]) -> State {
        let n = balls.len() as i32;
        let params = Params { w, h, minballs: n, maxballs: n };
        let mut bmp = vec![w as u8, h as u8];
        for &(x, y) in balls {
            bmp.extend([x as u8, y as u8]);
        }
        obfuscate_bitmap(&mut bmp, false);
        let desc = bin2hex(&bmp);
        assert_eq!(BlackBox::validate_desc(&params, desc.as_bytes()), None);
        BlackBox::new_game(&params, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        BlackBox::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// The pixel in the middle of a grid square at the default tile size.
    fn px(g: i32) -> i32 {
        32 * g + 16 + 14
    }

    #[test]
    fn matches_c_on_presets() {
        for params in [None, Some("w5h5m3M3"), Some("w8h8m3M6"), Some("w10h10m5M5"), Some("w10h10m4M10")] {
            for seed in 0..8 {
                compare(c(), &blackbox, params, &format!("seed{seed}"), seed, 200, "");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for params in
            ["w2h2m1M1", "w2h9m3M3", "w9h2m1M17", "w3h3m8M8", "w30h20m10M40", "w255h3m4M4", "w6h40m20M20"]
        {
            for seed in 0..5 {
                compare(c(), &blackbox, Some(params), &format!("odd{seed}"), seed, 150, "");
            }
        }
    }

    /// The balls of the game the mid-end makes for a seed.
    fn balls_for(params: &Params, seed: &str) -> Vec<(i32, i32)> {
        let mut rs = RandomState::new(seed.as_bytes());
        let desc = BlackBox::new_desc(params, &mut rs, false).desc;
        let state = BlackBox::new_game(params, desc.as_bytes());
        let mut balls = Vec::new();
        for y in 1..=state.h {
            for x in 1..=state.w {
                if state.at(x, y) & BALL_CORRECT != 0 {
                    balls.push((x, y));
                }
            }
        }
        balls
    }

    #[test]
    fn matches_c_when_guessing_right() {
        for (text, params) in [
            ("w5h5m3M3", Params { w: 5, h: 5, minballs: 3, maxballs: 3 }),
            ("w8h8m3M6", Params { w: 8, h: 8, minballs: 3, maxballs: 6 }),
            ("w12h7m9M9", Params { w: 12, h: 7, minballs: 9, maxballs: 9 }),
        ] {
            for seed in 0..5 {
                let seed = format!("right{seed}");
                let balls = balls_for(&params, &seed);
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(text), &seed);
                    // Fire a few lasers, mark every ball, press the button.
                    for laser in [1, 3, 4] {
                        s.key(px(laser), px(0), ffi::LEFT_BUTTON);
                        s.key(px(laser), px(0), ffi::LEFT_RELEASE);
                    }
                    for &(x, y) in &balls {
                        s.key(px(x), px(y), ffi::LEFT_BUTTON);
                        s.key(px(x), px(y), ffi::LEFT_RELEASE);
                    }
                    s.key(px(0), px(0), ffi::LEFT_BUTTON);
                    s.key(px(0), px(0), ffi::LEFT_RELEASE);
                    // Nothing more can be done afterwards.
                    s.key(px(2), px(2), ffi::LEFT_BUTTON);
                    s.key(px(2), px(0), ffi::LEFT_BUTTON);
                    (s.status(), s.transcript())
                };
                let (c_status, c_log) = run(c());
                let (r_status, r_log) = run(&blackbox);
                assert_same(&format!("{text} {seed}"), &c_log, &r_log);
                assert_eq!((c_status, r_status), (1, 1), "{text} {seed}");
                assert!(r_log.contains("CORRECT!"));
            }
        }
    }

    #[test]
    fn matches_c_when_guessing_wrong_repeatedly() {
        // Mark the right number of squares in a fixed pattern and press
        // the button again and again, moving one ball each time. This
        // covers both kinds of "wrong" answer, the error count, locks,
        // the cursor, a save in the middle and finally Solve.
        for (text, nballs) in [("w5h5m3M3", 3), ("w8h8m5M5", 5), ("w10h10m4M10", 6)] {
            for seed in 0..5 {
                let seed = format!("wrong{seed}");
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(text), &seed);
                    let click = |s: &mut Session, x: i32, y: i32, button: i32| {
                        s.key(px(x), px(y), button);
                        s.key(px(x), px(y), button + 6);
                    };
                    for i in 0..nballs {
                        click(&mut s, 1 + i % 5, 1 + (i * 2) % 5, ffi::LEFT_BUTTON);
                    }
                    click(&mut s, 2, 0, ffi::LEFT_BUTTON);
                    click(&mut s, 0, 3, ffi::LEFT_BUTTON);
                    for round in 0..6 {
                        click(&mut s, 0, 0, ffi::LEFT_BUTTON);
                        // Lock a square, a row and a column.
                        click(&mut s, 2, 2, ffi::RIGHT_BUTTON);
                        click(&mut s, 0, 1 + round % 4, ffi::RIGHT_BUTTON);
                        click(&mut s, 1 + round % 4, 0, ffi::RIGHT_BUTTON);
                        // Move a ball.
                        click(&mut s, 1 + round % 5, 1 + (round * 2) % 5, ffi::LEFT_BUTTON);
                        click(&mut s, 5 - round % 5, 4, ffi::LEFT_BUTTON);
                        if round == 2 {
                            let save = s.save();
                            s.load(&save).unwrap();
                        }
                        for key in [ffi::CURSOR_SELECT, ffi::CURSOR_UP, ffi::CURSOR_LEFT, ffi::CURSOR_SELECT2]
                        {
                            s.key(0, 0, key);
                        }
                    }
                    s.solve();
                    click(&mut s, 3, 0, ffi::LEFT_BUTTON);
                    s.transcript()
                };
                assert_same(&format!("{text} {seed}"), &run(c()), &run(&blackbox));
            }
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        // A maximum above the number of squares is accepted by both, and
        // then the generator can loop for ever looking for a free square,
        // so that case is not tried here.
        let all = [
            "w1h5m1M1",
            "w5h1m1M1",
            "w256h5m1M1",
            "w5h5m-1M3",
            "w5h5m0M3",
            "w5h5m4M3",
            "w5h5m25M25",
            "h7",
            "",
            "zzz",
        ];
        for params in all {
            let a = Session::new(c(), Some(params), "s");
            let b = Session::new(&blackbox, Some(params), "s");
            assert_same(params, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, expected) in [
            ("w5h6m3M4", Params { w: 5, h: 6, minballs: 3, maxballs: 4 }),
            // Anything left out takes its default, in any order.
            ("M9h3", Params { w: 8, h: 3, minballs: 5, maxballs: 9 }),
            ("", Params { w: 8, h: 8, minballs: 5, maxballs: 5 }),
        ] {
            let mut p = Params { w: 0, h: 0, minballs: 0, maxballs: 0 };
            BlackBox::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, expected, "{text}");
            let mut q = BlackBox::default_params();
            BlackBox::decode_params(&mut q, BlackBox::encode_params(&p, true).as_bytes());
            assert_eq!(q, p);
        }
        assert_eq!(BlackBox::fetch_preset(0).unwrap().0, "5x5, 3 balls");
        assert_eq!(BlackBox::fetch_preset(4).unwrap().0, "10x10, 4-10 balls");
        assert!(BlackBox::fetch_preset(5).is_none());
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let params = Params { w: 5, h: 5, minballs: 2, maxballs: 3 };
        let encode = |bytes: &[u8]| {
            let mut bmp = bytes.to_vec();
            obfuscate_bitmap(&mut bmp, false);
            bin2hex(&bmp)
        };
        let check =
            |desc: &str| BlackBox::validate_desc(&params, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check(&encode(&[5, 5, 0, 0, 4, 4])), None);
        assert_eq!(check(&encode(&[5, 5, 0, 0, 4, 4, 2, 3])), None);
        assert_eq!(check(""), Some("Game description is wrong length"));
        assert_eq!(check("abc"), Some("Game description is wrong length"));
        assert_eq!(check(&encode(&[5, 5, 0, 0])), Some("Game description is wrong length"));
        assert_eq!(check(&encode(&[5, 5, 0, 0, 1, 1, 2, 2, 3, 3])), Some("Game description is wrong length"));
        assert_eq!(check(&encode(&[5, 5, 0, 0, 4, 4])[1..]), Some("Game description is wrong length"));
        assert_eq!(check(&encode(&[6, 5, 0, 0, 4, 4])), Some("Game description is corrupted"));
        assert_eq!(check(&encode(&[5, 5, 0, 0, 4, 5])), Some("Game description is corrupted"));
        assert_eq!(check(&encode(&[5, 5, 5, 0, 4, 4])), Some("Game description is corrupted"));
    }

    #[test]
    fn range_numbers_go_clockwise_from_the_top_left() {
        let state = game(4, 3, &[(0, 0)]);
        assert_eq!(state.nlasers, 14);
        assert_eq!(state.range2grid(0), Some((1, 0, DIR_DOWN)));
        assert_eq!(state.range2grid(3), Some((4, 0, DIR_DOWN)));
        assert_eq!(state.range2grid(4), Some((5, 1, DIR_LEFT)));
        assert_eq!(state.range2grid(7), Some((4, 4, DIR_UP)));
        assert_eq!(state.range2grid(10), Some((1, 4, DIR_UP)));
        assert_eq!(state.range2grid(11), Some((0, 3, DIR_RIGHT)));
        assert_eq!(state.range2grid(13), Some((0, 1, DIR_RIGHT)));
        assert_eq!(state.range2grid(14), None);
        assert_eq!(state.range2grid(-1), None);
        for i in 0..state.nlasers {
            let (x, y, _) = state.range2grid(i).unwrap();
            assert_eq!(state.grid2range(x, y), Some(i));
        }
        // Corners, the arena and anywhere off the grid are not lasers.
        for (x, y) in [(0, 0), (5, 0), (0, 4), (5, 4), (2, 2), (-1, 1), (6, 1), (1, 5)] {
            assert_eq!(state.grid2range(x, y), None, "({x},{y})");
        }
    }

    #[test]
    fn lasers_hit_reflect_deflect_and_pass() {
        // . . O . .
        // . . . . .
        // . . . . .
        // . . . . .
        // . . . . .
        let state = game(5, 5, &[(2, 0)]);
        let exit = |entry: i32| state.laser_exit(entry);
        // Straight down the ball's column: a hit.
        assert_eq!(exit(2), LASER_HIT);
        // The columns next to the ball: reflected before entering.
        assert_eq!(exit(1), LASER_REFLECT);
        assert_eq!(exit(3), LASER_REFLECT);
        // Far columns pass straight through to the bottom.
        assert_eq!(exit(0), 14);
        assert_eq!(exit(4), 10);
        // Along the ball's row from the right: a hit.
        assert_eq!(exit(5), LASER_HIT);
        // Along the row below from the right: deflected down, away from
        // the ball, coming out of the bottom of the column before it.
        assert_eq!(exit(6), 11);
        // And every path can be travelled backwards.
        for i in 0..state.nlasers {
            let out = exit(i);
            if out != LASER_HIT && out != LASER_REFLECT {
                assert_eq!(exit(out as i32), i as u32, "laser {i}");
            }
        }
    }

    #[test]
    fn two_balls_either_side_send_a_laser_back() {
        // A laser up the middle column between two balls is deflected by
        // both at once: it reverses.
        let state = game(5, 5, &[(1, 2), (3, 2)]);
        let up_the_middle = state.grid2range(3, 6).unwrap();
        assert_eq!(state.laser_exit(up_the_middle), LASER_REFLECT);
    }

    #[test]
    fn firing_numbers_both_ends() {
        let state = game(5, 5, &[(2, 1)]);
        let fired = play(&state, "F0");
        assert_eq!(fired.exits[0], 14);
        assert_eq!(fired.exits[14], 0);
        assert_eq!(fired.at(1, 0), 1);
        assert_eq!(fired.at(1, 6), 1);
        let fired = play(&fired, "F2");
        assert_eq!(fired.exits[2], LASER_HIT);
        assert_eq!(fired.at(3, 0), LASER_HIT);
        let fired = play(&fired, "F4");
        assert_eq!(fired.at(5, 0), 2, "hits and reflections do not use up a number");
        // A laser cannot be fired twice, from either end.
        for mv in ["F0", "F14", "F2", "F20", "F-1", "F", "Fx"] {
            assert!(BlackBox::execute_move(&fired, mv.as_bytes()).is_none(), "{mv}");
        }
    }

    #[test]
    fn guesses_and_locks_toggle() {
        let state = game(4, 3, &[(0, 0), (1, 1)]);
        let s = play(&state, "T2,2");
        assert_eq!((s.nguesses, s.at(2, 2) & BALL_GUESS), (1, BALL_GUESS));
        let s = play(&s, "T2,2");
        assert_eq!((s.nguesses, s.at(2, 2) & BALL_GUESS), (0, 0));

        let s = play(&s, "LB3,1");
        assert_ne!(s.at(3, 1) & BALL_LOCK, 0);
        // Column 3 has one of three locked: not more than half, so lock it
        // all. Then it is all locked, so the same move unlocks it.
        let s = play(&s, "LC3");
        assert!((1..=3).all(|y| s.at(3, y) & BALL_LOCK != 0));
        let s = play(&s, "LC3");
        assert!((1..=3).all(|y| s.at(3, y) & BALL_LOCK == 0));
        // Rows work the same way; two of four is not more than half.
        let s = play(&play(&s, "LB1,2"), "LB2,2");
        let s = play(&s, "LR2");
        assert!((1..=4).all(|x| s.at(x, 2) & BALL_LOCK != 0));

        for mv in ["T0,1", "T5,1", "T1,4", "T1", "T", "LB0,0", "LC0", "LC5", "LR4", "LX1", "L", "Q", ""] {
            assert!(BlackBox::execute_move(&s, mv.as_bytes()).is_none(), "{mv:?}");
        }
    }

    #[test]
    fn checking_needs_the_right_number_of_guesses() {
        let state = game(5, 5, &[(2, 1), (4, 4)]);
        assert!(BlackBox::execute_move(&state, b"R").is_none());
        let one = play(&state, "T3,2");
        assert!(BlackBox::execute_move(&one, b"R").is_none());
        let both = play(&one, "T5,5");
        let done = play(&both, "R");
        assert!(done.reveal && !done.justwrong);
        assert_eq!((done.nright, done.nwrong, done.nmissed), (2, 0, 0));
        assert_eq!(BlackBox::status(&done), 1);
        // Nothing but Solve is accepted afterwards.
        assert!(BlackBox::execute_move(&done, b"T1,1").is_none());
        assert!(BlackBox::execute_move(&done, b"S").is_some());
    }

    #[test]
    fn a_wrong_guess_is_shown_one_laser_at_a_time() {
        let state = game(5, 5, &[(2, 1), (4, 4)]);
        // Contradicted by a laser already fired: that laser is marked.
        let fired = play(&state, "F2");
        let wrong = play(&play(&play(&fired, "T1,1"), "T5,5"), "R");
        assert!(wrong.justwrong && !wrong.reveal);
        assert_eq!(wrong.exits[2], LASER_HIT | LASER_WRONG);
        assert_eq!(BlackBox::status(&wrong), 0);
        // The mark goes away with the next move.
        let next = play(&wrong, "T1,1");
        assert!(!next.justwrong);
        assert_eq!(next.exits[2], LASER_HIT);

        // With no lasers fired, one that would tell the difference is
        // fired for the player and marked as omitted.
        let wrong = play(&play(&play(&state, "T1,1"), "T5,5"), "R");
        assert!(wrong.justwrong && !wrong.reveal);
        let omitted: Vec<usize> = (0..20).filter(|&i| wrong.exits[i] != LASER_EMPTY).collect();
        assert!(!omitted.is_empty() && omitted.len() <= 2, "{omitted:?}");
        assert!(omitted.iter().all(|&i| wrong.exits[i] & LASER_OMITTED != 0));
        // Asking again gives the same laser, not a different one.
        let again = play(&play(&play(&state, "T1,1"), "T5,5"), "R");
        assert_eq!(again, wrong);
    }

    #[test]
    fn an_equivalent_layout_counts_as_correct() {
        // Four balls in a square hide a fifth in the middle from every
        // laser, so guessing only the four is consistent with all of
        // them when between four and five balls are allowed.
        let params = Params { w: 5, h: 5, minballs: 4, maxballs: 5 };
        let mut bmp = vec![5, 5, 1, 1, 3, 1, 1, 3, 3, 3, 2, 2];
        obfuscate_bitmap(&mut bmp, false);
        let desc = bin2hex(&bmp);
        assert_eq!(BlackBox::validate_desc(&params, desc.as_bytes()), None);
        let state = BlackBox::new_game(&params, desc.as_bytes());

        let mut s = state.clone();
        for mv in ["T2,2", "T4,2", "T2,4", "T4,4"] {
            s = play(&s, mv);
        }
        let done = play(&s, "R");
        assert!(done.reveal);
        assert_eq!((done.nright, done.nwrong, done.nmissed), (4, 0, 0));
        assert_eq!(done.at(3, 3) & BALL_CORRECT, 0, "the hidden ball is forgotten");
    }

    #[test]
    fn solve_reveals_what_was_missed() {
        let state = game(5, 5, &[(2, 1), (4, 4)]);
        let solved = play(&play(&state, "T1,1"), "S");
        assert!(solved.reveal);
        assert_eq!((solved.nright, solved.nwrong, solved.nmissed), (0, 1, 2));
        assert_eq!(BlackBox::status(&solved), -1);
        // Every laser that tells the layouts apart has been filled in.
        assert!(solved.exits.iter().any(|&e| e != LASER_EMPTY && e & LASER_OMITTED != 0));
    }

    #[test]
    fn the_error_count_survives_a_save() {
        let mut ui = BlackBox::new_ui(None);
        ui.errors = 7;
        let saved = BlackBox::encode_ui(&ui).unwrap();
        assert_eq!(saved, "E7");
        let mut restored = BlackBox::new_ui(None);
        BlackBox::decode_ui(&mut restored, saved.as_bytes(), None);
        assert_eq!(restored.errors, 7);
        BlackBox::decode_ui(&mut restored, b"junk", None);
        assert_eq!(restored.errors, 7);
    }
}
