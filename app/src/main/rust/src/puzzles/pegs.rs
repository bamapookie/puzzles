//! Pegs: the classic Peg Solitaire game.
//!
//! Ported from `pegs.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{
    move_cursor, Blitter, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc,
};
use crate::random::RandomState;
use crate::tree234::{Rel, Tree234};
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ffi::CStr;

const GRID_HOLE: u8 = 0;
const GRID_PEG: u8 = 1;
const GRID_OBST: u8 = 2;

const GRID_CURSOR: u8 = 10;
const GRID_JUMPING: u8 = 20;

const COL_BACKGROUND: i32 = 0;
const COL_HIGHLIGHT: i32 = 1;
const COL_LOWLIGHT: i32 = 2;
const COL_PEG: i32 = 3;
const COL_CURSOR: i32 = 4;
const NCOLOURS: usize = 5;

// Grid shapes.
const TYPE_CROSS: i32 = 0;
const TYPE_OCTAGON: i32 = 1;
const TYPE_RANDOM: i32 = 2;
const TITLE_TYPES: [&str; 3] = ["Cross", "Octagon", "Random"];
const LOWER_TYPES: [&str; 3] = ["cross", "octagon", "random"];

const FLASH_FRAME: f32 = 0.13;
const PREFERRED_TILE_SIZE: i32 = 33;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
    pub board_type: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    w: i32,
    h: i32,
    completed: bool,
    grid: Vec<u8>,
}

pub struct Ui {
    /// Is a drag in progress?
    dragging: bool,
    /// Grid coordinates of the square the drag started on.
    sx: i32,
    sy: i32,
    /// Pixel coordinates of the current drag position.
    dx: i32,
    dy: i32,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    cur_jumping: bool,
}

pub struct DrawState {
    tilesize: i32,
    drag_background: Option<Blitter>,
    dragging: bool,
    dragx: i32,
    dragy: i32,
    grid: Vec<u8>,
    started: bool,
    bgcolour: i32,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }
    fn coord(&self, x: i32) -> i32 {
        self.border() + x * self.tilesize
    }
    fn tile_at(&self, x: i32) -> i32 {
        (x + self.tilesize - self.border()) / self.tilesize - 1
    }
}

const PRESETS: [Params; 9] = [
    Params { w: 5, h: 7, board_type: TYPE_CROSS },
    Params { w: 7, h: 7, board_type: TYPE_CROSS },
    Params { w: 5, h: 9, board_type: TYPE_CROSS },
    Params { w: 7, h: 9, board_type: TYPE_CROSS },
    Params { w: 9, h: 9, board_type: TYPE_CROSS },
    Params { w: 7, h: 7, board_type: TYPE_OCTAGON },
    Params { w: 5, h: 5, board_type: TYPE_RANDOM },
    Params { w: 7, h: 7, board_type: TYPE_RANDOM },
    Params { w: 9, h: 9, board_type: TYPE_RANDOM },
];

// ----------------------------------------------------------------------
// Code to generate random Peg Solitaire boards.
//
// This procedure is done with no aesthetic judgment, no effort at
// symmetry, no difficulty grading and generally no finesse whatsoever. We
// simply begin with an empty board containing a single peg, and
// repeatedly make random reverse moves until it's plausibly full. This
// typically yields a scrappy haphazard mess with several holes, an uneven
// shape, and no redeeming features except guaranteed solubility.
//
// The only concessions to sophistication are (a) to repeat the generation
// process until the grid at least touches every edge of the specified
// board size, and (b) to try when selecting moves to reuse existing space
// rather than expanding into new space (so that non-rectangular board
// shape becomes a factor during play).

/// A move that could be made during generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct GenMove {
    /// The start point of the move during generation (hence its end point
    /// during normal play).
    x: i32,
    y: i32,
    /// The direction of the move during generation; one of them is zero
    /// and the other is 1 or -1. For example x=3, y=5, dx=1, dy=0 starts
    /// at (3,5) and ends at (5,5) during generation, and the reverse
    /// during normal play.
    dx: i32,
    dy: i32,
    /// 0, 1 or 2: how many obstacles must turn into holes to play this
    /// move.
    cost: i32,
}

fn movecmp(a: &GenMove, b: &GenMove) -> Ordering {
    (a.y, a.x, a.dy, a.dx).cmp(&(b.y, b.x, b.dy, b.dx))
}

fn movecmpcost(a: &GenMove, b: &GenMove) -> Ordering {
    a.cost.cmp(&b.cost).then_with(|| movecmp(a, b))
}

struct MoveTrees {
    bymove: Tree234<GenMove>,
    bycost: Tree234<GenMove>,
}

/// Brings the trees up to date with the moves that involve (x, y).
fn update_moves(grid: &[u8], w: i32, h: i32, x: i32, y: i32, trees: &mut MoveTrees) {
    // There are twelve moves that can include (x,y): three in each of four
    // directions. Check each one to see if it's possible.
    for (dx, dy) in [(-1, 0), (0, -1), (1, 0), (0, 1)] {
        for pos in 0..3 {
            let mut mv = GenMove { x: x - pos * dx, y: y - pos * dy, dx, dy, cost: 0 };

            if mv.x < 0 || mv.x >= w || mv.y < 0 || mv.y >= h {
                continue; // completely invalid move
            }
            if mv.x + 2 * dx < 0 || mv.x + 2 * dx >= w || mv.y + 2 * dy < 0 || mv.y + 2 * dy >= h {
                continue; // completely invalid move
            }

            let v1 = grid[(mv.y * w + mv.x) as usize];
            let v2 = grid[((mv.y + dy) * w + (mv.x + dx)) as usize];
            let v3 = grid[((mv.y + 2 * dy) * w + (mv.x + 2 * dx)) as usize];
            if v1 == GRID_PEG && v2 != GRID_PEG && v3 != GRID_PEG {
                mv.cost = (v2 == GRID_OBST) as i32 + (v3 == GRID_OBST) as i32;

                // This move is possible. See if it's already in the tree,
                // and if it is listed there with the wrong cost, remove
                // the old version.
                let existing = trees.bymove.find(&mv).map(|(_, m)| *m);
                if let Some(old) = existing {
                    if old.cost == mv.cost {
                        continue;
                    }
                    trees.bymove.del(&old);
                    trees.bycost.del(&old);
                }
                let _ = trees.bymove.add(mv);
                let added = trees.bycost.add(mv);
                assert!(added.is_ok());
            } else {
                // This move is impossible. If it is already in the tree,
                // delete it.
                if let Some(old) = trees.bymove.del(&mv) {
                    trees.bycost.del(&old);
                }
            }
        }
    }
}

fn pegs_genmoves(grid: &mut [u8], w: i32, h: i32, rs: &mut RandomState) {
    let mut trees = MoveTrees { bymove: Tree234::new(movecmp), bycost: Tree234::new(movecmpcost) };

    for y in 0..h {
        for x in 0..w {
            if grid[(y * w + x) as usize] == GRID_PEG {
                update_moves(grid, w, h, x, y, &mut trees);
            }
        }
    }

    let mut nmoves = 0;

    loop {
        // See how many moves we can make at zero cost. Make one, if
        // possible. Failing that, make a one-cost move, and then a
        // two-cost one.
        //
        // After filling at least half the input grid, we no longer accept
        // cost-2 moves: if that's our only option, we give up and finish.
        let maxcost = if nmoves < w * h / 2 { 2 } else { 1 };
        // A key that sorts after every real move of the same cost.
        let limit = (0..=maxcost).find_map(|cost| {
            let key = GenMove { x: 0, y: h + 1, dx: 0, dy: 0, cost };
            trees.bycost.find_rel(&key, Rel::Lt).map(|(index, _)| index)
        });
        let Some(limit) = limit else { break };

        let index = rs.upto((limit + 1) as _) as usize;
        let mv = *trees.bycost.index(index).unwrap();

        grid[(mv.y * w + mv.x) as usize] = GRID_HOLE;
        grid[((mv.y + mv.dy) * w + (mv.x + mv.dx)) as usize] = GRID_PEG;
        grid[((mv.y + 2 * mv.dy) * w + (mv.x + 2 * mv.dx)) as usize] = GRID_PEG;

        for i in 0..=2 {
            update_moves(grid, w, h, mv.x + i * mv.dx, mv.y + i * mv.dy, &mut trees);
        }

        nmoves += 1;
    }
}

fn pegs_generate(grid: &mut [u8], w: i32, h: i32, rs: &mut RandomState) {
    loop {
        grid.fill(GRID_OBST);
        grid[((h / 2) * w + (w / 2)) as usize] = GRID_PEG;
        pegs_genmoves(grid, w, h, rs);

        let used = |x: i32, y: i32| grid[(y * w + x) as usize] != GRID_OBST;
        let left = (0..h).any(|y| used(0, y));
        let right = (0..h).any(|y| used(w - 1, y));
        let top = (0..w).any(|x| used(x, 0));
        let bottom = (0..w).any(|x| used(x, h - 1));
        if left && right && top && bottom {
            break;
        }
        // Insufficient extent; try again.
    }
}

/// Reads "sx,sy-tx,ty" as `sscanf("%d,%d-%d,%d")` would.
fn parse_move(mv: &[u8]) -> Option<[i32; 4]> {
    let (sx, rest) = scan_int(mv)?;
    let (sy, rest) = scan_int(rest.strip_prefix(b",")?)?;
    let (tx, rest) = scan_int(rest.strip_prefix(b"-")?)?;
    let (ty, _) = scan_int(rest.strip_prefix(b",")?)?;
    Some([sx, sy, tx, ty])
}

/// Whether (dx, dy) is exactly two squares along one axis.
fn is_jump(dx: i32, dy: i32) -> bool {
    dx.abs().max(dy.abs()) == 2 && dx.abs().min(dy.abs()) == 0
}

fn draw_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, v: u8, bgcolour: i32) {
    let ts = ds.tilesize;
    let mut v = v;
    let mut cursor = false;
    let mut jumping = false;

    if bgcolour >= 0 {
        dr.rect(x, y, ts, ts, bgcolour);
    }
    if v >= GRID_JUMPING {
        jumping = true;
        v -= GRID_JUMPING;
    }
    if v >= GRID_CURSOR {
        cursor = true;
        v -= GRID_CURSOR;
    }

    if v == GRID_HOLE {
        let bg = if cursor { COL_HIGHLIGHT } else { COL_LOWLIGHT };
        assert!(!jumping); // can't jump from a hole!
        dr.circle(x + ts / 2, y + ts / 2, ts / 4, bg, bg);
    } else if v == GRID_PEG {
        let bg = if cursor || jumping { COL_CURSOR } else { COL_PEG };
        dr.circle(x + ts / 2, y + ts / 2, ts / 3, bg, bg);
        let bg = if !cursor || jumping { COL_PEG } else { COL_CURSOR };
        dr.circle(x + ts / 2, y + ts / 2, ts / 4, bg, bg);
    }

    dr.update(x, y, ts, ts);
}

pub struct Pegs;

impl Game for Pegs {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Pegs";
    const WINHELP_TOPIC: &'static CStr = c"games.pegs";
    const HTMLHELP_TOPIC: &'static CStr = c"pegs";
    const CAN_SOLVE: bool = false;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 7, h: 7, board_type: TYPE_CROSS }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        let mut name = String::from(TITLE_TYPES[p.board_type as usize]);
        if p.board_type == TYPE_CROSS || p.board_type == TYPE_RANDOM {
            name.push_str(&format!(" {}x{}", p.w, p.h));
        }
        Some((name, p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        let mut rest = &string[digits(string)..];
        if let Some(height) = rest.strip_prefix(b"x") {
            params.h = atoi(height);
            rest = &height[digits(height)..];
        } else {
            params.h = params.w;
        }

        if let Some(i) = LOWER_TYPES.iter().position(|t| t.as_bytes() == rest) {
            params.board_type = i as i32;
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.w, params.h);
        if full {
            ret.push_str(LOWER_TYPES[params.board_type as usize]);
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Board type",
                kw: None,
                names: c":Cross:Octagon:Random",
                kws: None,
                selected: params.board_type,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), board_type: cfg.choice(2) }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        let (w, h) = (params.w, params.h);
        if full && (w <= 3 || h <= 3) {
            return Some(c"Width and height must both be greater than three");
        }
        if w < 1 || h < 1 {
            return Some(c"Width and height must both be at least one");
        }
        if w > i32::MAX / h {
            return Some(c"Width times height must not be unreasonably large");
        }

        // At http://www.gibell.net/pegsolitaire/GenCross/GenCrossBoards0.html
        // George I. Bell asserts that various generalised cross-shaped
        // boards are soluble starting (and finishing) with the centre
        // hole. We permit the symmetric ones.
        if full && params.board_type == TYPE_CROSS {
            let supported = [(9, 5), (5, 9), (9, 9), (7, 5), (5, 7), (9, 7), (7, 9), (7, 7)];
            if !supported.contains(&(w, h)) {
                return Some(c"This board type is only supported at 5x7, 5x9, 7x7, 7x9, and 9x9");
            }
        }

        // It might be possible to implement generalisations of Octagon,
        // but only with a proof that they're all soluble. For the moment
        // it is disallowed at any size other than the standard one.
        if full && params.board_type == TYPE_OCTAGON && (w != 7 || h != 7) {
            return Some(c"This board type is only supported at 7x7");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w, params.h);
        let mut grid = vec![GRID_OBST; (w * h) as usize];

        if params.board_type == TYPE_RANDOM {
            pegs_generate(&mut grid, w, h, rs);
        } else {
            for y in 0..h {
                for x in 0..w {
                    let cx = (x - w / 2).abs();
                    let cy = (y - h / 2).abs();
                    grid[(y * w + x) as usize] = match params.board_type {
                        TYPE_CROSS => {
                            if cx == 0 && cy == 0 {
                                GRID_HOLE
                            } else if cx > 1 && cy > 1 {
                                GRID_OBST
                            } else {
                                GRID_PEG
                            }
                        }
                        TYPE_OCTAGON => {
                            if cx + cy > 1 + w.max(h) / 2 {
                                GRID_OBST
                            } else {
                                GRID_PEG
                            }
                        }
                        _ => GRID_OBST,
                    };
                }
            }

            if params.board_type == TYPE_OCTAGON {
                // The octagonal (European) solitaire layout is actually
                // insoluble with the starting hole at the centre. Colour
                // the board diagonally in stripes of three colours; any
                // move changes the number of pegs on each colour by one,
                // so the parity of all three counts flips on every move.
                // With the centre empty all three start even, so after 35
                // moves all three would be odd, which is impossible with
                // one peg left. The same argument, striping in either
                // direction, rules out all but these starting holes:
                //
                //     Y n Y
                //   n n Y n n
                // Y n n Y n n Y
                // n Y Y n Y Y n
                // Y n n Y n n Y
                //   n n Y n n
                //     Y n Y
                //
                // and those all turn out to be soluble. Rather than
                // picking equiprobably from those positions, pick
                // equiprobably from the three equivalence classes.
                let sign = |rs: &mut RandomState| rs.upto(2) as i32 * 2 - 1; // +1 or -1
                let (dx, dy);
                match rs.upto(3) {
                    0 => {
                        // Remove a random corner piece.
                        let (x, y) = (sign(rs), sign(rs));
                        (dx, dy) = if rs.upto(2) != 0 { (x, y * 3) } else { (x * 3, y) };
                    }
                    1 => {
                        // Remove a random piece two from the centre.
                        let d = 2 * sign(rs);
                        (dx, dy) = if rs.upto(2) != 0 { (d, 0) } else { (0, d) };
                    }
                    _ => {
                        // Remove a random piece one from the centre.
                        let d = sign(rs);
                        (dx, dy) = if rs.upto(2) != 0 { (d, 0) } else { (0, d) };
                    }
                }
                grid[((3 + dy) * w + (3 + dx)) as usize] = GRID_HOLE;
            }
        }

        // The description is simply a long list of P for peg, H for hole
        // or O for obstacle.
        let desc = grid
            .iter()
            .map(|&v| match v {
                GRID_PEG => 'P',
                GRID_HOLE => 'H',
                _ => 'O',
            })
            .collect();
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        if (params.w * params.h) as usize != desc.len() {
            return Some(c"Game description is wrong length");
        }
        if !desc.iter().all(|c| b"PHO".contains(c)) {
            return Some(c"Invalid character in game description");
        }
        // The minimal soluble game has two pegs and a hole: "3x1:PPH".
        if desc.iter().filter(|&&c| c == b'P').count() < 2 {
            return Some(c"Too few pegs in game description");
        }
        if !desc.contains(&b'H') {
            return Some(c"Too few holes in game description");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w, params.h);
        let grid = desc[..(w * h) as usize]
            .iter()
            .map(|&c| match c {
                b'P' => GRID_PEG,
                b'H' => GRID_HOLE,
                _ => GRID_OBST,
            })
            .collect();
        State { w, h, completed: false, grid }
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let mut ret = String::with_capacity(((state.w + 1) * state.h) as usize);
        for row in state.grid.chunks(state.w as usize) {
            ret.extend(row.iter().map(|&v| match v {
                GRID_HOLE => '-',
                GRID_PEG => '*',
                _ => ' ',
            }));
            ret.push('\n');
        }
        ret
    }

    fn new_ui(state: Option<&State>) -> Ui {
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0;
        let mut ui = Ui {
            dragging: false,
            sx: 0,
            sy: 0,
            dx: 0,
            dy: 0,
            cur_x: 0,
            cur_y: 0,
            cur_visible: visible,
            cur_jumping: false,
        };

        // Make sure we start the cursor somewhere on the grid.
        if let Some(state) = state {
            let start = (0..state.w)
                .flat_map(|x| (0..state.h).map(move |y| (x, y)))
                .find(|&(x, y)| state.grid[(y * state.w + x) as usize] != GRID_OBST);
            (ui.cur_x, ui.cur_y) = start.expect("new_ui found nowhere for cursor");
        }
        ui
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        (Vec::new(), ffi::ANDROID_ARROWS_LEFT)
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        // Cancel a drag, in case the source square has become unoccupied.
        ui.dragging = false;

        // Also, cancel a keyboard-driven jump if one is half way to being
        // input.
        ui.cur_jumping = false;

        new.completed && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                return c"";
            }
            if ui.cur_jumping {
                return c"Cancel";
            }
            if state.grid[(ui.cur_y * state.w + ui.cur_x) as usize] == GRID_PEG {
                return c"Select";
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
        let (w, h) = (state.w, state.h);
        let at = |x: i32, y: i32| state.grid[(y * w + x) as usize];

        if button == ffi::LEFT_BUTTON {
            // Left button down: we attempt to start a drag.
            //
            // There certainly shouldn't be a current drag in progress,
            // unless the midend failed to send us button events in order;
            // it has a responsibility to always get that right, so we can
            // legitimately punish it by failing an assertion.
            assert!(!ui.dragging);

            let Some(ds) = ds else { return Move::Unused };
            let (tx, ty) = (ds.tile_at(x), ds.tile_at(y));
            if tx >= 0 && tx < w && ty >= 0 && ty < h {
                return match at(tx, ty) {
                    GRID_PEG => {
                        ui.dragging = true;
                        ui.sx = tx;
                        ui.sy = ty;
                        ui.dx = x;
                        ui.dy = y;
                        ui.cur_visible = false;
                        ui.cur_jumping = false;
                        Move::UiUpdate
                    }
                    GRID_HOLE => Move::NoEffect,
                    _ => Move::Unused,
                };
            }
        } else if button == ffi::LEFT_DRAG && ui.dragging {
            // Mouse moved; just move the peg being dragged.
            ui.dx = x;
            ui.dy = y;
            return Move::UiUpdate;
        } else if button == ffi::LEFT_RELEASE && ui.dragging {
            // Button released. Identify the target square of the drag, see
            // if it represents a valid move, and if so make it.
            ui.dragging = false; // cancel the drag no matter what
            let Some(ds) = ds else { return Move::UiUpdate };
            let (tx, ty) = (ds.tile_at(x), ds.tile_at(y));
            if tx < 0 || tx >= w || ty < 0 || ty >= h {
                return Move::UiUpdate; // target out of range
            }
            let (dx, dy) = (tx - ui.sx, ty - ui.sy);
            if !is_jump(dx, dy) {
                return Move::UiUpdate; // move length was wrong
            }
            let (dx, dy) = (dx / 2, dy / 2);

            if at(tx, ty) != GRID_HOLE || at(tx - dx, ty - dy) != GRID_PEG || at(ui.sx, ui.sy) != GRID_PEG {
                return Move::UiUpdate; // grid contents were invalid
            }

            // We have a valid move. Encode it simply as source and
            // destination coordinate pairs.
            return Move::Make(format!("{},{}-{},{}", ui.sx, ui.sy, tx, ty));
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            if !ui.cur_jumping {
                // Not jumping; move cursor as usual, making sure we don't
                // leave the gameboard (which may be an irregular shape).
                let (mut cx, mut cy) = (ui.cur_x, ui.cur_y);
                move_cursor(button, &mut cx, &mut cy, w, h, false, None);
                ui.cur_visible = true;
                if at(cx, cy) != GRID_OBST {
                    ui.cur_x = cx;
                    ui.cur_y = cy;
                }
                return Move::UiUpdate;
            } else {
                // We're jumping; if the requested direction has a hole,
                // and there's a peg in the way, make the move.
                assert!(at(ui.cur_x, ui.cur_y) == GRID_PEG);
                let dx = (button == ffi::CURSOR_RIGHT) as i32 - (button == ffi::CURSOR_LEFT) as i32;
                let dy = (button == ffi::CURSOR_DOWN) as i32 - (button == ffi::CURSOR_UP) as i32;

                let (mx, my) = (ui.cur_x + dx, ui.cur_y + dy);
                let (jx, jy) = (mx + dx, my + dy);

                ui.cur_jumping = false; // reset, whatever.
                if jx >= 0 && jy >= 0 && jx < w && jy < h && at(mx, my) == GRID_PEG && at(jx, jy) == GRID_HOLE
                {
                    // Move cursor to the jumped-to location (this felt
                    // more natural while playtesting).
                    let mv = format!("{},{}-{},{}", ui.cur_x, ui.cur_y, jx, jy);
                    ui.cur_x = jx;
                    ui.cur_y = jy;
                    return Move::Make(mv);
                }
                return Move::UiUpdate;
            }
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            if ui.cur_jumping {
                ui.cur_jumping = false;
                return Move::UiUpdate;
            }
            if at(ui.cur_x, ui.cur_y) == GRID_PEG {
                // Cursor is on a peg: the next arrow move will jump.
                ui.cur_jumping = true;
                return Move::UiUpdate;
            }
            return Move::NoEffect;
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (state.w, state.h);
        let [sx, sy, tx, ty] = parse_move(mv)?;

        if sx < 0 || sx >= w || sy < 0 || sy >= h {
            return None; // source out of range
        }
        if tx < 0 || tx >= w || ty < 0 || ty >= h {
            return None; // target out of range
        }

        let (dx, dy) = (tx - sx, ty - sy);
        if !is_jump(dx, dy) {
            return None; // move length was wrong
        }
        let (mx, my) = (sx + dx / 2, sy + dy / 2);
        let (source, middle, target) =
            ((sy * w + sx) as usize, (my * w + mx) as usize, (ty * w + tx) as usize);

        if state.grid[source] != GRID_PEG || state.grid[middle] != GRID_PEG || state.grid[target] != GRID_HOLE
        {
            return None; // grid contents were invalid
        }

        let mut ret = state.clone();
        ret.grid[source] = GRID_HOLE;
        ret.grid[middle] = GRID_HOLE;
        ret.grid[target] = GRID_PEG;

        // Opinion varies on whether getting to a single peg counts as
        // completing the game, or whether that peg has to be at a specific
        // location (central in the classic cross game, for instance). For
        // now we take the former, rather lax position.
        if !ret.completed && ret.grid.iter().filter(|&&v| v == GRID_PEG).count() == 1 {
            ret.completed = true;
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 2;
        (tilesize * params.w + 2 * border, tilesize * params.h + 2 * border)
    }

    fn set_size(dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;

        assert!(tilesize > 0);

        assert!(ds.drag_background.is_none()); // set_size is never called twice
        ds.drag_background = Some(dr.blitter_new(tilesize, tilesize));
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);
        ret[COL_PEG as usize * 3..][..3].copy_from_slice(&[0.0, 0.0, 1.0]);
        ret[COL_CURSOR as usize * 3..][..3].copy_from_slice(&[0.5, 0.5, 1.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            tilesize: 0, // not decided yet
            // We can't allocate the blitter rectangle for the drag
            // background until we know what size to make it.
            drag_background: None,
            dragging: false,
            dragx: 0,
            dragy: 0,
            grid: vec![255; (state.w * state.h) as usize],
            started: false,
            bgcolour: -1,
        }
    }

    fn free_drawstate(dr: &mut Drawing, ds: DrawState) {
        if let Some(bl) = ds.drag_background {
            dr.blitter_free(bl);
        }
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
        let ts = ds.tilesize;
        let hw = ts / 16;

        let bgcolour = if flashtime > 0.0 {
            let frame = (flashtime / FLASH_FRAME) as i32;
            if frame % 2 != 0 {
                COL_LOWLIGHT
            } else {
                COL_HIGHLIGHT
            }
        } else {
            COL_BACKGROUND
        };

        // Erase the sprite currently being dragged, if any.
        if ds.dragging {
            let bl = ds.drag_background.as_ref().expect("drag background");
            dr.blitter_load(bl, ds.dragx, ds.dragy);
            dr.update(ds.dragx, ds.dragy, ts, ts);
            ds.dragging = false;
        }

        if !ds.started {
            // Draw relief marks around all the squares that aren't
            // obstacles.
            let squares: Vec<(i32, i32)> = (0..h)
                .flat_map(|y| (0..w).map(move |x| (x, y)))
                .filter(|&(x, y)| state.grid[(y * w + x) as usize] != GRID_OBST)
                .collect();

            if dr.modern() {
                // The app's look: a plain border round the board, rounded
                // where the board turns a corner outwards.
                for &(x, y) in &squares {
                    dr.round_rect(
                        ds.coord(x) - hw,
                        ds.coord(y) - hw,
                        ts + 2 * hw,
                        ts + 2 * hw,
                        2 * hw,
                        COL_LOWLIGHT,
                    );
                }
            } else {
                for &(x, y) in &squares {
                    // First pass: draw the full relief square.
                    let mut coords = [
                        ds.coord(x + 1) + hw - 1,
                        ds.coord(y) - hw,
                        ds.coord(x) - hw,
                        ds.coord(y + 1) + hw - 1,
                        ds.coord(x) - hw,
                        ds.coord(y) - hw,
                    ];
                    dr.polygon(&coords, COL_HIGHLIGHT, COL_HIGHLIGHT);
                    coords[4] = ds.coord(x + 1) + hw - 1;
                    coords[5] = ds.coord(y + 1) + hw - 1;
                    dr.polygon(&coords, COL_LOWLIGHT, COL_LOWLIGHT);
                }
                for &(x, y) in &squares {
                    // Second pass: draw everything but the two diagonal
                    // corners.
                    dr.rect(ds.coord(x) - hw, ds.coord(y) - hw, ts + hw, ts + hw, COL_HIGHLIGHT);
                    dr.rect(ds.coord(x), ds.coord(y), ts + hw, ts + hw, COL_LOWLIGHT);
                }
                for &(x, y) in &squares {
                    // Third pass: draw a trapezium on each edge.
                    for dx in 0..2 {
                        let dy = 1 - dx;
                        for s in 0..2 {
                            let sn = 2 * s - 1;
                            let c = if s != 0 { COL_LOWLIGHT } else { COL_HIGHLIGHT };

                            let mut coords = [0i32; 8];
                            coords[0] = ds.coord(x) + (s * dx) * (ts - 1);
                            coords[1] = ds.coord(y) + (s * dy) * (ts - 1);
                            coords[2] = ds.coord(x) + (s * dx + dy) * (ts - 1);
                            coords[3] = ds.coord(y) + (s * dy + dx) * (ts - 1);
                            coords[4] = coords[2] - hw * (dy - sn * dx);
                            coords[5] = coords[3] - hw * (dx - sn * dy);
                            coords[6] = coords[0] + hw * (dy + sn * dx);
                            coords[7] = coords[1] + hw * (dx + sn * dy);
                            dr.polygon(&coords, c, c);
                        }
                    }
                }
            }
            for &(x, y) in &squares {
                // Last pass: the square itself.
                dr.rect(ds.coord(x), ds.coord(y), ts, ts, COL_BACKGROUND);
            }

            ds.started = true;

            let border = ds.border();
            dr.update(0, 0, ts * w + 2 * border, ts * h + 2 * border);
        }

        // Loop over the grid redrawing anything that looks as if it needs
        // it.
        for y in 0..h {
            for x in 0..w {
                let pos = (y * w + x) as usize;
                let mut v = state.grid[pos];
                // Blank the source of a drag so it looks as if the user
                // picked the peg up physically.
                if ui.dragging && ui.sx == x && ui.sy == y && v == GRID_PEG {
                    v = GRID_HOLE;
                }

                if ui.cur_visible && ui.cur_x == x && ui.cur_y == y {
                    v += if ui.cur_jumping { GRID_JUMPING } else { GRID_CURSOR };
                }

                // Always redraw when flashing.
                if v != GRID_OBST && (bgcolour != ds.bgcolour || v != ds.grid[pos]) {
                    draw_tile(dr, ds, ds.coord(x), ds.coord(y), v, bgcolour);
                    ds.grid[pos] = v;
                }
            }
        }

        // Draw the dragging sprite if any.
        if ui.dragging {
            ds.dragging = true;
            ds.dragx = ui.dx - ts / 2;
            ds.dragy = ui.dy - ts / 2;
            let bl = ds.drag_background.as_ref().expect("drag background");
            dr.blitter_save(bl, ds.dragx, ds.dragy);
            draw_tile(dr, ds, ds.dragx, ds.dragy, GRID_PEG, -1);
        }

        ds.bgcolour = bgcolour;
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed {
            2.0 * FLASH_FRAME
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
        // Dead-end situations are assumed to be rescuable by Undo, so we
        // don't bother to identify them and return -1.
        state.completed as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    let (w, h) = (state.w, state.h);
    let ts = ds.tilesize;
    board.grid(h, w);
    let at = |x: i32, y: i32| {
        if x < 0 || x >= w || y < 0 || y >= h {
            GRID_OBST
        } else {
            state.grid[(y * w + x) as usize]
        }
    };
    for y in 0..h {
        for x in 0..w {
            let v = at(x, y);
            if v == GRID_OBST {
                continue;
            }
            let text = if v == GRID_PEG { "peg" } else { "hole" };
            let item = board.square(y, x, (ds.coord(x), ds.coord(y)), ts, String::from(text));
            if v != GRID_PEG {
                continue;
            }
            // A peg jumps over the peg beside it into the hole beyond:
            // it is dragged there.
            let from = item.middle();
            for (dx, dy, way) in [(0, -1, "up"), (0, 1, "down"), (-1, 0, "left"), (1, 0, "right")] {
                if at(x + dx, y + dy) == GRID_PEG && at(x + 2 * dx, y + 2 * dy) == GRID_HOLE {
                    let to = (from.0 + 2 * dx * ts, from.1 + 2 * dy * ts);
                    item.action(
                        format!("Jump {way}"),
                        vec![
                            (from.0, from.1, ffi::LEFT_BUTTON),
                            (to.0, to.1, ffi::LEFT_DRAG),
                            (to.0, to.1, ffi::LEFT_RELEASE),
                        ],
                    );
                }
            }
        }
    }
}

pub static DESCRIBER: crate::describe::Describer = crate::describer!(c"Pegs", State, DrawState, Ui, describe);

crate::export_game!(pegs, Pegs);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_pegs: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_pegs) }
    }

    fn game(w: i32, h: i32, desc: &str) -> State {
        let params = Params { w, h, board_type: TYPE_RANDOM };
        assert_eq!(Pegs::validate_desc(&params, desc.as_bytes()), None);
        Pegs::new_game(&params, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        Pegs::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn pegs_left(state: &State) -> usize {
        state.grid.iter().filter(|&&v| v == GRID_PEG).count()
    }

    #[test]
    fn matches_c_on_presets() {
        let presets = ["5x7cross", "7x7cross", "5x9cross", "7x9cross", "9x9cross", "7x7octagon"];
        let random = ["5x5random", "7x7random", "9x9random"];
        for params in presets.iter().chain(&random) {
            for seed in 0..8 {
                compare(c(), &pegs, Some(params), &format!("seed{seed}"), seed, 150, "");
            }
        }
        compare(c(), &pegs, None, "default", 1, 150, "");
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for params in
            ["9x5cross", "7x5cross", "9x7cross", "4x4random", "4x11random", "12x4random", "6x5random"]
        {
            for seed in 0..8 {
                compare(c(), &pegs, Some(params), &format!("odd{seed}"), seed, 120, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_random_boards() {
        // Long thin boards are left out: the generator retries until the
        // pegs reach every edge, which takes it a very long time on, say,
        // 15x50, in the C as well as here.
        let sizes = [
            ("20x20random", 60),
            ("35x18random", 40),
            ("12x30random", 20),
            ("40x40random", 30),
            ("60x60random", 10),
        ];
        for (params, steps) in sizes {
            for seed in 0..3 {
                compare(c(), &pegs, Some(params), &format!("big{seed}"), seed, steps, "");
            }
        }
    }

    #[test]
    fn every_octagon_start_matches_c() {
        // The octagon picks one of sixteen starting holes; enough seeds to
        // see them all.
        let mut starts = alloc::collections::BTreeSet::new();
        for seed in 0..200 {
            let seed = format!("oct{seed}");
            let a = Session::new(c(), Some("7x7octagon"), &seed);
            let b = Session::new(&pegs, Some("7x7octagon"), &seed);
            assert_same(&seed, &a.transcript(), &b.transcript());

            let mut rs = RandomState::new(seed.as_bytes());
            let desc = Pegs::new_desc(&Params { w: 7, h: 7, board_type: TYPE_OCTAGON }, &mut rs, false).desc;
            assert_eq!(desc.matches('H').count(), 1);
            starts.insert(desc.find('H').unwrap());
        }
        let allowed = [2, 4, 10, 14, 17, 20, 22, 23, 25, 26, 28, 31, 34, 38, 44, 46];
        assert!(starts.iter().all(|s| allowed.contains(s)), "{starts:?}");
        assert_eq!(starts.len(), allowed.len(), "{starts:?}");
    }

    #[test]
    fn matches_c_through_keyboard_jumps_and_drags() {
        // A fixed sequence on the English board that uses the cursor to
        // jump, cancels a jump, and drags a peg both validly and not.
        let run = |game: &'static GameTable| {
            let mut s = Session::new(game, Some("7x7cross"), "keys");
            let px = |x: i32| 16 + 33 * x + 16;
            let keys = [
                ffi::CURSOR_SELECT,
                ffi::CURSOR_RIGHT,
                ffi::CURSOR_RIGHT,
                ffi::CURSOR_DOWN,
                ffi::CURSOR_SELECT,
                ffi::CURSOR_SELECT,
                ffi::CURSOR_SELECT2,
                ffi::CURSOR_DOWN,
                ffi::CURSOR_UP,
                ffi::CURSOR_SELECT,
                ffi::CURSOR_LEFT,
                ffi::CURSOR_SELECT,
                ffi::CURSOR_UP,
            ];
            for key in keys {
                s.key(0, 0, key);
            }
            // Drag (3,5) up over (3,4) into the hole at (3,3).
            s.key(px(3), px(5), ffi::LEFT_BUTTON);
            s.key(px(3) + 4, px(4), ffi::LEFT_DRAG);
            s.key(px(3), px(3), ffi::LEFT_RELEASE);
            // A diagonal drag, a drag off the board and a click on a hole
            // do nothing.
            s.key(px(2), px(2), ffi::LEFT_BUTTON);
            s.key(px(4), px(4), ffi::LEFT_RELEASE);
            s.key(px(2), px(2), ffi::LEFT_BUTTON);
            s.key(-50, px(2), ffi::LEFT_DRAG);
            s.key(-50, px(2), ffi::LEFT_RELEASE);
            s.key(px(3), px(4), ffi::LEFT_BUTTON);
            s.key(px(3), px(4), ffi::LEFT_RELEASE);
            s.key(px(0), px(0), ffi::LEFT_BUTTON);
            s.key(px(0), px(0), ffi::LEFT_RELEASE);
            s.transcript()
        };
        assert_same("keys and drags", &run(c()), &run(&pegs));
    }

    #[test]
    fn rejects_bad_params_like_c() {
        let all = [
            "3x3random",
            "0x0",
            "x",
            "7x7",
            "6x6cross",
            "9x9octagon",
            "8x8octagon",
            "70000x70000random",
            "7x7Cross",
            "7x7randomx",
            "-4x-4random",
        ];
        for params in all {
            let a = Session::new(c(), Some(params), "s");
            let b = Session::new(&pegs, Some(params), "s");
            assert_same(params, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, expected) in [
            ("7", Params { w: 7, h: 7, board_type: TYPE_CROSS }),
            ("5x9", Params { w: 5, h: 9, board_type: TYPE_CROSS }),
            ("7x7octagon", Params { w: 7, h: 7, board_type: TYPE_OCTAGON }),
            ("12x4random", Params { w: 12, h: 4, board_type: TYPE_RANDOM }),
            // Only an exact type name counts.
            ("12x4randomly", Params { w: 12, h: 4, board_type: TYPE_CROSS }),
        ] {
            let mut p = Pegs::default_params();
            Pegs::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, expected, "{text}");
            let mut q = Pegs::default_params();
            Pegs::decode_params(&mut q, Pegs::encode_params(&p, true).as_bytes());
            assert_eq!(q, p, "{text} re-encoded");
        }
        assert_eq!(Pegs::encode_params(&Params { w: 5, h: 9, board_type: TYPE_RANDOM }, false), "5x9");
        let names: Vec<String> = (0..9).map(|i| Pegs::fetch_preset(i).unwrap().0).collect();
        assert_eq!(names[0], "Cross 5x7");
        assert_eq!(names[5], "Octagon");
        assert_eq!(names[8], "Random 9x9");
        assert!(Pegs::fetch_preset(9).is_none() && Pegs::fetch_preset(-1).is_none());
    }

    #[test]
    fn validate_params_reports_each_kind_of_error() {
        let check = |w, h, board_type, full| {
            Pegs::validate_params(&Params { w, h, board_type }, full).map(|e| e.to_str().unwrap())
        };
        assert_eq!(check(4, 4, TYPE_RANDOM, true), None);
        assert_eq!(check(3, 9, TYPE_RANDOM, true), Some("Width and height must both be greater than three"));
        // A saved game may be any size.
        assert_eq!(check(3, 1, TYPE_RANDOM, false), None);
        assert_eq!(check(0, 5, TYPE_RANDOM, false), Some("Width and height must both be at least one"));
        assert_eq!(
            check(100000, 100000, TYPE_RANDOM, true),
            Some("Width times height must not be unreasonably large")
        );
        assert_eq!(
            check(8, 8, TYPE_CROSS, true),
            Some("This board type is only supported at 5x7, 5x9, 7x7, 7x9, and 9x9")
        );
        assert_eq!(check(8, 8, TYPE_CROSS, false), None);
        assert_eq!(check(9, 5, TYPE_CROSS, true), None);
        assert_eq!(check(9, 9, TYPE_OCTAGON, true), Some("This board type is only supported at 7x7"));
        assert_eq!(check(7, 7, TYPE_OCTAGON, true), None);
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = Params { w: 3, h: 1, board_type: TYPE_RANDOM };
        let check = |desc: &str| Pegs::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("PPH"), None);
        assert_eq!(check("PP"), Some("Game description is wrong length"));
        assert_eq!(check("PPHH"), Some("Game description is wrong length"));
        assert_eq!(check("PPh"), Some("Invalid character in game description"));
        assert_eq!(check("PHO"), Some("Too few pegs in game description"));
        assert_eq!(check("PPO"), Some("Too few holes in game description"));
    }

    #[test]
    fn the_cross_board_is_the_english_one() {
        let mut rs = RandomState::new(b"any");
        let desc = Pegs::new_desc(&Params { w: 7, h: 7, board_type: TYPE_CROSS }, &mut rs, false).desc;
        let state = game(7, 7, &desc);
        assert_eq!(
            Pegs::text_format(&state),
            "  ***  \n  ***  \n*******\n***-***\n*******\n  ***  \n  ***  \n"
        );
        assert_eq!(pegs_left(&state), 32);
    }

    #[test]
    fn a_jump_removes_the_peg_in_between() {
        let state = game(4, 1, "PPHP");
        let after = play(&state, "0,0-2,0");
        assert_eq!(Pegs::text_format(&after), "--**\n");
        assert!(!after.completed);
        let done = play(&after, "3,0-1,0");
        assert_eq!(Pegs::text_format(&done), "-*--\n");
        assert!(done.completed);
        assert_eq!(Pegs::status(&done), 1);
        // The original is untouched.
        assert_eq!(Pegs::text_format(&state), "**-*\n");
    }

    #[test]
    fn illegal_moves_are_refused() {
        // * * -
        // * - *
        // - * O
        let state = game(3, 3, "PPHPHPHPO");
        for mv in ["0,0-0,2", "0,0-2,0", " 0, 0- 2, 0", "0,0-2,0 and more"] {
            assert!(Pegs::execute_move(&state, mv.as_bytes()).is_some(), "{mv:?}");
        }
        for mv in [
            "", "0,0", "0,0-2", "0,0 2,0", "0,0-1,0",  // too short
            "0,0-2,2",  // diagonal
            "0,0-0,3",  // off the board
            "-1,0-1,0", // off the board
            "2,1-0,1",  // jumps a hole
            "1,0-1,2",  // lands on a peg
            "2,0-0,0",  // starts from a hole
            "0,1-2,1",  // lands on a peg
            "2,1-2,3",  // off the board
        ] {
            assert!(Pegs::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
    }

    #[test]
    fn random_boards_touch_every_edge_and_can_be_cleared() {
        // The generator works backwards from a single peg, so undoing its
        // moves solves the board. Replay its choices here to check that.
        for (seed, w, h) in [("a", 5, 5), ("b", 9, 9), ("c", 4, 13), ("d", 25, 17)] {
            let params = Params { w, h, board_type: TYPE_RANDOM };
            let mut rs = RandomState::new(seed.as_bytes());
            let desc = Pegs::new_desc(&params, &mut rs, false).desc;
            assert_eq!(Pegs::validate_desc(&params, desc.as_bytes()), None);
            let state = Pegs::new_game(&params, desc.as_bytes());

            let used = |x: i32, y: i32| state.grid[(y * w + x) as usize] != GRID_OBST;
            assert!((0..h).any(|y| used(0, y)) && (0..h).any(|y| used(w - 1, y)), "{desc}");
            assert!((0..w).any(|x| used(x, 0)) && (0..w).any(|x| used(x, h - 1)), "{desc}");
            assert!(pegs_left(&state) >= 2);

            // A depth-first search finds a solution quickly on the small
            // boards; on the large ones just check that some move exists.
            if w * h <= 25 {
                assert!(solvable(&state), "{desc}");
            } else {
                assert!(!legal_moves(&state).is_empty());
            }
        }
    }

    fn legal_moves(state: &State) -> Vec<String> {
        let mut moves = Vec::new();
        for y in 0..state.h {
            for x in 0..state.w {
                for (dx, dy) in [(2, 0), (-2, 0), (0, 2), (0, -2)] {
                    let mv = format!("{},{}-{},{}", x, y, x + dx, y + dy);
                    if Pegs::execute_move(state, mv.as_bytes()).is_some() {
                        moves.push(mv);
                    }
                }
            }
        }
        moves
    }

    fn solvable(state: &State) -> bool {
        state.completed || legal_moves(state).iter().any(|mv| solvable(&play(state, mv)))
    }

    #[test]
    fn the_cursor_starts_on_the_board_and_stays_there() {
        // O O *
        // * - *
        let state = game(3, 2, "OOPPHP");
        let mut ui = Pegs::new_ui(Some(&state));
        assert_eq!((ui.cur_x, ui.cur_y), (0, 1));
        // Up from (0,1) is an obstacle: the cursor shows but does not move.
        assert_eq!(Pegs::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y, ui.cur_visible), (0, 1, true));
        // Select the peg, then jump right over nothing: refused, and the
        // jump is cancelled.
        assert_eq!(Pegs::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(Pegs::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "Cancel");
        assert_eq!(Pegs::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert!(!ui.cur_jumping);
        // Move to the right-hand peg and jump left over... a hole: refused.
        Pegs::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_RIGHT);
        assert_eq!(Pegs::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_SELECT), Move::NoEffect);
        assert_eq!(Pegs::current_key_label(&ui, &state, ffi::CURSOR_SELECT).to_str().unwrap(), "");
    }

    #[test]
    fn a_keyboard_jump_makes_the_move_and_follows_the_peg() {
        let state = game(4, 1, "PPHP");
        let mut ui = Pegs::new_ui(Some(&state));
        ui.cur_visible = true;
        assert_eq!(Pegs::current_key_label(&ui, &state, ffi::CURSOR_SELECT2).to_str().unwrap(), "Select");
        Pegs::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_SELECT);
        let mv = Pegs::interpret_move(&state, &mut ui, None, 0, 0, ffi::CURSOR_RIGHT);
        assert_eq!(mv, Move::Make(String::from("0,0-2,0")));
        assert_eq!((ui.cur_x, ui.cur_y), (2, 0));
    }
}
