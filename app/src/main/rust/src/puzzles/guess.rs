//! Guess: a Mastermind clone.
//!
//! Ported from `guess.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{
    move_cursor, Blitter, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc,
};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, bin2hex, digits, hex2bin, obfuscate_bitmap};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::Cell;
use core::ffi::CStr;
use core::fmt::Write;

const COL_BACKGROUND: i32 = 0;
const COL_FRAME: i32 = 1;
const COL_CURSOR: i32 = 2;
const COL_FLASH: i32 = 3;
const COL_HOLD: i32 = 4;
/// Must be `COL_1 - 1`.
const COL_EMPTY: i32 = 5;
const COL_1: i32 = 6;
const COL_CORRECTPLACE: i32 = 16;
const COL_CORRECTCOLOUR: i32 = 17;
const NCOLOURS: usize = 18;

const FEEDBACK_CORRECTPLACE: i32 = 1;
const FEEDBACK_CORRECTCOLOUR: i32 = 2;

// Pegs can have these flags OR'ed into them.
const PEG_CURSOR: i32 = 0x1000;
const PEG_HOLD: i32 = 0x2000;
const PEG_LABELLED: i32 = 0x4000;
const PEG_FLAGS: i32 = PEG_CURSOR | PEG_HOLD | PEG_LABELLED;
/// The colour held ready, to be put in by touching holes (the app's own).
const PEG_ARMED: i32 = 0x8000;
/// A peg shown to be right at the end of a game (see `Ui::extras`).
const PEG_RIGHT: i32 = 0x10000;

/// At the end of a game the app has the pegs that were right ringed one
/// after another, this long apart, or sooner so that a long row does not
/// take more than `ENDING_LIMIT` in all.
const ENDING_STEP: f32 = 0.3;
const ENDING_LIMIT: f32 = 2.4;

fn ending_step(npegs: i32) -> f32 {
    ENDING_STEP.min(ENDING_LIMIT / (npegs + 1) as f32)
}
/// What `Ui::armed` holds when it is the clearing peg that is held ready.
const ARMED_CLEAR: i32 = -1;

const PEG_PREFER_SZ: i32 = 32;

// The next three are multipliers for the peg size. It looks much nicer if
// (2*PEG_HINT) + PEG_GAP = 1.0, as the hints are formatted like that.
const PEG_GAP: f64 = 0.10;
const PEG_HINT: f64 = 0.35;
const BORDER: f64 = 0.5;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub ncolours: i32,
    pub npegs: i32,
    pub nguesses: i32,
    pub allow_blank: bool,
    pub allow_multiple: bool,
}

/// A row of pegs and the feedback given for it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct PegRow {
    /// 0 is 'empty'.
    pegs: Vec<i32>,
    /// May well be unused.
    feedback: Vec<i32>,
}

impl PegRow {
    fn new(npegs: i32) -> PegRow {
        PegRow { pegs: vec![0; npegs as usize], feedback: vec![0; npegs as usize] }
    }

    /// A row that matches nothing, so that it is drawn afresh.
    fn invalid(npegs: i32) -> PegRow {
        PegRow { pegs: vec![-1; npegs as usize], feedback: vec![-1; npegs as usize] }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    params: Params,
    /// One row per guess allowed.
    guesses: Vec<PegRow>,
    holds: Vec<bool>,
    solution: PegRow,
    /// From 0 to nguesses-1; if it reaches nguesses they've lost.
    next_go: i32,
    /// +1 = win, -1 = lose, 0 = still playing.
    solved: i32,
}

pub struct Ui {
    params: Params,
    /// The half-finished current move.
    curr_pegs: PegRow,
    holds: Vec<bool>,
    /// Position of the up-down colour picker cursor.
    colour_cur: i32,
    /// Position of the left-right peg picker cursor.
    peg_cur: i32,
    display_cur: bool,
    markable: bool,

    drag_col: i32,
    /// The centre of the peg being dragged.
    drag_x: i32,
    drag_y: i32,
    /// Peg index, if dragged from a peg of the current guess, otherwise -1.
    drag_opeg: i32,

    /// Label the colours with numbers.
    show_labels: bool,
    hint: Option<PegRow>,

    /// Set once the app has sent a tap (see `ffi::TAP`): from then on a
    /// clearing peg is shown with the colours. Never set by the events the
    /// original knows, so that without taps nothing differs from it.
    taps: bool,
    /// The colour held ready to be put in by tapping holes, `ARMED_CLEAR`
    /// for the clearing peg, 0 for none.
    armed: i32,

    /// Set by the app (`ffi::APP_EXTRAS_ON`): once a game is over, the
    /// pegs of the last guess that were right are ringed, and so are the
    /// ones they match in the solution, one after another as the game
    /// ends.
    extras: bool,
    /// An ending has begun, and neither has anything happened since nor
    /// has it been seen to run its course. A cell, as it is the drawing
    /// that sees that.
    ending: Cell<bool>,
}

/// Sizes and positions, fixed once the tile size is known.
#[derive(Clone, Copy, Default)]
struct Metrics {
    /// Peg size (diameter), etc.
    pegsz: i32,
    hintsz: i32,
    gapsz: i32,
    /// Radius of a peg and of a hint.
    pegrad: i32,
    hintrad: i32,
    border: i32,
    /// Origin of the vertical bar of colours.
    colx: i32,
    coly: i32,
    /// Origin of the guesses.
    guessx: i32,
    guessy: i32,
    /// Number of hint tiles per row.
    hintw: i32,
    w: i32,
    h: i32,
    npegs: i32,
    ncolours: i32,
    nguesses: i32,
}

impl Metrics {
    fn pegoff(&self) -> i32 {
        self.pegsz + self.gapsz
    }
    fn hintoff(&self) -> i32 {
        self.hintsz + self.gapsz
    }
    fn cgap(&self) -> i32 {
        (self.gapsz / 2).max(1)
    }
    fn col_y(&self, c: i32) -> i32 {
        self.coly + c * self.pegoff()
    }
    fn guess_x(&self, p: i32) -> i32 {
        self.guessx + p * self.pegoff()
    }
    fn guess_y(&self, g: i32) -> i32 {
        self.guessy + g * self.pegoff()
    }
    fn guess_w(&self) -> i32 {
        self.npegs * self.pegoff()
    }
    fn guess_h(&self) -> i32 {
        self.nguesses * self.pegoff()
    }
    fn hint_x(&self) -> i32 {
        self.guessx + self.guess_w() + self.gapsz
    }
    fn hint_y(&self, g: i32) -> i32 {
        self.guessy + (self.pegsz - self.hintoff() - self.hintsz) / 2 + g * self.pegoff()
    }
    fn hint_w(&self) -> i32 {
        self.hintw * self.hintoff() - self.gapsz
    }
    fn soln_y(&self) -> i32 {
        self.guessy + self.guess_h() + self.gapsz + 2
    }
    /// Where the clearing peg goes, under the colours: nowhere when the
    /// colours fill the height (more colours than guesses).
    fn clear_y(&self) -> Option<i32> {
        let y = self.col_y(self.ncolours);
        (y + self.pegsz + self.cgap() <= self.h).then_some(y)
    }
}

pub struct DrawState {
    m: Metrics,
    /// Same size as the state's guesses.
    guesses: Vec<PegRow>,
    /// Only displayed if the state is solved.
    solution: PegRow,
    /// Length ncolours, not npegs.
    colours: PegRow,
    started: bool,
    solved: i32,
    next_go: i32,
    blit_peg: Option<Blitter>,
    drag_col: i32,
    blit_ox: i32,
    blit_oy: i32,
    /// What is drawn of the clearing peg: -1 nothing, 0 the peg, or
    /// `PEG_ARMED` the peg held ready.
    clear: i32,
    /// The ending in progress has been seen moving.
    ending_seen: bool,
}

const PRESETS: [(&str, Params); 2] = [
    ("Standard", Params { ncolours: 6, npegs: 4, nguesses: 10, allow_blank: false, allow_multiple: true }),
    ("Super", Params { ncolours: 8, npegs: 5, nguesses: 12, allow_blank: false, allow_multiple: true }),
];

/// Whether a row may be submitted as a guess.
fn is_markable(params: &Params, pegs: &PegRow) -> bool {
    let mut colcount = vec![0; params.ncolours.max(0) as usize];
    let nrequired = if params.allow_blank { 1 } else { params.npegs };

    let mut nset = 0;
    for &c in &pegs.pegs[..params.npegs.max(0) as usize] {
        if c > 0 {
            assert!(c <= params.ncolours);
            colcount[c as usize - 1] += 1;
            nset += 1;
        }
    }
    if nset < nrequired {
        return false;
    }

    params.allow_multiple || colcount.iter().all(|&n| n <= 1)
}

fn set_peg(params: &Params, ui: &mut Ui, peg: i32, col: i32) {
    ui.curr_pegs.pegs[peg as usize] = col;
    ui.markable = is_markable(params, &ui.curr_pegs);
    // A row that can no longer be submitted (a peg was dragged out of it)
    // must not leave the cursor on the submit position, or pressing select
    // there sends a move that execute_move refuses. (The original C aborted
    // on that; it is fixed in the copy kept in this repository too.)
    if !ui.markable && ui.peg_cur == params.npegs {
        ui.peg_cur = 0;
    }
}

/// Fills in the feedback for `guess` against `solution` and returns the
/// number of pegs in the right place.
fn mark_pegs(row: &mut PegRow, solution: &PegRow, ncols: i32) -> i32 {
    let npegs = row.pegs.len();
    assert!(npegs == solution.pegs.len());

    let nc_place = row.pegs.iter().zip(&solution.pegs).filter(|(a, b)| a == b).count() as i32;

    // Slight bit of cleverness: the formula from
    // http://mathworld.wolfram.com/Mastermind.html gives
    //
    // nc_colour = sum(colours, min(#solution, #row)) - nc_place
    //
    // probably due to Knuth.
    let mut nc_colour = 0;
    for i in 1..=ncols {
        let n_guess = row.pegs.iter().filter(|&&p| p == i).count() as i32;
        let n_solution = solution.pegs.iter().filter(|&&p| p == i).count() as i32;
        nc_colour += n_guess.min(n_solution);
    }
    nc_colour -= nc_place;

    assert!(nc_colour + nc_place <= npegs as i32);

    row.feedback.fill(0);
    let mut j = 0;
    for _ in 0..nc_place {
        row.feedback[j] = FEEDBACK_CORRECTPLACE;
        j += 1;
    }
    for _ in 0..nc_colour {
        row.feedback[j] = FEEDBACK_CORRECTCOLOUR;
        j += 1;
    }

    nc_place
}

/// A row of pegs as text: numbers separated by commas, with an underscore
/// after each held peg.
fn encode_pegs(out: &mut String, pegs: &PegRow, holds: &[bool]) {
    for (i, peg) in pegs.pegs.iter().enumerate() {
        let _ = write!(out, "{}{}{}", if i == 0 { "" } else { "," }, peg, if holds[i] { "_" } else { "" });
    }
}

fn encode_move(ui: &Ui) -> Move {
    let mut buf = String::from("G");
    encode_pegs(&mut buf, &ui.curr_pegs, &ui.holds);
    Move::Make(buf)
}

/// Suggests the lexicographically first row consistent with all previous
/// feedback. This is not only a useful hint, but also a reasonable
/// strategy if applied consistently.
///
/// With 4 pegs and 6 colours, using the hint every turn never needs the
/// tenth guess. With 5 pegs and 8 colours one solution, {8, 8, 5, 6, 7},
/// takes thirteen.
fn compute_hint(state: &State, ui: &mut Ui) {
    let params = &state.params;
    let npegs = params.npegs as usize;
    let past = &state.guesses[..state.next_go as usize];

    // For large values of npegs and ncolours, the lexicographically next
    // guess may take a while to find. Finding upper and lower limits on
    // which colours we have to consider will speed this up, as will
    // caching our progress from one invocation to the next. The latter
    // strategy works, since if we have ruled out a candidate we will never
    // reverse this judgment in the light of new information. Removing
    // information, i.e. undo, makes us forget our progress entirely.
    let mut maxcolour = past.iter().flat_map(|g| &g.pegs).copied().fold(0, i32::max);
    maxcolour = if params.allow_multiple {
        (maxcolour + 1).min(params.ncolours)
    } else {
        (maxcolour + params.npegs).min(params.ncolours)
    };

    // A guess entirely in one colour that scored nothing rules that colour
    // out, if it is the lowest one still in play.
    let mut mincolour = 1;
    while past.iter().any(|g| g.feedback[0] == 0 && g.pegs.iter().all(|&p| p == mincolour)) {
        mincolour += 1;
    }

    let mut hint =
        ui.hint.take().unwrap_or_else(|| PegRow { pegs: vec![1; npegs], feedback: vec![0; npegs] });

    while hint.pegs[0] <= params.ncolours {
        let consistent = is_markable(params, &hint)
            && past.iter().all(|past_row| {
                mark_pegs(&mut hint, past_row, maxcolour);
                hint.feedback == past_row.feedback
            });
        if consistent {
            // A valid guess was found; install it and return.
            ui.curr_pegs.pegs.copy_from_slice(&hint.pegs);
            ui.hint = Some(hint);

            ui.markable = true;
            ui.peg_cur = params.npegs;
            ui.display_cur = true;
            return;
        }

        // Step to the next row, like an odometer, except that the first
        // peg is allowed to run on past the highest colour.
        let mut i = npegs - 1;
        loop {
            hint.pegs[i] += 1;
            if i == 0 || hint.pegs[i] <= maxcolour {
                break;
            }
            hint.pegs[i] = mincolour;
            i -= 1;
        }
    }
    ui.hint = Some(hint);
    // No solution is compatible with the given hints. Impossible!

    // For some values of npegs and ncolours, the hinting function takes a
    // long time to complete. To visually indicate completion with failure,
    // should it ever happen, update the ui in some trivial way. This gives
    // the user a sense of broken(ish)ness and futility.
    if !ui.display_cur {
        ui.display_cur = true;
    } else if params.npegs == 1 {
        ui.display_cur = false;
    } else {
        ui.peg_cur = (ui.peg_cur + 1) % params.npegs;
    }
}

/// Draws a peg; `moving` leaves what is under it alone (a peg being
/// dragged, or one with a ring already drawn for it).
fn draw_peg(dr: &mut Drawing, m: &Metrics, cx: i32, cy: i32, moving: bool, labelled: bool, col: i32) {
    let cgap = m.cgap();
    // Some platforms antialias circles, which means we shouldn't overwrite
    // a circle of one colour with a circle of another colour without
    // erasing the background first. However, if the peg is the one being
    // dragged, we don't erase the background because we _want_ it to
    // alpha-blend nicely into whatever's behind it.
    if !moving {
        dr.rect(cx - cgap, cy - cgap, m.pegsz + cgap * 2, m.pegsz + cgap * 2, COL_BACKGROUND);
    }
    if m.pegrad > 0 {
        let outline = if col != 0 { COL_FRAME } else { COL_EMPTY };
        dr.circle(cx + m.pegrad, cy + m.pegrad, m.pegrad, COL_EMPTY + col, outline);
    } else {
        dr.rect(cx, cy, m.pegsz, m.pegsz, COL_EMPTY + col);
    }

    if labelled && col != 0 {
        dr.label(
            cx + m.pegrad,
            cy + m.pegrad,
            ffi::FONT_VARIABLE,
            m.pegrad,
            ffi::ALIGN_HCENTRE | ffi::ALIGN_VCENTRE,
            COL_FRAME,
            &format!("{}", col % 10),
        );
    }

    dr.update(cx - cgap, cy - cgap, m.pegsz + cgap * 2, m.pegsz + cgap * 2);
}

/// Draws the ring round a colour (or the clearing peg) that is held ready,
/// before the peg itself goes on top of it.
fn draw_armed_ring(dr: &mut Drawing, m: &Metrics, x: i32, y: i32) {
    let cgap = m.cgap();
    dr.rect(x - cgap, y - cgap, m.pegsz + cgap * 2, m.pegsz + cgap * 2, COL_BACKGROUND);
    dr.circle(x + m.pegrad, y + m.pegrad, m.pegrad + cgap, COL_FRAME, COL_FRAME);
}

/// Draws the clearing peg: an empty ring, struck through in red.
fn draw_clear_peg(dr: &mut Drawing, m: &Metrics, x: i32, y: i32, armed: bool) {
    let cgap = m.cgap();
    dr.rect(x - cgap, y - cgap, m.pegsz + cgap * 2, m.pegsz + cgap * 2, COL_BACKGROUND);
    if armed {
        dr.circle(x + m.pegrad, y + m.pegrad, m.pegrad + cgap, COL_FRAME, COL_FRAME);
    }
    dr.circle(x + m.pegrad, y + m.pegrad, m.pegrad, COL_BACKGROUND, COL_FRAME);
    // The stroke runs corner to corner of the square inside the circle.
    let d = m.pegrad * 7 / 10;
    let (cx, cy) = (x + m.pegrad, y + m.pegrad);
    dr.line(cx - d, cy + d, cx + d, cy - d, COL_1);
    dr.update(x - cgap, y - cgap, m.pegsz + cgap * 2, m.pegsz + cgap * 2);
}

fn draw_cursor(dr: &mut Drawing, m: &Metrics, x: i32, y: i32) {
    let cgap = m.cgap();
    dr.circle(x + m.pegrad, y + m.pegrad, m.pegrad + cgap, -1, COL_CURSOR);

    dr.update(x - cgap, y - cgap, m.pegsz + cgap * 2, m.pegsz + cgap * 2);
}

/// Draws a row of pegs: guess number `guess`, or the solution for -1.
fn guess_redraw(
    dr: &mut Drawing,
    ds: &mut DrawState,
    row: i32,
    src: Option<&PegRow>,
    holds: Option<&[bool]>,
    cur_col: i32,
    force: bool,
    labelled: bool,
    right: &[bool],
) {
    let m = ds.m;
    let (dest, rowx, rowy) = if row == -1 {
        (&mut ds.solution, m.guessx, m.soln_y())
    } else {
        (&mut ds.guesses[row as usize], m.guess_x(0), m.guess_y(row))
    };
    if let Some(src) = src {
        assert!(src.pegs.len() == dest.pegs.len());
    }

    for i in 0..dest.pegs.len() {
        let x = rowx + m.pegoff() * i as i32;
        let mut scol = src.map_or(0, |src| src.pegs[i]);
        if i as i32 == cur_col {
            scol |= PEG_CURSOR;
        }
        if holds.is_some_and(|holds| holds[i]) {
            scol |= PEG_HOLD;
        }
        if labelled {
            scol |= PEG_LABELLED;
        }
        let ringed = right.get(i) == Some(&true);
        if ringed {
            scol |= PEG_RIGHT;
        }
        if dest.pegs[i] != scol || force {
            if ringed {
                draw_armed_ring(dr, &m, x, rowy);
            }
            draw_peg(dr, &m, x, rowy, ringed, labelled, scol & !(PEG_FLAGS | PEG_RIGHT));
            if scol & PEG_CURSOR != 0 {
                draw_cursor(dr, &m, x, rowy);
            }
            // Hold marker.
            let marker_y = rowy + m.pegsz + m.gapsz / 2 - 2;
            if scol & PEG_HOLD != 0 {
                dr.rect(x, marker_y, m.pegsz, 2, COL_HOLD);
            }
            dr.update(x, marker_y, m.pegsz, 2);
        }
        dest.pegs[i] = scol;
    }
}

fn hint_redraw(
    dr: &mut Drawing,
    ds: &mut DrawState,
    row: i32,
    src: Option<&PegRow>,
    force: bool,
    cursor: bool,
    markable: bool,
) {
    let m = ds.m;
    let dest = &mut ds.guesses[row as usize];
    let emptycol = if markable { COL_FLASH } else { COL_EMPTY };

    if let Some(src) = src {
        assert!(src.pegs.len() == dest.pegs.len());
    }

    let npegs = dest.pegs.len();
    let hintlen = npegs.div_ceil(2);

    // Because of the possible presence of the cursor around this entire
    // section, we redraw all or none of it but never part.
    let mut need_redraw = false;

    for i in 0..npegs {
        let mut scol = src.map_or(0, |src| src.feedback[i]);
        if i == 0 && cursor {
            scol |= PEG_CURSOR;
        }
        if i == 0 && markable {
            scol |= PEG_HOLD;
        }
        if scol != dest.feedback[i] || force {
            need_redraw = true;
        }
        dest.feedback[i] = scol;
    }

    if need_redraw {
        let gap = m.gapsz;
        let hinth = m.hintsz + gap + m.hintsz;
        let (hx, hy) = (m.hint_x() - gap, m.hint_y(row) - gap);
        let (hw, hh) = (m.hint_w() + gap * 2, hinth + gap * 2);

        // Erase a large background rectangle.
        dr.rect(hx, hy, hw, hh, COL_BACKGROUND);

        for i in 0..npegs {
            let col = match src.map_or(0, |src| src.feedback[i]) {
                FEEDBACK_CORRECTPLACE => COL_CORRECTPLACE,
                FEEDBACK_CORRECTCOLOUR => COL_CORRECTCOLOUR,
                _ => emptycol,
            };

            let mut rowx = m.hint_x();
            let mut rowy = m.hint_y(row);
            if i < hintlen {
                rowx += m.hintoff() * i as i32;
            } else {
                rowx += m.hintoff() * (i - hintlen) as i32;
                rowy += m.hintoff();
            }
            if m.hintrad > 0 {
                let outline = if col == emptycol { emptycol } else { COL_FRAME };
                dr.circle(rowx + m.hintrad, rowy + m.hintrad, m.hintrad, col, outline);
            } else {
                dr.rect(rowx, rowy, m.hintsz, m.hintsz, col);
            }
        }
        if cursor {
            let cgap = m.cgap();
            let (x1, y1) = (hx + cgap, hy + cgap);
            let (x2, y2) = (hx + hw - cgap, hy + hh - cgap);
            dr.line(x1, y1, x2, y1, COL_CURSOR);
            dr.line(x2, y1, x2, y2, COL_CURSOR);
            dr.line(x2, y2, x1, y2, COL_CURSOR);
            dr.line(x1, y2, x1, y1, COL_CURSOR);
        }

        dr.update(hx, hy, hw, hh);
    }
}

fn currmove_redraw(dr: &mut Drawing, m: &Metrics, row: i32, col: i32) {
    let (ox, oy, off) = (m.guess_x(0), m.guess_y(row), m.pegsz / 4);

    dr.rect(ox - off - 1, oy, 2, m.pegsz, col);
    dr.update(ox - off - 1, oy, 2, m.pegsz);
}

pub struct Guess;

impl Game for Guess {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Guess";
    const WINHELP_TOPIC: &'static CStr = c"games.guess";
    const HTMLHELP_TOPIC: &'static CStr = c"guess";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = PEG_PREFER_SZ;
    const WANTS_STATUSBAR: bool = false;
    const HAS_PREFS: bool = true;
    const HAS_UI_ENCODING: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        // As far as upstream knows, this is the canonical Mastermind
        // ruleset.
        Params { ncolours: 6, npegs: 4, nguesses: 10, allow_blank: false, allow_multiple: true }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let (name, params) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((String::from(*name), params.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        *params = Self::default_params();

        let mut p = string;
        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            let field = match c {
                b'c' => &mut params.ncolours,
                b'p' => &mut params.npegs,
                b'g' => &mut params.nguesses,
                b'b' | b'B' => {
                    params.allow_blank = c == b'b';
                    continue;
                }
                b'm' | b'M' => {
                    params.allow_multiple = c == b'm';
                    continue;
                }
                _ => continue,
            };
            *field = atoi(p);
            p = &p[digits(p)..];
        }
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        format!(
            "c{}p{}g{}{}{}",
            params.ncolours,
            params.npegs,
            params.nguesses,
            if params.allow_blank { "b" } else { "B" },
            if params.allow_multiple { "m" } else { "M" }
        )
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let number = |name, value: i32| ConfigItem::String { name, kw: None, value: format!("{value}") };
        vec![
            number(c"Colours", params.ncolours),
            number(c"Pegs per guess", params.npegs),
            number(c"Guesses", params.nguesses),
            ConfigItem::Boolean { name: c"Allow blanks", kw: None, value: params.allow_blank },
            ConfigItem::Boolean { name: c"Allow duplicates", kw: None, value: params.allow_multiple },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            ncolours: atoi(cfg.string(0)),
            npegs: atoi(cfg.string(1)),
            nguesses: atoi(cfg.string(2)),
            allow_blank: cfg.boolean(3),
            allow_multiple: cfg.boolean(4),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.ncolours < 2 || params.npegs < 2 {
            return Some(c"Trivial solutions are uninteresting");
        }
        // As well as the number of colours we define, the highest colour
        // must also fit in a byte; see new_desc.
        if params.ncolours > 10 {
            return Some(c"Too many colours");
        }
        if params.nguesses < 1 {
            return Some(c"Must have at least one guess");
        }
        if !params.allow_multiple && params.ncolours < params.npegs {
            return Some(c"Disallowing multiple colours requires at least as many colours as pegs");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let mut used = vec![false; params.ncolours as usize];
        let mut bmp = Vec::with_capacity(params.npegs as usize);

        for _ in 0..params.npegs {
            let c = loop {
                let c = rs.upto(params.ncolours as _) as usize;
                if params.allow_multiple || !used[c] {
                    break c;
                }
            };
            used[c] = true;
            bmp.push(c as u8 + 1);
        }
        obfuscate_bitmap(&mut bmp, false);

        NewDesc { desc: bin2hex(&bmp), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        // The description is just an (obfuscated) bitmap of the solution;
        // check that it's the correct length and (when unobfuscated)
        // contains only sensible colours.
        if desc.len() != params.npegs as usize * 2 {
            return Some(c"Game description is wrong length");
        }
        let mut bmp = hex2bin(desc, params.npegs as usize);
        obfuscate_bitmap(&mut bmp, true);
        if bmp.iter().any(|&b| b < 1 || b as i32 > params.ncolours) {
            return Some(c"Game description is corrupted");
        }
        None
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        let keys = vec![
            KeyLabel { label: Some(String::from("Labels")), button: b'L' as i32, needs_arrows: false },
            KeyLabel { label: None, button: 8, needs_arrows: true },
        ];
        (keys, ffi::ANDROID_ARROWS_LEFT_RIGHT)
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let mut bmp = hex2bin(desc, params.npegs as usize);
        obfuscate_bitmap(&mut bmp, true);
        let mut solution = PegRow::new(params.npegs);
        for (peg, &b) in solution.pegs.iter_mut().zip(&bmp) {
            *peg = b as i32;
        }

        State {
            params: params.clone(),
            guesses: (0..params.nguesses).map(|_| PegRow::new(params.npegs)).collect(),
            holds: vec![false; params.npegs as usize],
            solution,
            next_go: 0,
            solved: 0,
        }
    }

    fn solve(_orig: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        Ok(String::from("S"))
    }

    fn new_ui(state: Option<&State>) -> Ui {
        // Without a game (as when only the preferences are wanted) there
        // are no pegs.
        let params = state.map_or(
            Params { ncolours: 0, npegs: 0, nguesses: 0, allow_blank: false, allow_multiple: false },
            |state| state.params.clone(),
        );
        Ui {
            curr_pegs: PegRow::new(params.npegs),
            holds: vec![false; params.npegs as usize],
            params,
            colour_cur: 0,
            peg_cur: 0,
            display_cur: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
            markable: false,
            drag_col: 0,
            drag_x: 0,
            drag_y: 0,
            drag_opeg: -1,
            show_labels: false,
            hint: None,
            taps: false,
            armed: 0,
            extras: false,
            ending: Cell::new(false),
        }
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Boolean {
            name: c"Label colours with numbers",
            kw: Some(c"show-labels"),
            value: ui.show_labels,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.show_labels = cfg.boolean(0);
    }

    fn encode_ui(ui: &Ui) -> Option<String> {
        // For this game it's worth storing the contents of the current
        // guess, and the current set of holds.
        let mut ret = String::new();
        encode_pegs(&mut ret, &ui.curr_pegs, &ui.holds);
        Some(ret)
    }

    fn decode_ui(ui: &mut Ui, encoding: &[u8], _state: Option<&State>) {
        let mut p = encoding;
        for i in 0..ui.curr_pegs.pegs.len() {
            let peg = atoi(p);
            // Remove invalid pegs.
            ui.curr_pegs.pegs[i] = if peg < 0 || peg > ui.params.ncolours { 0 } else { peg };
            p = &p[digits(p)..];
            // Old versions didn't store holds.
            ui.holds[i] = p.first() == Some(&b'_');
            if ui.holds[i] {
                p = &p[1..];
            }
            if p.first() == Some(&b',') {
                p = &p[1..];
            }
        }
        ui.markable = is_markable(&ui.params, &ui.curr_pegs);
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.display_cur = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        ui.ending.set(false);
        if old.is_some_and(|old| new.next_go < old.next_go) {
            ui.hint = None;
        }

        // Implement holds, clear other pegs. This does something that is
        // arguably the Right Thing even for undo.
        for i in 0..new.solution.pegs.len() {
            ui.holds[i] = new.solved == 0 && new.holds[i];
            ui.curr_pegs.pegs[i] = if new.solved != 0 || new.next_go == 0 || !ui.holds[i] {
                0
            } else {
                new.guesses[new.next_go as usize - 1].pegs[i]
            };
        }
        ui.markable = is_markable(&new.params, &ui.curr_pegs);
        // Clean up cursor position.
        if !ui.markable && ui.peg_cur == new.params.npegs {
            ui.peg_cur = 0;
        }

        new.solved > 0 && old.is_some_and(|old| old.solved == 0) && new.next_go < new.params.nguesses
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if state.solved != 0 {
            return c"";
        }
        if button == ffi::CURSOR_SELECT {
            return if ui.peg_cur == state.params.npegs { c"Submit" } else { c"Place" };
        }
        if button == ffi::CURSOR_SELECT2 && ui.peg_cur != state.params.npegs {
            return c"Hold";
        }
        c""
    }

    fn interpret_move(
        from: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let key = |c: u8| button == c as i32;
        let params = &from.params;
        let npegs = params.npegs;

        // Enable or disable labels on colours.
        if key(b'l') || key(b'L') {
            ui.show_labels = !ui.show_labels;
            return Move::UiUpdate;
        }

        // The app asks for the end of a game to be shown at more length,
        // which nothing else sends.
        if button == ffi::APP_EXTRAS_ON || button == ffi::APP_EXTRAS_OFF {
            let extras = button == ffi::APP_EXTRAS_ON;
            if ui.extras == extras {
                return Move::NoEffect;
            }
            ui.extras = extras;
            return Move::UiUpdate;
        }
        // Anything else cuts an ending short, but for the app saying that
        // taps are coming, which it does after every move.
        let announcement = button == ffi::TAP && x < 0 && y < 0;
        if !announcement {
            ui.ending.set(false);
        }

        if from.solved != 0 {
            // Unused even when it cut the ending short, so that a key
            // the mid-end has a use for (undo, a new game) still gets
            // there. While the ending runs it is drawn again anyway.
            return Move::Unused;
        }

        let Some(ds) = ds else { return Move::Unused };
        let m = &ds.m;
        let guess_ox = m.guess_x(0);
        let guess_oy = m.guess_y(from.next_go);

        // One-indexed colour, zero-indexed peg of the current guess, and
        // zero-indexed peg of a past guess that the pointer is over.
        let mut over_col = 0;
        let mut over_guess = -1;
        let mut over_past_guess = None;
        let mut over_hint = false;

        // The app's own: a tap, which holds a colour ready or puts the one
        // held into a hole. (Dragging and the keys go on working as ever.)
        if button == ffi::TAP {
            let shown = !ui.taps;
            ui.taps = true;
            let in_bar = x >= m.colx && x < m.colx + m.pegoff();
            let picked = if in_bar && y >= m.coly && y < m.coly + m.ncolours * m.pegoff() {
                (y - m.coly) / m.pegoff() + 1
            } else if in_bar && m.clear_y().is_some_and(|cy| y >= cy && y < cy + m.pegoff()) {
                ARMED_CLEAR
            } else if x >= guess_ox && x < guess_ox + m.guess_w() && y >= m.guessy && y < guess_oy {
                // A peg of an earlier guess picks its colour.
                from.guesses[((y - m.guessy) / m.pegoff()) as usize].pegs
                    [((x - guess_ox) / m.pegoff()) as usize]
            } else {
                0
            };
            if picked != 0 {
                // Picking the one already held lets go of it.
                ui.armed = if ui.armed == picked { 0 } else { picked };
                return Move::UiUpdate;
            }
            if x >= guess_ox && x < m.w && y >= guess_oy && y < guess_oy + m.pegoff() {
                if x >= guess_ox + m.guess_w() {
                    if ui.markable {
                        return encode_move(ui);
                    }
                } else if ui.armed != 0 {
                    let peg = (x - guess_ox) / m.pegoff();
                    // A hole that has the colour held gives it up again.
                    let col = if ui.armed == ARMED_CLEAR || ui.curr_pegs.pegs[peg as usize] == ui.armed {
                        0
                    } else {
                        ui.armed
                    };
                    set_peg(params, ui, peg, col);
                    ui.display_cur = false;
                    return Move::UiUpdate;
                }
            }
            return if shown { Move::UiUpdate } else { Move::NoEffect };
        }

        if x >= m.colx && x < m.colx + m.pegoff() && y >= m.coly && y < m.coly + m.ncolours * m.pegoff() {
            over_col = (y - m.coly) / m.pegoff() + 1;
            assert!(over_col >= 1 && over_col <= m.ncolours);
        } else if x >= guess_ox && y >= guess_oy && y < guess_oy + m.guess_h() {
            if x < guess_ox + m.guess_w() {
                over_guess = (x - guess_ox) / m.pegoff();
                assert!(over_guess >= 0 && over_guess < npegs);
            } else {
                over_hint = true;
            }
        } else if x >= guess_ox && x < guess_ox + m.guess_w() && y >= m.guessy && y < guess_oy {
            let past_y = (y - m.guessy) / m.pegoff();
            let past_x = (x - guess_ox) / m.pegoff();
            assert!(past_y >= 0 && past_y < from.next_go);
            assert!(past_x >= 0 && past_x < npegs);
            over_past_guess = Some((past_x as usize, past_y as usize));
        }

        assert!(ds.blit_peg.is_some());

        let mut ret = Move::Unused;

        // Mouse input.
        if button == ffi::LEFT_BUTTON {
            if over_col > 0 {
                ui.drag_col = over_col;
                ui.drag_opeg = -1;
            } else if over_guess > -1 {
                let col = ui.curr_pegs.pegs[over_guess as usize];
                if col != 0 {
                    ui.drag_col = col;
                    ui.drag_opeg = over_guess;
                }
            } else if let Some((px, py)) = over_past_guess {
                let col = from.guesses[py].pegs[px];
                if col != 0 {
                    ui.drag_col = col;
                    ui.drag_opeg = -1;
                }
            }
            if ui.drag_col != 0 {
                ui.drag_x = x;
                ui.drag_y = y;
                ret = Move::UiUpdate;
            }
        } else if button == ffi::LEFT_DRAG && ui.drag_col != 0 {
            ui.drag_x = x;
            ui.drag_y = y;
            ret = Move::UiUpdate;
        } else if button == ffi::LEFT_RELEASE && ui.drag_col != 0 {
            if over_guess > -1 {
                // Drop the colour onto a peg of the guess.
                set_peg(params, ui, over_guess, ui.drag_col);
            } else if ui.drag_opeg > -1 {
                // Dragged off the guess: remove it.
                set_peg(params, ui, ui.drag_opeg, 0);
            }
            ui.drag_col = 0;
            ui.drag_opeg = -1;
            ui.display_cur = false;
            ret = Move::UiUpdate;
        } else if button == ffi::RIGHT_BUTTON {
            if over_guess > -1 {
                // A hold in the ui means 'carry this peg to the next guess
                // as well'.
                ui.holds[over_guess as usize] ^= true;
                ret = Move::UiUpdate;
            }
        } else if button == ffi::LEFT_RELEASE && over_hint && ui.markable {
            // This won't trigger at the end of a drag; that's on purpose,
            // in case you drop by mistake...
            ret = encode_move(ui);
        }

        // Keyboard input.
        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let maxcur = npegs + ui.markable as i32;

            ret = move_cursor(
                button,
                &mut ui.peg_cur,
                &mut ui.colour_cur,
                maxcur,
                params.ncolours,
                false,
                Some(&mut ui.display_cur),
            );
        } else if key(b'h') || key(b'H') || key(b'?') {
            compute_hint(from, ui);
            ret = Move::UiUpdate;
        } else if button == ffi::CURSOR_SELECT {
            ui.display_cur = true;
            if ui.peg_cur == npegs {
                ret = encode_move(ui);
            } else {
                set_peg(params, ui, ui.peg_cur, ui.colour_cur + 1);
                ret = Move::UiUpdate;
            }
        } else if ((button >= b'1' as i32 && button <= b'0' as i32 + params.ncolours)
            || (key(b'0') && params.ncolours == 10))
            && ui.peg_cur < npegs
        {
            ui.display_cur = true;
            // Number keys insert a peg and advance the cursor.
            set_peg(params, ui, ui.peg_cur, if key(b'0') { 10 } else { button - b'0' as i32 });
            if ui.peg_cur + 1 < npegs + ui.markable as i32 {
                ui.peg_cur += 1;
            }
            ret = Move::UiUpdate;
        } else if key(b'D') || key(b'd') || button == 8 {
            if ui.peg_cur == npegs {
                // The cursor is on the submit position, which has no peg.
                // (The original C read past the end of the row here; it
                // is fixed in the copy kept in this repository.)
                ret = Move::NoEffect;
            } else if !ui.display_cur || ui.curr_pegs.pegs[ui.peg_cur as usize] != 0 {
                ui.display_cur = true;
                set_peg(params, ui, ui.peg_cur, 0);
                ret = Move::UiUpdate;
            } else {
                ret = Move::NoEffect;
            }
        } else if button == ffi::CURSOR_SELECT2 {
            if ui.peg_cur == npegs {
                return Move::Unused;
            }
            ui.display_cur = true;
            ui.holds[ui.peg_cur as usize] ^= true;
            ret = Move::UiUpdate;
        }
        ret
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        if mv == b"S" {
            let mut ret = from.clone();
            ret.solved = -1;
            return Some(ret);
        }

        let mut p = mv.strip_prefix(b"G")?;
        // No guesses are allowed once the game is solved.
        if from.solved != 0 {
            return None;
        }

        let mut ret = from.clone();
        let go = from.next_go as usize;
        let min_colour = if from.params.allow_blank { 0 } else { 1 };

        for i in 0..from.solution.pegs.len() {
            let val = atoi(p);
            if val < min_colour || val > from.params.ncolours {
                return None;
            }
            ret.guesses[go].pegs[i] = val;
            p = &p[digits(p)..];
            ret.holds[i] = p.first() == Some(&b'_');
            if ret.holds[i] {
                p = &p[1..];
            }
            if p.first() == Some(&b',') {
                p = &p[1..];
            }
        }

        let nc_place = mark_pegs(&mut ret.guesses[go], &ret.solution, ret.params.ncolours);

        if nc_place == ret.params.npegs {
            ret.solved = 1; // win!
        } else {
            ret.next_go = from.next_go + 1;
            if ret.next_go >= ret.params.nguesses {
                ret.solved = -1; // lose, meaning we show the pegs.
            }
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let hintw = (params.npegs + 1) / 2;
        let (npegs, ncolours, nguesses) =
            (params.npegs as f64, params.ncolours as f64, params.nguesses as f64);

        // Border, vertical colour bar, guess pegs, guess gaps, hint pegs
        // and hint gaps.
        let hmul = BORDER * 2.0
            + 1.0 * 2.0
            + 1.0 * npegs
            + PEG_GAP * npegs
            + PEG_HINT * hintw as f64
            + PEG_GAP * (hintw - 1) as f64;

        // Border, colour pegs and colour gaps.
        let vmul_c = BORDER * 2.0 + 1.0 * ncolours + PEG_GAP * (ncolours - 1.0);

        // Border, guesses plus solution, gaps plus gap above solution.
        let vmul_g = BORDER * 2.0 + 1.0 * (nguesses + 1.0) + PEG_GAP * (nguesses + 1.0);

        let vmul = if vmul_c > vmul_g { vmul_c } else { vmul_g };

        unsafe { (sys::ceil(tilesize as f64 * hmul) as i32, sys::ceil(tilesize as f64 * vmul) as i32) }
    }

    fn set_size(dr: &mut Drawing, ds: &mut DrawState, params: &Params, tilesize: i32) {
        let m = &mut ds.m;
        m.pegsz = tilesize;

        m.hintsz = (m.pegsz as f64 * PEG_HINT) as i32;
        m.gapsz = (m.pegsz as f64 * PEG_GAP) as i32;
        m.border = (m.pegsz as f64 * BORDER) as i32;

        // Radius of a peg to fit in pegsz (which is 2r+1).
        m.pegrad = (m.pegsz - 1) / 2;
        m.hintrad = (m.hintsz - 1) / 2;

        let colh = (m.pegsz + m.gapsz) * params.ncolours - m.gapsz;
        // The guesses, then the solution.
        let guessh = (m.pegsz + m.gapsz) * params.nguesses + m.gapsz + m.pegsz;

        (m.w, m.h) = Self::compute_size(params, tilesize, None);
        m.colx = m.border;
        m.coly = (m.h - colh) / 2;

        // Border plus colours.
        m.guessx = m.border + m.pegsz * 2;
        m.guessy = (m.h - guessh) / 2;

        assert!(m.pegsz > 0);
        assert!(ds.blit_peg.is_none()); // set_size is never called twice
        ds.blit_peg = Some(dr.blitter_new(tilesize + 2, tilesize + 2));
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let mut set = |colour: i32, rgb: [f32; 3]| ret[colour as usize * 3..][..3].copy_from_slice(&rgb);

        const PEG_COLOURS: [[f32; 3]; 10] = [
            [1.0, 0.0, 0.0], // red
            [1.0, 1.0, 0.0], // yellow
            [0.0, 1.0, 0.0], // green
            [0.2, 0.3, 1.0], // blue
            [1.0, 0.5, 0.0], // orange
            [0.5, 0.0, 0.7], // purple
            [0.5, 0.3, 0.3], // brown
            [0.4, 0.8, 1.0], // light blue
            [0.7, 1.0, 0.7], // light green
            [1.0, 0.6, 1.0], // pink
        ];
        for (i, rgb) in PEG_COLOURS.iter().enumerate() {
            set(COL_1 + i as i32, *rgb);
        }
        set(COL_FRAME, [0.0, 0.0, 0.0]);
        set(COL_CURSOR, [0.0, 0.0, 0.0]);
        set(COL_FLASH, [0.5, 1.0, 1.0]);
        set(COL_HOLD, [1.0, 0.5, 0.5]);
        set(COL_CORRECTPLACE, [0.0, 0.0, 0.0]);
        set(COL_CORRECTCOLOUR, [1.0, 1.0, 1.0]);

        // We want to make sure we can distinguish COL_CORRECTCOLOUR (which
        // we hard-code as white) from COL_BACKGROUND (which could default
        // to white on some platforms).
        let mut background = fe.default_colour();
        let max = background.iter().copied().fold(background[0], |a, b| if b > a { b } else { a });
        if max * 1.2 > 1.0 {
            for channel in background.iter_mut() {
                *channel /= max * 1.2;
            }
        }
        set(COL_BACKGROUND, background);

        // We also want to be able to tell the difference between
        // BACKGROUND and EMPTY, for similar distinguishing-hint reasons.
        set(COL_EMPTY, background.map(|channel| channel * 2.0 / 3.0));
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let p = &state.params;
        DrawState {
            m: Metrics {
                hintw: (p.npegs + 1) / 2, // must round up
                npegs: p.npegs,
                ncolours: p.ncolours,
                nguesses: p.nguesses,
                ..Metrics::default()
            },
            guesses: (0..p.nguesses).map(|_| PegRow::invalid(p.npegs)).collect(),
            solution: PegRow::invalid(p.npegs),
            colours: PegRow::invalid(p.ncolours),
            started: false,
            solved: 0,
            next_go: 0,
            blit_peg: None,
            drag_col: 0,
            blit_ox: 0,
            blit_oy: 0,
            clear: -1,
            ending_seen: false,
        }
    }

    fn free_drawstate(dr: &mut Drawing, ds: DrawState) {
        if let Some(bl) = ds.blit_peg {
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
        let m = ds.m;
        let new_move = state.next_go != ds.next_go || !ds.started;
        let solved = state.solved != 0;

        // For the app, the pegs of the last guess that were right, and
        // the ones they match in the solution: all of them once the game
        // is over, and one more at a time while it is ending.
        let last = if state.solved > 0 { state.next_go } else { state.next_go - 1 };
        let mut right = Vec::new();
        if solved && ui.extras && (0..state.params.nguesses).contains(&last) {
            let shown = if !ui.ending.get() {
                // Over, or cut short by a touch or a key.
                usize::MAX
            } else if flashtime > 0.0 {
                ds.ending_seen = true;
                (flashtime / ending_step(state.params.npegs)) as usize
            } else if !ds.ending_seen {
                0
            } else {
                // It has run its course.
                ui.ending.set(false);
                usize::MAX
            };
            let row = &state.guesses[last as usize];
            right = (0..row.pegs.len()).map(|i| i < shown && row.pegs[i] == state.solution.pegs[i]).collect();
        }
        if !solved {
            ds.ending_seen = false;
        }

        if !ds.started {
            dr.rect(m.guessx, m.soln_y() - m.gapsz - 1, m.guess_w(), 2, COL_FRAME);
            dr.update(0, 0, m.w, m.h);
        }

        if ds.drag_col != 0 {
            let bl = ds.blit_peg.as_ref().expect("peg blitter");
            dr.blitter_load(bl, ds.blit_ox, ds.blit_oy);
            dr.update(ds.blit_ox, ds.blit_oy, m.pegsz, m.pegsz);
        }

        // Draw the colours.
        for i in 0..state.params.ncolours {
            let mut val = i + 1;
            if ui.display_cur && ui.colour_cur == i {
                val |= PEG_CURSOR;
            }
            if ui.show_labels {
                val |= PEG_HOLD;
            }
            let armed = ui.armed == i + 1 && !solved;
            if armed {
                val |= PEG_ARMED;
            }
            if ds.colours.pegs[i as usize] != val {
                if armed {
                    draw_armed_ring(dr, &m, m.colx, m.col_y(i));
                }
                draw_peg(dr, &m, m.colx, m.col_y(i), armed, ui.show_labels, i + 1);
                if val & PEG_CURSOR != 0 {
                    draw_cursor(dr, &m, m.colx, m.col_y(i));
                }
                ds.colours.pegs[i as usize] = val;
            }
        }

        // The clearing peg, once the app has sent a tap.
        if let (true, Some(y)) = (ui.taps, m.clear_y()) {
            let armed = ui.armed == ARMED_CLEAR && !solved;
            let val = if armed { PEG_ARMED } else { 0 };
            if ds.clear != val {
                draw_clear_peg(dr, &m, m.colx, y, armed);
                ds.clear = val;
            }
        }

        // Draw the guesses (so far) and the hints (postponing the
        // next_go'th to not overrender the top of the circular cursor).
        for i in (0..state.params.nguesses).rev() {
            if i < state.next_go || solved {
                // This info is stored in the game state already.
                let row = &state.guesses[i as usize];
                let right: &[bool] = if i == last { &right } else { &[] };
                guess_redraw(dr, ds, i, Some(row), None, -1, false, ui.show_labels, right);
                hint_redraw(dr, ds, i, Some(row), i == state.next_go - 1, false, false);
            } else if i > state.next_go {
                // We've not got here yet; it's blank.
                guess_redraw(dr, ds, i, None, None, -1, false, ui.show_labels, &[]);
                hint_redraw(dr, ds, i, None, false, false, false);
            }
        }
        if !solved {
            // This is the one we're on; the (incomplete) guess is stored
            // in the game ui.
            let cur_col = if ui.display_cur { ui.peg_cur } else { -1 };
            guess_redraw(
                dr,
                ds,
                state.next_go,
                Some(&ui.curr_pegs),
                Some(&ui.holds),
                cur_col,
                false,
                ui.show_labels,
                &[],
            );
            let on_submit = ui.display_cur && ui.peg_cur == state.params.npegs;
            hint_redraw(dr, ds, state.next_go, None, true, on_submit, ui.markable);
        }

        // Draw the 'current move' and 'able to mark' sign.
        if new_move {
            currmove_redraw(dr, &m, ds.next_go, COL_BACKGROUND);
        }
        if !solved {
            currmove_redraw(dr, &m, state.next_go, COL_HOLD);
        }

        // Draw the solution (or the big rectangle).
        let was_solved = ds.solved != 0;
        if solved != was_solved || !ds.started {
            let colour = if solved { COL_BACKGROUND } else { COL_EMPTY };
            dr.rect(m.guessx, m.soln_y(), m.guess_w(), m.pegoff(), colour);
            dr.update(m.guessx, m.soln_y(), m.guess_w(), m.pegoff());
        }
        if solved {
            guess_redraw(dr, ds, -1, Some(&state.solution), None, -1, !was_solved, ui.show_labels, &right);
        }
        ds.solved = state.solved;

        ds.next_go = state.next_go;

        // If a peg is being dragged, save the screen to the blitter and
        // draw the peg where we saved.
        if ui.drag_col != 0 {
            let ox = ui.drag_x - m.pegsz / 2;
            let oy = ui.drag_y - m.pegsz / 2;
            ds.blit_ox = ox - 1;
            ds.blit_oy = oy - 1;
            let bl = ds.blit_peg.as_ref().expect("peg blitter");
            dr.blitter_save(bl, ds.blit_ox, ds.blit_oy);
            draw_peg(dr, &m, ox, oy, true, ui.show_labels, ui.drag_col);
        }
        ds.drag_col = ui.drag_col;

        ds.started = true;
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, dir: i32, ui: &mut Ui) -> f32 {
        // The original has no flash; the app has the ending shown.
        if ui.extras && dir > 0 && old.solved == 0 && new.solved != 0 {
            ui.ending.set(true);
            ending_step(new.params.npegs) * (new.params.npegs + 1) as f32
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
        let m = &ds.m;
        (ui.display_cur && state.solved == 0).then(|| {
            let size = 2 * (m.pegrad + m.cgap()) + 1;
            (m.guess_x(ui.peg_cur) - m.cgap(), m.guess_y(state.next_go) - m.cgap(), size, size)
        })
    }

    fn status(state: &State) -> i32 {
        // We return nonzero whenever the solution has been revealed, even
        // (on spoiler grounds) if it wasn't guessed correctly. The correct
        // return value from this function is already in the state.
        state.solved
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, phrase, OFF};
    let m = &ds.m;
    let p = &state.params;
    let (npegs, nguesses) = (p.npegs, p.nguesses);
    let colour = |c: i32| if c > 0 { format!("colour {c}") } else { String::from("empty") };
    let middle_of_colour = |c: i32| (m.colx + m.pegsz / 2, m.col_y(c - 1) + m.pegsz / 2);
    board.grid(nguesses, npegs);

    // The guesses made, each with what came of it.
    for g in 0..state.next_go.min(nguesses) {
        let row = &state.guesses[g as usize];
        for peg in 0..npegs {
            board.square(g, peg, (m.guess_x(peg), m.guess_y(g)), m.pegsz, colour(row.pegs[peg as usize]));
        }
        let right = row.feedback.iter().filter(|&&f| f == FEEDBACK_CORRECTPLACE).count();
        let nearly = row.feedback.iter().filter(|&&f| f == FEEDBACK_CORRECTCOLOUR).count();
        board.thing(
            nguesses * npegs + g,
            (m.hint_x(), m.guess_y(g), m.hint_w(), m.pegsz),
            format!(
                "guess {}: {right} in the right place, {nearly} more of the right colour in the wrong place",
                g + 1
            ),
        );
    }

    if state.solved == 0 && state.next_go < nguesses {
        // The guess being made.
        let g = state.next_go;
        for peg in 0..npegs {
            let now = ui.curr_pegs.pegs[peg as usize];
            let text =
                phrase(&[&colour(now), if ui.holds[peg as usize] { "kept for the next guess" } else { "" }]);
            let item = board.square(g, peg, (m.guess_x(peg), m.guess_y(g)), m.pegsz, text);
            let here = item.middle();
            let drag = |from: (i32, i32), to: (i32, i32)| {
                alloc::vec![
                    (from.0, from.1, ffi::LEFT_BUTTON),
                    (to.0, to.1, ffi::LEFT_DRAG),
                    (to.0, to.1, ffi::LEFT_RELEASE),
                ]
            };
            for c in (1..=p.ncolours).filter(|&c| c != now) {
                item.action(format!("Enter colour {c}"), drag(middle_of_colour(c), here));
            }
            if now != 0 {
                item.action("Clear", drag(here, OFF));
            }
        }
        let item = board.thing(
            nguesses * npegs + g,
            (m.hint_x(), m.guess_y(g), m.hint_w(), m.pegsz),
            format!(
                "guess {} of {nguesses}, {}",
                g + 1,
                if ui.markable { "ready to try" } else { "not filled in yet" }
            ),
        );
        if ui.markable {
            let at = item.middle();
            item.action("Try this guess", click(at, ffi::LEFT_BUTTON).to_vec());
        }
    } else {
        // The answer, shown once the game is over.
        let answer: Vec<String> = state.solution.pegs.iter().map(|&c| format!("{c}")).collect();
        board.thing(
            nguesses * (npegs + 1),
            (m.guess_x(0), m.soln_y(), m.guess_w() - m.gapsz, m.pegsz),
            format!(
                "{}: the answer is colours {}",
                if state.solved > 0 { "solved" } else { "out of guesses" },
                answer.join(", ")
            ),
        );
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Guess", State, DrawState, Ui, describe);

crate::export_game!(guess, Guess);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_guess: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_guess) }
    }

    fn params(text: &str) -> Params {
        let mut p = Guess::default_params();
        Guess::decode_params(&mut p, text.as_bytes());
        assert_eq!(Guess::validate_params(&p, true), None, "{text}");
        p
    }

    /// A game with the given solution.
    fn game(text: &str, solution: &[u8]) -> State {
        let p = params(text);
        let mut bmp = solution.to_vec();
        obfuscate_bitmap(&mut bmp, false);
        let desc = bin2hex(&bmp);
        assert_eq!(Guess::validate_desc(&p, desc.as_bytes()), None);
        Guess::new_game(&p, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        Guess::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn feedback(state: &State, go: usize) -> (usize, usize) {
        let row = &state.guesses[go].feedback;
        (
            row.iter().filter(|&&f| f == FEEDBACK_CORRECTPLACE).count(),
            row.iter().filter(|&&f| f == FEEDBACK_CORRECTCOLOUR).count(),
        )
    }

    const KEYS: &str = "123456hH?lLdD\x08";

    #[test]
    fn matches_c_on_presets() {
        for text in [None, Some("c6p4g10Bm"), Some("c8p5g12Bm")] {
            for seed in 0..12 {
                compare(c(), &guess, text, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_rules() {
        for text in ["c2p2g1Bm", "c10p4g6bm", "c6p6g8BM", "c10p10g3bM", "c3p7g20bm", "c9p2g30Bm", "c5p3g4bM"]
        {
            // A hint tries every row in turn, which for ten pegs of ten
            // colours is far too many for a test (in the C as well).
            let keys = if text == "c10p10g3bM" { "1234567890dL\x08" } else { "1234567890hdL\x08" };
            for seed in 0..8 {
                compare(c(), &guess, Some(text), &format!("odd{seed}"), seed, 200, keys);
            }
        }
    }

    #[test]
    fn deleting_on_the_submit_position_does_nothing() {
        // The original C read and wrote one past the end of the row here.
        let run = |game: &'static GameTable| {
            let mut s = Session::new(game, Some("c6p4g10Bm"), "cursor");
            for k in b"1234" {
                s.key(0, 0, *k as i32);
            }
            s.key(0, 0, ffi::CURSOR_RIGHT);
            s.key(0, 0, 8);
            let save = String::from_utf8_lossy(&s.save()).into_owned();
            assert!(save.contains(":1,2,3,4\n"), "{save}");
            // Deleting a peg makes the row incomplete again, so select
            // places a peg instead of submitting.
            s.key(0, 0, ffi::CURSOR_LEFT);
            s.key(0, 0, 8);
            s.key(0, 0, ffi::CURSOR_RIGHT);
            s.key(0, 0, ffi::CURSOR_SELECT);
            assert_eq!(s.status(), 0);
            s.transcript()
        };
        assert_eq!(run(c()), run(&guess));
    }

    #[test]
    fn matches_c_when_following_hints_to_a_win() {
        // Ask for a hint and submit it, every turn. With these rules that
        // always wins inside the limit (see compute_hint).
        for text in ["c6p4g10Bm", "c4p4g8BM", "c5p3g12bm"] {
            for seed in 0..10 {
                let seed = format!("hint{seed}");
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(text), &seed);
                    for turn in 0..12 {
                        if s.status() != 0 {
                            break;
                        }
                        s.key(0, 0, b'h' as i32);
                        s.key(0, 0, ffi::CURSOR_SELECT);
                        if turn == 2 {
                            // Undo and redo forget and rebuild the hint.
                            s.key(0, 0, b'u' as i32);
                            s.key(0, 0, b'h' as i32);
                            s.key(0, 0, ffi::CURSOR_SELECT);
                        }
                    }
                    (s.status(), s.transcript())
                };
                let (c_status, c_log) = run(c());
                let (r_status, r_log) = run(&guess);
                assert_same(&format!("{text} {seed}"), &c_log, &r_log);
                assert_eq!((c_status, r_status), (1, 1), "{text} {seed}");
            }
        }
    }

    #[test]
    fn taps_hold_a_colour_and_fill_holes() {
        // The app's own way in; the original has no tap. The layout is
        // that of the dragging test below.
        let mut s = Session::new(&guess, Some("c6p4g10Bm"), "tap");
        let p = params("c6p4g10Bm");
        let (_, h) = Guess::compute_size(&p, 32, None);
        let coly = (h - (35 * 6 - 3)) / 2;
        let guessy = (h - (35 * 10 + 3 + 32)) / 2;
        let colour = |c: i32| (16 + 10, coly + 35 * c + 10);
        let clear = colour(6);
        let peg = |row: i32, i: i32| (80 + 35 * i + 10, guessy + 35 * row + 10);
        let hint = |row: i32| (80 + 35 * 4 + 12, guessy + 35 * row + 10);
        let tap = |s: &mut Session, at: (i32, i32)| s.key(at.0, at.1, ffi::TAP);
        let row = |s: &mut Session| {
            let save = String::from_utf8_lossy(&s.save()).into_owned();
            let ui = save.lines().find(|l| l.starts_with("UI ")).expect("a line for the ui").to_string();
            ui[ui.rfind(':').unwrap() + 1..].to_string()
        };

        // With nothing held a hole takes nothing.
        tap(&mut s, peg(0, 0));
        assert_eq!(row(&mut s), "0,0,0,0");
        tap(&mut s, colour(2));
        tap(&mut s, peg(0, 0));
        tap(&mut s, peg(0, 1));
        tap(&mut s, colour(4));
        tap(&mut s, peg(0, 3));
        assert_eq!(row(&mut s), "3,3,0,5");
        // The colour held comes out of a hole that has it, and goes back.
        tap(&mut s, peg(0, 3));
        assert_eq!(row(&mut s), "3,3,0,0");
        tap(&mut s, peg(0, 3));
        // The clearing peg empties any hole.
        tap(&mut s, clear);
        tap(&mut s, peg(0, 1));
        assert_eq!(row(&mut s), "3,0,0,5");
        // Picked again it is let go of.
        tap(&mut s, clear);
        tap(&mut s, peg(0, 0));
        assert_eq!(row(&mut s), "3,0,0,5");
        // A row that is not full is not sent.
        tap(&mut s, hint(0));
        assert_eq!(row(&mut s), "3,0,0,5");
        tap(&mut s, colour(0));
        tap(&mut s, peg(0, 1));
        tap(&mut s, peg(0, 2));
        // Rows below the one being filled are not it.
        tap(&mut s, peg(1, 0));
        assert_eq!(row(&mut s), "3,1,1,5");
        tap(&mut s, hint(0));
        let save = String::from_utf8_lossy(&s.save()).into_owned();
        assert!(save.contains("G3,1,1,5"), "{save}");
        // A peg of an earlier guess gives its colour.
        tap(&mut s, peg(0, 3));
        tap(&mut s, peg(1, 0));
        assert_eq!(row(&mut s), "5,0,0,0");
        // Dragging goes on working with a colour held.
        let (from, to) = (colour(1), peg(1, 2));
        s.key(from.0, from.1, ffi::LEFT_BUTTON);
        s.key(to.0, to.1, ffi::LEFT_DRAG);
        s.key(to.0, to.1, ffi::LEFT_RELEASE);
        assert_eq!(row(&mut s), "5,0,2,0");
    }

    #[test]
    fn taps_anywhere_are_safe() {
        // Among them rules with no room for the clearing peg (more
        // colours than guesses), and a finished game.
        for text in ["c6p4g10Bm", "c10p4g6bm", "c2p2g1Bm", "c10p10g3bM", "c9p2g30Bm"] {
            let mut s = Session::new(&guess, Some(text), "taps");
            let (w, h) = Guess::compute_size(&params(text), 32, None);
            for round in 0..3 {
                for y in (-3..h + 3).step_by(7) {
                    for x in (-3..w + 3).step_by(7) {
                        s.key(x, y, ffi::TAP);
                    }
                }
                if round == 1 {
                    s.solve();
                }
            }
        }
    }

    #[test]
    fn matches_c_when_dragging_pegs() {
        // Default layout at tile size 32: colours at x=16.., y from the
        // top of the bar; guesses start at x=80.
        let run = |game: &'static GameTable| {
            let mut s = Session::new(game, Some("c6p4g10Bm"), "drag");
            let drag = |s: &mut Session, from: (i32, i32), to: (i32, i32)| {
                s.key(from.0, from.1, ffi::LEFT_BUTTON);
                s.key((from.0 + to.0) / 2, (from.1 + to.1) / 2, ffi::LEFT_DRAG);
                s.key(to.0, to.1, ffi::LEFT_DRAG);
                s.key(to.0, to.1, ffi::LEFT_RELEASE);
            };
            // Find the layout by the same arithmetic as the game.
            let p = params("c6p4g10Bm");
            let (_, h) = Guess::compute_size(&p, 32, None);
            let coly = (h - (35 * 6 - 3)) / 2;
            let guessy = (h - (35 * 10 + 3 + 32)) / 2;
            let colour = |c: i32| (16 + 10, coly + 35 * c + 10);
            let peg = |row: i32, i: i32| (80 + 35 * i + 10, guessy + 35 * row + 10);
            let hint = |row: i32| (80 + 35 * 4 + 12, guessy + 35 * row + 10);

            for turn in 0..3 {
                for i in 0..4 {
                    drag(&mut s, colour((i + turn) % 6), peg(turn, i));
                }
                // Move one peg within the guess, drag one off, put one
                // back from an earlier guess, hold one.
                drag(&mut s, peg(turn, 0), peg(turn, 1));
                drag(&mut s, peg(turn, 2), (5, 5));
                if turn > 0 {
                    drag(&mut s, peg(turn - 1, 3), peg(turn, 2));
                } else {
                    drag(&mut s, colour(4), peg(turn, 2));
                }
                s.key(peg(turn, 3).0, peg(turn, 3).1, ffi::RIGHT_BUTTON);
                s.key(peg(turn, 3).0, peg(turn, 3).1, ffi::RIGHT_RELEASE);
                // Click the hint area to submit.
                s.key(hint(turn).0, hint(turn).1, ffi::LEFT_BUTTON);
                s.key(hint(turn).0, hint(turn).1, ffi::LEFT_RELEASE);
            }
            let save = s.save();
            s.load(&save).unwrap();
            s.solve();
            s.transcript()
        };
        let (c_log, r_log) = (run(c()), run(&guess));
        assert_same("dragging", &c_log, &r_log);
        // Make sure the script really did submit guesses.
        assert!(r_log.matches("MOVE").count() >= 3 || r_log.contains("G"), "no guesses were made");
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for text in ["c1p4g10", "c6p1g10", "c11p4g10", "c6p4g0", "c4p6g10M", "c0p0g0", "zzz", "c6p4g-3"] {
            let a = Session::new(c(), Some(text), "s");
            let b = Session::new(&guess, Some(text), "s");
            assert_same(text, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn params_round_trip() {
        let p = params("c8p5g12bM");
        assert_eq!(
            p,
            Params { ncolours: 8, npegs: 5, nguesses: 12, allow_blank: true, allow_multiple: false }
        );
        assert_eq!(Guess::encode_params(&p, true), "c8p5g12bM");
        // Anything left out takes the default, whatever was there before.
        let mut q = p.clone();
        Guess::decode_params(&mut q, b"g3");
        assert_eq!(Guess::encode_params(&q, false), "c6p4g3Bm");
        assert_eq!(Guess::fetch_preset(1).unwrap().0, "Super");
        assert!(Guess::fetch_preset(2).is_none());
    }

    #[test]
    fn validate_params_reports_each_kind_of_error() {
        let check = |text: &str| {
            let mut p = Guess::default_params();
            Guess::decode_params(&mut p, text.as_bytes());
            Guess::validate_params(&p, true).map(|e| e.to_str().unwrap())
        };
        assert_eq!(check("c2p2g1"), None);
        assert_eq!(check("c1p4"), Some("Trivial solutions are uninteresting"));
        assert_eq!(check("c6p1"), Some("Trivial solutions are uninteresting"));
        assert_eq!(check("c11"), Some("Too many colours"));
        assert_eq!(check("g0"), Some("Must have at least one guess"));
        assert_eq!(
            check("c4p5M"),
            Some("Disallowing multiple colours requires at least as many colours as pegs")
        );
        assert_eq!(check("c5p5M"), None);
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = params("c6p4g10Bm");
        let encode = |bytes: &[u8]| {
            let mut bmp = bytes.to_vec();
            obfuscate_bitmap(&mut bmp, false);
            bin2hex(&bmp)
        };
        let check = |desc: &str| Guess::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check(&encode(&[1, 6, 3, 3])), None);
        assert_eq!(check(&encode(&[1, 6, 3])), Some("Game description is wrong length"));
        assert_eq!(check(&encode(&[1, 6, 3, 3, 2])), Some("Game description is wrong length"));
        assert_eq!(check(&encode(&[1, 7, 3, 3])), Some("Game description is corrupted"));
        assert_eq!(check(&encode(&[0, 6, 3, 3])), Some("Game description is corrupted"));
    }

    #[test]
    fn generated_solutions_follow_the_rules() {
        for (text, seed) in [("c6p4g10Bm", "a"), ("c5p5g10BM", "b"), ("c10p10g10BM", "c"), ("c2p9g1Bm", "d")]
        {
            let p = params(text);
            for n in 0..20 {
                let mut rs = RandomState::new(format!("{seed}{n}").as_bytes());
                let desc = Guess::new_desc(&p, &mut rs, false).desc;
                assert_eq!(Guess::validate_desc(&p, desc.as_bytes()), None);
                let state = Guess::new_game(&p, desc.as_bytes());
                let pegs = &state.solution.pegs;
                assert!(pegs.iter().all(|&c| c >= 1 && c <= p.ncolours));
                if !p.allow_multiple {
                    let mut sorted = pegs.clone();
                    sorted.sort();
                    sorted.dedup();
                    assert_eq!(sorted.len(), pegs.len(), "{text}: no colour twice");
                }
            }
        }
    }

    #[test]
    fn feedback_counts_places_then_colours() {
        let state = game("c6p4g10Bm", &[1, 2, 3, 3]);
        for (guess_row, expected) in [
            ("G4,4,4,4", (0, 0)),
            ("G1,4,4,4", (1, 0)),
            ("G2,1,4,4", (0, 2)),
            ("G3,3,1,2", (0, 4)),
            ("G3,3,3,3", (2, 0)),
            ("G1,3,3,5", (2, 1)),
            // A colour guessed more often than it occurs only counts as
            // often as it occurs.
            ("G2,2,2,5", (1, 0)),
            ("G5,1,1,1", (0, 1)),
        ] {
            let after = play(&state, guess_row);
            assert_eq!(feedback(&after, 0), expected, "{guess_row}");
            assert_eq!(after.next_go, 1);
            assert_eq!(after.solved, 0);
        }
        let won = play(&state, "G1,2,3,3");
        assert_eq!(feedback(&won, 0), (4, 0));
        assert_eq!((won.solved, won.next_go), (1, 0));
        assert!(Guess::execute_move(&won, b"G1,2,3,3").is_none(), "no guesses after winning");
    }

    #[test]
    fn running_out_of_guesses_loses() {
        let mut state = game("c6p4g3Bm", &[1, 2, 3, 3]);
        for go in 0..3 {
            assert_eq!(state.solved, 0);
            state = play(&state, "G6,6,6,6");
            assert_eq!(state.next_go, go + 1);
        }
        assert_eq!(Guess::status(&state), -1);
        assert!(Guess::execute_move(&state, b"G1,2,3,3").is_none());
        // Giving up is the same as losing, and is allowed at any time.
        let fresh = game("c6p4g3Bm", &[1, 2, 3, 3]);
        assert_eq!(Guess::status(&play(&fresh, "S")), -1);
    }

    #[test]
    fn guesses_are_checked_against_the_rules() {
        let state = game("c6p4g10Bm", &[1, 2, 3, 3]);
        for mv in ["G0,1,2,3", "G7,1,2,3", "G1,2,3", "G-1,2,3,4", "G", "X1,2,3,4", "", "Sx"] {
            assert!(Guess::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // Blanks are fine when the rules allow them.
        let blanks = game("c6p4g10bm", &[1, 2, 3, 3]);
        let after = play(&blanks, "G0,2,0,0");
        assert_eq!(feedback(&after, 0), (1, 0));
        // Holds ride along with the move.
        let held = play(&state, "G1_,4,3_,4");
        assert_eq!(held.holds, [true, false, true, false]);
        assert_eq!(held.guesses[0].pegs, [1, 4, 3, 4]);
    }

    #[test]
    fn a_row_needs_every_peg_unless_blanks_are_allowed() {
        let row = |pegs: &[i32]| PegRow { pegs: pegs.to_vec(), feedback: vec![0; pegs.len()] };
        let strict = params("c6p4g10BM");
        assert!(is_markable(&strict, &row(&[1, 2, 3, 4])));
        assert!(!is_markable(&strict, &row(&[1, 2, 3, 0])));
        assert!(!is_markable(&strict, &row(&[1, 2, 3, 3])), "no duplicates");
        let loose = params("c6p4g10bm");
        assert!(is_markable(&loose, &row(&[0, 0, 3, 3])));
        assert!(!is_markable(&loose, &row(&[0, 0, 0, 0])), "at least one peg");
    }

    #[test]
    fn hints_are_consistent_with_all_feedback_so_far() {
        for solution in [[1u8, 2, 3, 3], [6, 6, 6, 6], [4, 1, 5, 2], [3, 3, 1, 6]] {
            let mut state = game("c6p4g10Bm", &solution);
            let mut ui = Guess::new_ui(Some(&state));
            let mut turns = 0;
            while state.solved == 0 {
                compute_hint(&state, &mut ui);
                assert!(ui.markable && ui.peg_cur == 4);
                // The suggestion would have earned the same feedback from
                // every earlier guess, had it been the solution.
                for past in &state.guesses[..state.next_go as usize] {
                    let mut probe = ui.curr_pegs.clone();
                    mark_pegs(&mut probe, past, 6);
                    assert_eq!(probe.feedback, past.feedback);
                }
                let Move::Make(mv) = encode_move(&ui) else { unreachable!() };
                let next = play(&state, &mv);
                Guess::changed_state(&mut ui, Some(&state), &next);
                state = next;
                turns += 1;
            }
            assert_eq!(state.solved, 1, "{solution:?} took {turns} turns");
            assert!(turns <= 9);
        }
    }

    #[test]
    fn held_pegs_carry_over_to_the_next_guess() {
        let state = game("c6p4g10Bm", &[1, 2, 3, 3]);
        let mut ui = Guess::new_ui(Some(&state));
        let next = play(&state, "G5_,4,3_,4");
        Guess::changed_state(&mut ui, Some(&state), &next);
        assert_eq!(ui.curr_pegs.pegs, [5, 0, 3, 0]);
        assert_eq!(ui.holds, [true, false, true, false]);
        assert!(!ui.markable);
        // Winning clears everything.
        let won = play(&next, "G1_,2,3,3");
        Guess::changed_state(&mut ui, Some(&next), &won);
        assert_eq!(ui.curr_pegs.pegs, [0, 0, 0, 0]);
        assert_eq!(ui.holds, [false; 4]);
    }

    #[test]
    fn the_current_guess_survives_a_save() {
        let state = game("c6p4g10Bm", &[1, 2, 3, 3]);
        let mut ui = Guess::new_ui(Some(&state));
        ui.curr_pegs.pegs = vec![2, 0, 6, 1];
        ui.holds = vec![false, true, false, true];
        let saved = Guess::encode_ui(&ui).unwrap();
        assert_eq!(saved, "2,0_,6,1_");

        let mut restored = Guess::new_ui(Some(&state));
        Guess::decode_ui(&mut restored, saved.as_bytes(), Some(&state));
        assert_eq!(restored.curr_pegs.pegs, [2, 0, 6, 1]);
        assert_eq!(restored.holds, [false, true, false, true]);
        assert!(!restored.markable);
        // Colours that do not exist are dropped, and old saves without
        // holds still load.
        Guess::decode_ui(&mut restored, b"9,1,2,3", Some(&state));
        assert_eq!(restored.curr_pegs.pegs, [0, 1, 2, 3]);
        assert_eq!(restored.holds, [false; 4]);
    }

    #[test]
    fn the_label_preference_is_offered_and_applied() {
        let ui = Guess::new_ui(None);
        let prefs = Guess::get_prefs(&ui);
        assert_eq!(prefs.len(), 1);
        match &prefs[0] {
            ConfigItem::Boolean { kw, value, .. } => {
                assert_eq!(kw.unwrap().to_str().unwrap(), "show-labels");
                assert!(!value);
            }
            _ => panic!("expected a boolean preference"),
        }
    }

    #[test]
    fn the_app_has_the_ending_shown_peg_by_peg() {
        // The app's own; the original shows the solution and no more.
        let state = game("c6p4g3Bm", &[1, 2, 3, 4]);
        let mut ui = Guess::new_ui(Some(&state));
        let won = play(&state, "G1,2,3,4");
        assert_eq!(Guess::flash_length(&state, &won, 1, &mut ui), 0.0);
        assert!(matches!(
            Guess::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_ON),
            Move::UiUpdate
        ));
        // A step before the first peg and one for each.
        assert_eq!(Guess::flash_length(&state, &won, 1, &mut ui), 5.0 * ENDING_STEP);
        assert!(ui.ending.get());
        // A key cuts it short, and is still the mid-end's to use.
        assert!(matches!(Guess::interpret_move(&won, &mut ui, None, 0, 0, b'u' as i32), Move::Unused));
        assert!(!ui.ending.get());
        ui.ending.set(true);
        // The app saying that taps are coming does not.
        Guess::interpret_move(&won, &mut ui, None, -1, -1, ffi::TAP);
        assert!(ui.ending.get());
        // Nothing when a finished game is come back to, or left.
        assert_eq!(Guess::flash_length(&won, &state, -1, &mut ui), 0.0);
        // A long row is hurried.
        let long = game("c6p15g3Bm", &[1; 15]);
        let done = play(&long, "G1,1,1,1,1,1,1,1,1,1,1,1,1,1,1");
        let mut long_ui = Guess::new_ui(Some(&long));
        Guess::interpret_move(&long, &mut long_ui, None, -1, -1, ffi::APP_EXTRAS_ON);
        assert!((Guess::flash_length(&long, &done, 1, &mut long_ui) - ENDING_LIMIT).abs() < 1e-4);

        // On the screen: rings are the only circles drawn in the frame
        // colour all through, and there is one more pair at each step, on
        // the last guess and on the solution, where the guess was right.
        let rings = |extras: bool| {
            let mut s = Session::new(&guess, Some("c2p4g2Bm"), "ending");
            s.fit(400, 400, false, 1.0);
            if extras {
                s.key(-1, -1, ffi::APP_EXTRAS_ON);
            }
            // Two guesses of all one colour lose the game, unless the
            // first happens to win it.
            let mut counts = Vec::new();
            for _ in 0..2 {
                for _ in 0..4 {
                    s.key(0, 0, ffi::CURSOR_SELECT);
                    s.key(0, 0, ffi::CURSOR_RIGHT);
                }
                let before = s.transcript().len();
                s.key(0, 0, ffi::CURSOR_SELECT);
                let log = s.transcript();
                counts = log[before..]
                    .split("start_draw")
                    .map(|frame| {
                        frame
                            .lines()
                            .filter(|l| {
                                let w: Vec<&str> = l.split(' ').collect();
                                w[0] == "circle" && w[w.len() - 2..] == ["1", "1"]
                            })
                            .count()
                    })
                    .collect();
                if s.status() != 0 {
                    break;
                }
            }
            assert_ne!(s.status(), 0);
            // Undo works at the first press once the ending is over.
            let mut again = Session::new(&guess, Some("c2p4g2Bm"), "ending");
            again.load(&s.save()).unwrap();
            again.fit(400, 400, false, 1.0);
            again.key(0, 0, b'u' as i32);
            assert_eq!(again.status(), 0);
            s.key(0, 0, b'u' as i32);
            assert_eq!(s.status(), 0);
            counts
        };
        assert!(rings(false).iter().all(|&n| n == 0));
        let shown = rings(true);
        let most = *shown.iter().max().unwrap();
        // Something was right (with two colours, at least a peg or all).
        assert!(most > 0 && most % 2 == 0, "{shown:?}");
        // They come in pairs, never more than one pair in a frame.
        assert!(shown.iter().all(|&n| n == 0 || n == 2), "{shown:?}");
    }
}
