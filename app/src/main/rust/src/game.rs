//! The Rust side of `struct game`.
//!
//! A puzzle implements [`Game`] with ordinary Rust types and values; the
//! generic functions in this module adapt it to the C function table the
//! mid-end expects, taking care of ownership and of converting strings.
//! `export_game!` then publishes that table under the puzzle's C name.

// This module is still in C's shape: nearly every function is an `unsafe
// fn` over raw pointers, whose whole body would sit in one `unsafe`
// block and say no more for it.
#![allow(unsafe_op_in_unsafe_fn)]

use crate::ffi;
use crate::random::RandomState;
use crate::sys;
use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::{c_char, c_int, CStr};
use core::marker::PhantomData;
use core::ptr;

/// One entry of a configuration dialog or of the preferences.
pub enum ConfigItem {
    String {
        name: &'static CStr,
        kw: Option<&'static CStr>,
        value: String,
    },
    Choices {
        name: &'static CStr,
        kw: Option<&'static CStr>,
        /// The options, each preceded by a delimiter: `":Foo:Bar"`.
        names: &'static CStr,
        kws: Option<&'static CStr>,
        selected: i32,
    },
    Boolean {
        name: &'static CStr,
        kw: Option<&'static CStr>,
        value: bool,
    },
}

/// The values of a configuration dialog, as filled in by the user.
pub struct ConfigValues<'a> {
    items: *const ffi::config_item,
    _lifetime: PhantomData<&'a ffi::config_item>,
}

impl ConfigValues<'_> {
    /// The text of string item `i`.
    pub fn string(&self, i: usize) -> &[u8] {
        unsafe { CStr::from_ptr((*self.items.add(i)).u.string.sval).to_bytes() }
    }
    /// The selected index of choice item `i`.
    pub fn choice(&self, i: usize) -> i32 {
        unsafe { (*self.items.add(i)).u.choices.selected }
    }
    /// The value of boolean item `i`.
    pub fn boolean(&self, i: usize) -> bool {
        unsafe { (*self.items.add(i)).u.boolean.bval }
    }
}

/// A button the front end should offer for a puzzle.
pub struct KeyLabel {
    /// `None` lets the mid-end supply a generic label.
    pub label: Option<String>,
    pub button: i32,
    pub needs_arrows: bool,
}

/// What `interpret_move` made of an input event.
#[derive(Debug, PartialEq, Eq)]
pub enum Move {
    /// The puzzle has no use for this input.
    Unused,
    /// Understood, but it changes nothing.
    NoEffect,
    /// Only the UI changed; nothing goes on the undo chain.
    UiUpdate,
    /// A move, in the text form `execute_move` accepts.
    Make(String),
}

/// An entry of a puzzle's own menu of presets (`Game::preset_menu`).
pub enum PresetEntry<P> {
    Preset(String, P),
    Submenu(String, Vec<PresetEntry<P>>),
}

/// A generated puzzle: its description and any extra data for the solver.
pub struct NewDesc {
    pub desc: String,
    pub aux: Option<String>,
}

/// The front end, as far as a puzzle may use it.
pub struct Frontend(*mut ffi::frontend);

impl Frontend {
    /// Fills in a background colour and matching highlight and lowlight.
    pub fn mkhighlight(&self, colours: &mut [f32], background: usize, highlight: usize, lowlight: usize) {
        debug_assert!(colours.len() >= 3 * (background.max(highlight).max(lowlight) + 1));
        unsafe {
            ffi::game_mkhighlight(
                self.0,
                colours.as_mut_ptr(),
                background as c_int,
                highlight as c_int,
                lowlight as c_int,
            )
        }
    }

    /// Makes a highlight and a lowlight for the colour already at
    /// `background`, which need not be the window's background.
    pub fn mkhighlight_specific(&self, colours: &mut [f32], background: i32, highlight: i32, lowlight: i32) {
        debug_assert!(colours.len() >= 3 * (background.max(highlight).max(lowlight) + 1) as usize);
        unsafe {
            ffi::game_mkhighlight_specific(self.0, colours.as_mut_ptr(), background, highlight, lowlight)
        }
    }

    /// As [`Frontend::mkhighlight`], but takes the C indices unchanged, so
    /// a highlight or lowlight of -1 (not wanted) can be passed.
    pub fn mkhighlight_raw(&self, colours: &mut [f32], background: i32, highlight: i32, lowlight: i32) {
        debug_assert!(colours.len() >= 3 * (background.max(highlight).max(lowlight) + 1) as usize);
        unsafe { ffi::game_mkhighlight(self.0, colours.as_mut_ptr(), background, highlight, lowlight) }
    }

    /// The front end's default background colour.
    pub fn default_colour(&self) -> [f32; 3] {
        let mut out = [0.0; 3];
        unsafe { ffi::frontend_default_colour(self.0, out.as_mut_ptr()) };
        out
    }
}

/// A saved rectangle of the drawing surface.
pub struct Blitter(*mut ffi::blitter);

/// The drawing surface of a puzzle.
pub struct Drawing(*mut ffi::drawing);

impl Drawing {
    /// # Safety
    /// `dr` must be a live drawing, used by nothing else meanwhile.
    pub unsafe fn from_raw(dr: *mut ffi::drawing) -> Drawing {
        Drawing(dr)
    }
    pub fn rect(&mut self, x: i32, y: i32, w: i32, h: i32, colour: i32) {
        unsafe { ffi::draw_rect(self.0, x, y, w, h, colour) }
    }
    /// Whether the app's look is wanted in place of the original's:
    /// flat rounded tiles ([`Drawing::tile`]) for bevelled ones, and a
    /// rounded outline ([`Drawing::frame`]) for a sunken border. Only
    /// the app asks for it.
    pub fn modern(&self) -> bool {
        unsafe { crate::drawing::drawing_look(self.0) }
    }
    /// A filled rectangle with its corners rounded to radius `r`.
    pub fn round_rect(&mut self, x: i32, y: i32, w: i32, h: i32, r: i32, colour: i32) {
        let r = r.min((w - 1) / 2).min((h - 1) / 2);
        if r < 1 {
            return self.rect(x, y, w, h, colour);
        }
        self.rect(x + r, y, w - 2 * r, h, colour);
        self.rect(x, y + r, w, h - 2 * r, colour);
        for (cx, cy) in
            [(x + r, y + r), (x + w - 1 - r, y + r), (x + r, y + h - 1 - r), (x + w - 1 - r, y + h - 1 - r)]
        {
            self.circle(cx, cy, r, colour, colour);
        }
    }
    /// The app's look for a raised tile filling the square at `x`, `y`:
    /// the square is cleared to `ground`, and on it goes a flat tile of
    /// colour `face` with rounded corners, a little smaller than the
    /// square, standing on a thin edge of colour `edge` along its foot.
    /// Returns how far in from the square's sides the face is sure to
    /// be flat, for what is drawn on it.
    pub fn tile(&mut self, x: i32, y: i32, w: i32, h: i32, face: i32, edge: i32, ground: i32) -> i32 {
        let size = w.min(h);
        let gap = (size * 7 / 200).max(1);
        let r = (size * 14 / 100).max(1);
        let drop = (size / 20).max(1);
        // The edge shows as a hairline all round as well, so that the
        // tile has a shape where its face is the colour of the ground
        // (a white tile on a white board, in a high contrast theme).
        let rim = (size / 64).max(1);
        self.rect(x, y, w, h, ground);
        self.round_rect(x + gap, y + gap, w - 2 * gap, h - 2 * gap, r, edge);
        self.round_rect(
            x + gap + rim,
            y + gap + rim,
            w - 2 * (gap + rim),
            h - 2 * (gap + rim) - drop,
            r - rim,
            face,
        );
        gap + rim + r / 3
    }
    /// The app's look for the sunken border round a board: a rounded
    /// outline of colour `colour`, `thick` pixels wide, whose outer edge
    /// is the rectangle given. What is inside is not touched.
    pub fn frame(&mut self, x: i32, y: i32, w: i32, h: i32, thick: i32, colour: i32) {
        let thick = thick.max(1);
        let r = thick * 2;
        let t = thick as f32;
        let (x0, y0) = (x as f32 + t / 2.0 - 0.5, y as f32 + t / 2.0 - 0.5);
        let (x1, y1) = (x0 + (w - thick) as f32, y0 + (h - thick) as f32);
        let r = r as f32;
        self.thick_line(t, x0 + r, y0, x1 - r, y0, colour);
        self.thick_line(t, x0 + r, y1, x1 - r, y1, colour);
        self.thick_line(t, x0, y0 + r, x0, y1 - r, colour);
        self.thick_line(t, x1, y0 + r, x1, y1 - r, colour);
        // The corners: quarter circles, as a few short strokes each.
        for (cx, cy, sx, sy) in [
            (x0 + r, y0 + r, -1.0, -1.0),
            (x1 - r, y0 + r, 1.0, -1.0),
            (x0 + r, y1 - r, -1.0, 1.0),
            (x1 - r, y1 - r, 1.0, 1.0),
        ] {
            const H: f32 = core::f32::consts::FRAC_1_SQRT_2;
            const ARC: [(f32, f32); 5] = [(1.0, 0.0), (0.9239, 0.3827), (H, H), (0.3827, 0.9239), (0.0, 1.0)];
            for pair in ARC.windows(2) {
                self.thick_line(
                    t,
                    cx + sx * r * pair[0].0,
                    cy + sy * r * pair[0].1,
                    cx + sx * r * pair[1].0,
                    cy + sy * r * pair[1].1,
                    colour,
                );
            }
        }
    }
    /// Corner marks of a square of radius `r` about a point, as
    /// `draw_rect_corners` in `misc.c`: a keyboard cursor.
    pub fn rect_corners(&mut self, cx: i32, cy: i32, r: i32, colour: i32) {
        self.line(cx - r, cy - r, cx - r, cy - r / 2, colour);
        self.line(cx - r, cy - r, cx - r / 2, cy - r, colour);
        self.line(cx - r, cy + r, cx - r, cy + r / 2, colour);
        self.line(cx - r, cy + r, cx - r / 2, cy + r, colour);
        self.line(cx + r, cy - r, cx + r, cy - r / 2, colour);
        self.line(cx + r, cy - r, cx + r / 2, cy - r, colour);
        self.line(cx + r, cy + r, cx + r, cy + r / 2, colour);
        self.line(cx + r, cy + r, cx + r / 2, cy + r, colour);
    }
    /// Text with an outline in another colour (or none, if that is
    /// negative), as `draw_text_outline` in `misc.c`.
    #[allow(clippy::too_many_arguments)]
    pub fn text_outline(
        &mut self,
        x: i32,
        y: i32,
        fonttype: i32,
        size: i32,
        align: i32,
        colour: i32,
        outline: i32,
        text: &str,
    ) {
        if outline > -1 {
            self.text(x - 1, y, fonttype, size, align, outline, text);
            self.text(x + 1, y, fonttype, size, align, outline, text);
            self.text(x, y - 1, fonttype, size, align, outline, text);
            self.text(x, y + 1, fonttype, size, align, outline, text);
        }
        self.text(x, y, fonttype, size, align, colour, text);
    }
    /// The outline of a rectangle, as `draw_rect_outline` in `misc.c`.
    pub fn rect_outline(&mut self, x: i32, y: i32, w: i32, h: i32, colour: i32) {
        let (x0, x1, y0, y1) = (x, x + w - 1, y, y + h - 1);
        self.polygon(&[x0, y0, x0, y1, x1, y1, x1, y0], -1, colour);
    }
    pub fn line(&mut self, x1: i32, y1: i32, x2: i32, y2: i32, colour: i32) {
        unsafe { ffi::draw_line(self.0, x1, y1, x2, y2, colour) }
    }
    /// `coords` holds x,y pairs.
    pub fn polygon(&mut self, coords: &[i32], fill: i32, outline: i32) {
        unsafe { ffi::draw_polygon(self.0, coords.as_ptr(), (coords.len() / 2) as c_int, fill, outline) }
    }
    /// As `polygon`, with an outline of the given thickness.
    pub fn thick_polygon(&mut self, thickness: f32, coords: &[i32], fill: i32, outline: i32) {
        // (The C takes the points as not const, but only reads them.)
        unsafe {
            ffi::draw_thick_polygon(
                self.0,
                thickness,
                coords.as_ptr() as *mut c_int,
                (coords.len() / 2) as c_int,
                fill,
                outline,
            )
        }
    }
    /// The first of `strings` that the front end can display.
    pub fn text_fallback(&mut self, strings: &[&CStr]) -> String {
        let ptrs: Vec<*const core::ffi::c_char> = strings.iter().map(|s| s.as_ptr()).collect();
        unsafe {
            let chosen = ffi::text_fallback(self.0, ptrs.as_ptr(), ptrs.len() as c_int);
            let out = String::from_utf8_lossy(CStr::from_ptr(chosen).to_bytes()).into_owned();
            ffi::free(chosen as *mut core::ffi::c_void);
            out
        }
    }
    pub fn circle(&mut self, cx: i32, cy: i32, radius: i32, fill: i32, outline: i32) {
        unsafe { ffi::draw_circle(self.0, cx, cy, radius, fill, outline) }
    }
    pub fn thick_line(&mut self, thickness: f32, x1: f32, y1: f32, x2: f32, y2: f32, colour: i32) {
        unsafe { ffi::draw_thick_line(self.0, thickness, x1, y1, x2, y2, colour) }
    }
    /// A circle with an outline of the given thickness (the Android
    /// port's addition to the drawing API). A fill of -1 leaves the inside
    /// alone.
    pub fn thick_circle(&mut self, thickness: f32, cx: f32, cy: f32, radius: f32, fill: i32, outline: i32) {
        unsafe { ffi::draw_thick_circle(self.0, thickness, cx, cy, radius, fill, outline) }
    }
    pub fn text(
        &mut self,
        x: i32,
        y: i32,
        fonttype: i32,
        fontsize: i32,
        align: i32,
        colour: i32,
        text: &str,
    ) {
        with_c_str(text, |p| unsafe { ffi::draw_text(self.0, x, y, fonttype, fontsize, align, colour, p) })
    }
    /// Text that is only a label: a symbol that has to differ from the
    /// others and means nothing by its value (see `glyphs`).
    #[allow(clippy::too_many_arguments)]
    pub fn label(
        &mut self,
        x: i32,
        y: i32,
        fonttype: i32,
        fontsize: i32,
        align: i32,
        colour: i32,
        text: &str,
    ) {
        with_c_str(text, |p| unsafe {
            crate::drawing::draw_label(self.0, x, y, fonttype, fontsize, align, colour, p)
        })
    }
    /// Rings the value a square holds, drawn about (`cx`, `cy`), if it is
    /// the one the app says is held ready to be put down (see
    /// `ffi::APP_HOLD`).
    pub fn held(&mut self, cx: i32, cy: i32, radius: i32, colour: i32, text: &str) {
        with_c_str(text, |p| unsafe { crate::drawing::draw_held(self.0, cx, cy, radius, colour, p) })
    }
    pub fn clip(&mut self, x: i32, y: i32, w: i32, h: i32) {
        unsafe { ffi::clip(self.0, x, y, w, h) }
    }
    pub fn unclip(&mut self) {
        unsafe { ffi::unclip(self.0) }
    }
    pub fn update(&mut self, x: i32, y: i32, w: i32, h: i32) {
        unsafe { ffi::draw_update(self.0, x, y, w, h) }
    }
    pub fn status_bar(&mut self, text: &str) {
        with_c_str(text, |p| unsafe { ffi::status_bar(self.0, p) })
    }
    /// Tells the Android front end whether Inertia is showing a solver
    /// hint, so that it can offer to follow it.
    pub fn inertia_follow(&mut self, is_solved: bool) {
        unsafe { ffi::inertia_follow(self.0, is_solved) }
    }
    pub fn blitter_new(&mut self, w: i32, h: i32) -> Blitter {
        Blitter(unsafe { ffi::blitter_new(self.0, w, h) })
    }
    pub fn blitter_free(&mut self, bl: Blitter) {
        unsafe { ffi::blitter_free(self.0, bl.0) }
    }
    pub fn blitter_save(&mut self, bl: &Blitter, x: i32, y: i32) {
        unsafe { ffi::blitter_save(self.0, bl.0, x, y) }
    }
    pub fn blitter_load(&mut self, bl: &Blitter, x: i32, y: i32) {
        unsafe { ffi::blitter_load(self.0, bl.0, x, y) }
    }
}

/// Calls `f` with `s` as a NUL-terminated C string.
fn with_c_str<R>(s: &str, f: impl FnOnce(*const c_char) -> R) -> R {
    let mut buf = [0u8; 128];
    if s.len() < buf.len() {
        buf[..s.len()].copy_from_slice(s.as_bytes());
        f(buf.as_ptr() as *const c_char)
    } else {
        let mut v = Vec::with_capacity(s.len() + 1);
        v.extend_from_slice(s.as_bytes());
        v.push(0);
        f(v.as_ptr() as *const c_char)
    }
}

/// Moves a keyboard cursor in response to an arrow key, as `move_cursor`
/// in `misc.c` does: the position is clamped to the grid, or wraps round.
/// If `visible` is given and false, the cursor is made visible.
pub fn move_cursor(
    button: i32,
    x: &mut i32,
    y: &mut i32,
    maxw: i32,
    maxh: i32,
    wrap: bool,
    visible: Option<&mut bool>,
) -> Move {
    let (ox, oy) = (*x, *y);
    let (dx, dy) = match button {
        ffi::CURSOR_UP => (0, -1),
        ffi::CURSOR_DOWN => (0, 1),
        ffi::CURSOR_RIGHT => (1, 0),
        ffi::CURSOR_LEFT => (-1, 0),
        _ => return Move::Unused,
    };
    if wrap {
        *x = (*x + dx + maxw) % maxw;
        *y = (*y + dy + maxh) % maxh;
    } else {
        *x = (*x + dx).max(0).min(maxw - 1);
        *y = (*y + dy).max(0).min(maxh - 1);
    }
    if let Some(visible) = visible {
        if !*visible {
            *visible = true;
            return Move::UiUpdate;
        }
    }
    if *x != ox || *y != oy {
        Move::UiUpdate
    } else {
        Move::NoEffect
    }
}

/// The position of a cursor on the ring of arrows round a `w` by `h` grid,
/// as `c2pos` in `misc.c`: clockwise from the left end of the top row.
/// The cursor is at (cx, cy) with -1 and `w` or `h` for the four sides.
pub fn c2pos(w: i32, h: i32, cx: i32, cy: i32) -> i32 {
    if cy == -1 {
        cx
    } else if cx == w {
        w + cy
    } else if cy == h {
        w + h + (w - cx - 1)
    } else if cx == -1 {
        w + h + w + (h - cy - 1)
    } else {
        panic!("invalid cursor pos!");
    }
}

/// Which way round the ring an arrow key moves the cursor from (cx, cy):
/// +1, -1, or 0 if the key points away from the ring there. As `c2diff`.
pub fn c2diff(w: i32, h: i32, cx: i32, cy: i32, button: i32) -> i32 {
    use ffi::{CURSOR_DOWN, CURSOR_LEFT, CURSOR_RIGHT, CURSOR_UP};
    assert!(matches!(button, CURSOR_UP | CURSOR_DOWN | CURSOR_LEFT | CURSOR_RIGHT));
    let mut diff = 0;
    let pick = |diff: i32, forward: i32, back: i32| {
        if button == forward {
            1
        } else if button == back {
            -1
        } else {
            diff
        }
    };

    // Along each side.
    if cy == -1 {
        diff = pick(diff, CURSOR_RIGHT, CURSOR_LEFT);
    }
    if cy == h {
        diff = pick(diff, CURSOR_LEFT, CURSOR_RIGHT);
    }
    if cx == -1 {
        diff = pick(diff, CURSOR_UP, CURSOR_DOWN);
    }
    if cx == w {
        diff = pick(diff, CURSOR_DOWN, CURSOR_UP);
    }

    // Round the corners.
    if button == CURSOR_LEFT && cx == w && (cy == 0 || cy == h - 1) {
        diff = if cy == 0 { -1 } else { 1 };
    }
    if button == CURSOR_RIGHT && cx == -1 && (cy == 0 || cy == h - 1) {
        diff = if cy == 0 { 1 } else { -1 };
    }
    if button == CURSOR_DOWN && cy == -1 && (cx == 0 || cx == w - 1) {
        diff = if cx == 0 { -1 } else { 1 };
    }
    if button == CURSOR_UP && cy == h && (cx == 0 || cx == w - 1) {
        diff = if cx == 0 { 1 } else { -1 };
    }
    diff
}

/// The cursor at position `pos` on the ring, the inverse of [`c2pos`].
pub fn pos2c(w: i32, h: i32, pos: i32) -> (i32, i32) {
    let max = w + h + w + h;
    let mut pos = (pos + max) % max;

    if pos < w {
        return (pos, -1);
    }
    pos -= w;
    if pos < h {
        return (w, pos);
    }
    pos -= h;
    if pos < w {
        return (w - pos - 1, h);
    }
    pos -= w;
    if pos < h {
        return (-1, h - pos - 1);
    }
    panic!("invalid pos, huh?");
}

/// A puzzle. The methods correspond one to one to the members of the C
/// `struct game`, which `puzzles/devel.but` upstream documents in detail.
pub trait Game: 'static {
    type Params: Clone;
    type State: Clone;
    type Ui;
    type DrawState;

    const NAME: &'static CStr;
    const WINHELP_TOPIC: &'static CStr;
    const HTMLHELP_TOPIC: &'static CStr;
    const CAN_CONFIGURE: bool = true;
    const CAN_SOLVE: bool;
    const CAN_FORMAT_AS_TEXT_EVER: bool;
    const PREFERRED_TILESIZE: i32;
    const WANTS_STATUSBAR: bool;
    const IS_TIMED: bool = false;
    const FLAGS: i32 = 0;
    /// Whether the puzzle has preferences (`get_prefs`/`set_prefs`).
    const HAS_PREFS: bool = false;
    const HAS_PUBLIC_DESC: bool = false;
    /// Whether the UI state is saved (`encode_ui`/`decode_ui`).
    const HAS_UI_ENCODING: bool = false;
    /// Whether the puzzle names its buttons itself (`current_key_label`).
    const HAS_KEY_LABELS: bool = false;
    /// Whether the puzzle says which buttons it wants (`request_keys`).
    const HAS_REQUEST_KEYS: bool = true;
    /// Whether the cursor can be shown and hidden by the front end.
    const HAS_CURSOR_VISIBILITY: bool = false;

    /// Whether the presets are a menu with submenus (`preset_menu`) and
    /// not a plain list (`fetch_preset`).
    const HAS_PRESET_MENU: bool = false;

    fn default_params() -> Self::Params;
    fn fetch_preset(i: i32) -> Option<(String, Self::Params)>;
    fn preset_menu() -> Vec<PresetEntry<Self::Params>> {
        unreachable!()
    }
    fn decode_params(params: &mut Self::Params, string: &[u8]);
    fn encode_params(params: &Self::Params, full: bool) -> String;
    fn configure(params: &Self::Params) -> Vec<ConfigItem>;
    fn custom_params(cfg: &ConfigValues) -> Self::Params;
    fn validate_params(params: &Self::Params, full: bool) -> Option<&'static CStr>;
    fn new_desc(params: &Self::Params, rs: &mut RandomState, interactive: bool) -> NewDesc;
    fn validate_desc(params: &Self::Params, desc: &[u8]) -> Option<&'static CStr>;
    fn new_game(params: &Self::Params, desc: &[u8]) -> Self::State;
    /// As `new_game`, for the one puzzle (Mines) that needs the midend
    /// its game belongs to, so as to give it a new description once the
    /// layout has been made. The pointer is null in unit tests.
    fn new_game_in_midend(_me: *mut ffi::midend, params: &Self::Params, desc: &[u8]) -> Self::State {
        Self::new_game(params, desc)
    }
    /// Told the public description of a game loaded from a save file,
    /// when `HAS_PUBLIC_DESC` is set.
    fn set_public_desc(_state: &mut Self::State, _desc: &[u8]) {}
    fn solve(_orig: &Self::State, _curr: &Self::State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        unreachable!()
    }
    fn can_format_as_text_now(_params: &Self::Params) -> bool {
        true
    }
    fn text_format(_state: &Self::State) -> String {
        unreachable!()
    }
    fn get_prefs(_ui: &Self::Ui) -> Vec<ConfigItem> {
        unreachable!()
    }
    fn set_prefs(_ui: &mut Self::Ui, _cfg: &ConfigValues) {}
    fn new_ui(state: Option<&Self::State>) -> Self::Ui;
    fn encode_ui(_ui: &Self::Ui) -> Option<String> {
        None
    }
    fn decode_ui(_ui: &mut Self::Ui, _encoding: &[u8], _state: Option<&Self::State>) {}
    /// The buttons to offer, and one of the `ANDROID_ARROWS_*` modes.
    fn request_keys(_params: &Self::Params) -> (Vec<KeyLabel>, i32) {
        unreachable!()
    }
    /// As `request_keys`, for the one puzzle (Palisade) whose answer
    /// depends on the arrow mode its caller has in mind.
    fn request_keys_given(params: &Self::Params, _arrow_mode: i32) -> (Vec<KeyLabel>, i32) {
        Self::request_keys(params)
    }
    fn set_cursor_visibility(_ui: &mut Self::Ui, _visible: bool) {}
    /// Called when the current state changes; returns whether the puzzle
    /// has just been completed by the player.
    fn changed_state(ui: &mut Self::Ui, old: Option<&Self::State>, new: &Self::State) -> bool;
    fn current_key_label(_ui: &Self::Ui, _state: &Self::State, _button: i32) -> &'static CStr {
        c""
    }
    fn interpret_move(
        state: &Self::State,
        ui: &mut Self::Ui,
        ds: Option<&Self::DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move;
    fn execute_move(state: &Self::State, mv: &[u8]) -> Option<Self::State>;
    fn compute_size(params: &Self::Params, tilesize: i32, ui: Option<&Self::Ui>) -> (i32, i32);
    fn set_size(dr: &mut Drawing, ds: &mut Self::DrawState, params: &Self::Params, tilesize: i32);
    /// Red, green and blue for each colour in turn.
    fn colours(fe: &Frontend) -> Vec<f32>;
    fn new_drawstate(dr: &mut Drawing, state: &Self::State) -> Self::DrawState;
    fn free_drawstate(_dr: &mut Drawing, _ds: Self::DrawState) {}
    fn redraw(
        dr: &mut Drawing,
        ds: &mut Self::DrawState,
        old: Option<&Self::State>,
        state: &Self::State,
        dir: i32,
        ui: &Self::Ui,
        anim_time: f32,
        flash_time: f32,
    );
    fn anim_length(old: &Self::State, new: &Self::State, dir: i32, ui: &mut Self::Ui) -> f32;
    fn flash_length(old: &Self::State, new: &Self::State, dir: i32, ui: &mut Self::Ui) -> f32;
    /// The rectangle (x, y, w, h) the front end should keep in view.
    fn cursor_location(
        ui: &Self::Ui,
        ds: &Self::DrawState,
        state: &Self::State,
        params: &Self::Params,
    ) -> Option<(i32, i32, i32, i32)>;
    /// +1 when solved, -1 when lost, 0 otherwise.
    fn status(state: &Self::State) -> i32;
    fn timing_state(_state: &Self::State, _ui: &mut Self::Ui) -> bool {
        true
    }
}

/// A `struct game` that can live in a `static`.
#[repr(transparent)]
pub struct GameTable(pub ffi::game);

// The table is immutable and holds only pointers to functions and to
// string constants.
unsafe impl Sync for GameTable {}

/// Publishes a puzzle to C: `export_game!(fifteen, Fifteen)` defines the
/// symbol `fifteen` that `extern const game fifteen;` refers to.
#[macro_export]
macro_rules! export_game {
    ($symbol:ident, $game:ty) => {
        #[no_mangle]
        #[allow(non_upper_case_globals)]
        pub static $symbol: $crate::game::GameTable = $crate::game::table::<$game>();
    };
}

unsafe fn bytes<'a>(p: *const c_char) -> &'a [u8] {
    CStr::from_ptr(p).to_bytes()
}

unsafe fn c_config(items: Vec<ConfigItem>) -> *mut ffi::config_item {
    let out =
        sys::c_alloc((items.len() + 1) * core::mem::size_of::<ffi::config_item>()) as *mut ffi::config_item;
    let opt = |kw: Option<&'static CStr>| kw.map_or(ptr::null(), CStr::as_ptr);
    let count = items.len();
    for (i, item) in items.into_iter().enumerate() {
        // Start from all zeroes, as unset parts of the union would
        // otherwise be uninitialised.
        ptr::write_bytes(out.add(i), 0, 1);
        let slot = &mut *out.add(i);
        match item {
            ConfigItem::String { name, kw, value } => {
                slot.name = name.as_ptr();
                slot.kw = opt(kw);
                slot.type_ = ffi::C_STRING;
                slot.u.string = ffi::config_string { sval: sys::c_string(value.as_bytes()) };
            }
            ConfigItem::Choices { name, kw, names, kws, selected } => {
                slot.name = name.as_ptr();
                slot.kw = opt(kw);
                slot.type_ = ffi::C_CHOICES;
                slot.u.choices =
                    ffi::config_choices { choicenames: names.as_ptr(), choicekws: opt(kws), selected };
            }
            ConfigItem::Boolean { name, kw, value } => {
                slot.name = name.as_ptr();
                slot.kw = opt(kw);
                slot.type_ = ffi::C_BOOLEAN;
                slot.u.boolean = ffi::config_boolean { bval: value };
            }
        }
    }
    let end = &mut *out.add(count);
    ptr::write_bytes(end as *mut ffi::config_item, 0, 1);
    end.type_ = ffi::C_END;
    out
}

mod shims {
    use super::*;

    pub unsafe extern "C" fn default_params<G: Game>() -> *mut ffi::game_params {
        Box::into_raw(Box::new(G::default_params())) as *mut ffi::game_params
    }

    pub unsafe extern "C" fn fetch_preset<G: Game>(
        i: c_int,
        name: *mut *mut c_char,
        params: *mut *mut ffi::game_params,
    ) -> bool {
        match G::fetch_preset(i) {
            Some((n, p)) => {
                *name = sys::c_string(n.as_bytes());
                *params = Box::into_raw(Box::new(p)) as *mut ffi::game_params;
                true
            }
            None => false,
        }
    }

    unsafe fn fill_preset_menu<G: Game>(menu: *mut ffi::preset_menu, entries: Vec<PresetEntry<G::Params>>) {
        for entry in entries {
            match entry {
                PresetEntry::Preset(name, p) => ffi::preset_menu_add_preset(
                    menu,
                    sys::c_string(name.as_bytes()),
                    Box::into_raw(Box::new(p)) as *mut ffi::game_params,
                ),
                PresetEntry::Submenu(name, entries) => {
                    let sub = ffi::preset_menu_add_submenu(menu, sys::c_string(name.as_bytes()));
                    fill_preset_menu::<G>(sub, entries);
                }
            }
        }
    }

    pub unsafe extern "C" fn preset_menu<G: Game>() -> *mut ffi::preset_menu {
        let menu = ffi::preset_menu_new();
        fill_preset_menu::<G>(menu, G::preset_menu());
        menu
    }

    pub unsafe extern "C" fn decode_params<G: Game>(p: *mut ffi::game_params, s: *const c_char) {
        G::decode_params(&mut *(p as *mut G::Params), bytes(s))
    }

    pub unsafe extern "C" fn encode_params<G: Game>(p: *const ffi::game_params, full: bool) -> *mut c_char {
        sys::c_string(G::encode_params(&*(p as *const G::Params), full).as_bytes())
    }

    pub unsafe extern "C" fn free_params<G: Game>(p: *mut ffi::game_params) {
        drop(Box::from_raw(p as *mut G::Params))
    }

    pub unsafe extern "C" fn dup_params<G: Game>(p: *const ffi::game_params) -> *mut ffi::game_params {
        Box::into_raw(Box::new((*(p as *const G::Params)).clone())) as *mut ffi::game_params
    }

    pub unsafe extern "C" fn configure<G: Game>(p: *const ffi::game_params) -> *mut ffi::config_item {
        c_config(G::configure(&*(p as *const G::Params)))
    }

    pub unsafe extern "C" fn custom_params<G: Game>(cfg: *const ffi::config_item) -> *mut ffi::game_params {
        let values = ConfigValues { items: cfg, _lifetime: PhantomData };
        Box::into_raw(Box::new(G::custom_params(&values))) as *mut ffi::game_params
    }

    pub unsafe extern "C" fn validate_params<G: Game>(
        p: *const ffi::game_params,
        full: bool,
    ) -> *const c_char {
        G::validate_params(&*(p as *const G::Params), full).map_or(ptr::null(), CStr::as_ptr)
    }

    pub unsafe extern "C" fn new_desc<G: Game>(
        p: *const ffi::game_params,
        rs: *mut ffi::random_state,
        aux: *mut *mut c_char,
        interactive: bool,
    ) -> *mut c_char {
        let made = G::new_desc(&*(p as *const G::Params), &mut *rs, interactive);
        if let Some(a) = made.aux {
            *aux = sys::c_string(a.as_bytes());
        }
        sys::c_string(made.desc.as_bytes())
    }

    pub unsafe extern "C" fn validate_desc<G: Game>(
        p: *const ffi::game_params,
        desc: *const c_char,
    ) -> *const c_char {
        G::validate_desc(&*(p as *const G::Params), bytes(desc)).map_or(ptr::null(), CStr::as_ptr)
    }

    pub unsafe extern "C" fn new_game<G: Game>(
        me: *mut ffi::midend,
        p: *const ffi::game_params,
        desc: *const c_char,
    ) -> *mut ffi::game_state {
        Box::into_raw(Box::new(G::new_game_in_midend(me, &*(p as *const G::Params), bytes(desc))))
            as *mut ffi::game_state
    }

    pub unsafe extern "C" fn set_public_desc<G: Game>(s: *mut ffi::game_state, desc: *const c_char) {
        G::set_public_desc(&mut *(s as *mut G::State), bytes(desc))
    }

    pub unsafe extern "C" fn dup_game<G: Game>(s: *const ffi::game_state) -> *mut ffi::game_state {
        Box::into_raw(Box::new((*(s as *const G::State)).clone())) as *mut ffi::game_state
    }

    pub unsafe extern "C" fn free_game<G: Game>(s: *mut ffi::game_state) {
        drop(Box::from_raw(s as *mut G::State))
    }

    pub unsafe extern "C" fn solve<G: Game>(
        orig: *const ffi::game_state,
        curr: *const ffi::game_state,
        aux: *const c_char,
        error: *mut *const c_char,
    ) -> *mut c_char {
        let aux = if aux.is_null() { None } else { Some(bytes(aux)) };
        match G::solve(&*(orig as *const G::State), &*(curr as *const G::State), aux) {
            Ok(mv) => sys::c_string(mv.as_bytes()),
            Err(e) => {
                // An empty message stands for the C returning NULL without
                // setting an error, which the midend reports in its own words.
                if !e.is_empty() {
                    *error = e.as_ptr();
                }
                ptr::null_mut()
            }
        }
    }

    pub unsafe extern "C" fn can_format_as_text_now<G: Game>(p: *const ffi::game_params) -> bool {
        G::can_format_as_text_now(&*(p as *const G::Params))
    }

    pub unsafe extern "C" fn text_format<G: Game>(s: *const ffi::game_state) -> *mut c_char {
        sys::c_string(G::text_format(&*(s as *const G::State)).as_bytes())
    }

    pub unsafe extern "C" fn get_prefs<G: Game>(ui: *mut ffi::game_ui) -> *mut ffi::config_item {
        c_config(G::get_prefs(&*(ui as *const G::Ui)))
    }

    pub unsafe extern "C" fn set_prefs<G: Game>(ui: *mut ffi::game_ui, cfg: *const ffi::config_item) {
        let values = ConfigValues { items: cfg, _lifetime: PhantomData };
        G::set_prefs(&mut *(ui as *mut G::Ui), &values)
    }

    pub unsafe extern "C" fn new_ui<G: Game>(s: *const ffi::game_state) -> *mut ffi::game_ui {
        Box::into_raw(Box::new(G::new_ui((s as *const G::State).as_ref()))) as *mut ffi::game_ui
    }

    pub unsafe extern "C" fn free_ui<G: Game>(ui: *mut ffi::game_ui) {
        drop(Box::from_raw(ui as *mut G::Ui))
    }

    pub unsafe extern "C" fn encode_ui<G: Game>(ui: *const ffi::game_ui) -> *mut c_char {
        match G::encode_ui(&*(ui as *const G::Ui)) {
            Some(s) => sys::c_string(s.as_bytes()),
            None => ptr::null_mut(),
        }
    }

    pub unsafe extern "C" fn decode_ui<G: Game>(
        ui: *mut ffi::game_ui,
        encoding: *const c_char,
        state: *const ffi::game_state,
    ) {
        G::decode_ui(&mut *(ui as *mut G::Ui), bytes(encoding), (state as *const G::State).as_ref())
    }

    pub unsafe extern "C" fn request_keys<G: Game>(
        p: *const ffi::game_params,
        nkeys: *mut c_int,
        arrow_mode: *mut c_int,
    ) -> *mut ffi::key_label {
        let (keys, arrows) = G::request_keys_given(&*(p as *const G::Params), *arrow_mode);
        *nkeys = keys.len() as c_int;
        *arrow_mode = arrows;
        if keys.is_empty() {
            return ptr::null_mut();
        }
        let out = sys::c_alloc(keys.len() * core::mem::size_of::<ffi::key_label>()) as *mut ffi::key_label;
        for (i, key) in keys.into_iter().enumerate() {
            out.add(i).write(ffi::key_label {
                label: key.label.map_or(ptr::null_mut(), |l| sys::c_string(l.as_bytes())),
                button: key.button,
                needs_arrows: key.needs_arrows as c_int,
            });
        }
        out
    }

    pub unsafe extern "C" fn android_cursor_visibility<G: Game>(ui: *mut ffi::game_ui, visible: c_int) {
        G::set_cursor_visibility(&mut *(ui as *mut G::Ui), visible != 0)
    }

    pub unsafe extern "C" fn changed_state<G: Game>(
        ui: *mut ffi::game_ui,
        old: *const ffi::game_state,
        new: *const ffi::game_state,
    ) -> bool {
        G::changed_state(
            &mut *(ui as *mut G::Ui),
            (old as *const G::State).as_ref(),
            &*(new as *const G::State),
        )
    }

    pub unsafe extern "C" fn current_key_label<G: Game>(
        ui: *const ffi::game_ui,
        state: *const ffi::game_state,
        button: c_int,
    ) -> *const c_char {
        G::current_key_label(&*(ui as *const G::Ui), &*(state as *const G::State), button).as_ptr()
    }

    pub unsafe extern "C" fn interpret_move<G: Game>(
        state: *const ffi::game_state,
        ui: *mut ffi::game_ui,
        ds: *const ffi::game_drawstate,
        x: c_int,
        y: c_int,
        button: c_int,
    ) -> *mut c_char {
        let result = G::interpret_move(
            &*(state as *const G::State),
            &mut *(ui as *mut G::Ui),
            (ds as *const G::DrawState).as_ref(),
            x,
            y,
            button,
        );
        match result {
            Move::Unused => ptr::addr_of_mut!(ffi::MOVE_UNUSED) as *mut c_char,
            Move::NoEffect => ptr::addr_of_mut!(ffi::MOVE_NO_EFFECT) as *mut c_char,
            Move::UiUpdate => ptr::addr_of_mut!(ffi::MOVE_UI_UPDATE) as *mut c_char,
            Move::Make(s) => sys::c_string(s.as_bytes()),
        }
    }

    pub unsafe extern "C" fn execute_move<G: Game>(
        state: *const ffi::game_state,
        mv: *const c_char,
    ) -> *mut ffi::game_state {
        match G::execute_move(&*(state as *const G::State), bytes(mv)) {
            Some(s) => Box::into_raw(Box::new(s)) as *mut ffi::game_state,
            None => ptr::null_mut(),
        }
    }

    pub unsafe extern "C" fn compute_size<G: Game>(
        p: *const ffi::game_params,
        tilesize: c_int,
        ui: *const ffi::game_ui,
        x: *mut c_int,
        y: *mut c_int,
    ) {
        let (w, h) = G::compute_size(&*(p as *const G::Params), tilesize, (ui as *const G::Ui).as_ref());
        *x = w;
        *y = h;
    }

    pub unsafe extern "C" fn set_size<G: Game>(
        dr: *mut ffi::drawing,
        ds: *mut ffi::game_drawstate,
        p: *const ffi::game_params,
        tilesize: c_int,
    ) {
        G::set_size(&mut Drawing(dr), &mut *(ds as *mut G::DrawState), &*(p as *const G::Params), tilesize)
    }

    pub unsafe extern "C" fn colours<G: Game>(fe: *mut ffi::frontend, ncolours: *mut c_int) -> *mut f32 {
        let colours = G::colours(&Frontend(fe));
        let out = sys::c_alloc(colours.len() * core::mem::size_of::<f32>()) as *mut f32;
        ptr::copy_nonoverlapping(colours.as_ptr(), out, colours.len());
        *ncolours = (colours.len() / 3) as c_int;
        out
    }

    pub unsafe extern "C" fn new_drawstate<G: Game>(
        dr: *mut ffi::drawing,
        state: *const ffi::game_state,
    ) -> *mut ffi::game_drawstate {
        Box::into_raw(Box::new(G::new_drawstate(&mut Drawing(dr), &*(state as *const G::State))))
            as *mut ffi::game_drawstate
    }

    pub unsafe extern "C" fn free_drawstate<G: Game>(dr: *mut ffi::drawing, ds: *mut ffi::game_drawstate) {
        G::free_drawstate(&mut Drawing(dr), *Box::from_raw(ds as *mut G::DrawState))
    }

    pub unsafe extern "C" fn redraw<G: Game>(
        dr: *mut ffi::drawing,
        ds: *mut ffi::game_drawstate,
        old: *const ffi::game_state,
        state: *const ffi::game_state,
        dir: c_int,
        ui: *const ffi::game_ui,
        anim_time: f32,
        flash_time: f32,
    ) {
        G::redraw(
            &mut Drawing(dr),
            &mut *(ds as *mut G::DrawState),
            (old as *const G::State).as_ref(),
            &*(state as *const G::State),
            dir,
            &*(ui as *const G::Ui),
            anim_time,
            flash_time,
        )
    }

    pub unsafe extern "C" fn anim_length<G: Game>(
        old: *const ffi::game_state,
        new: *const ffi::game_state,
        dir: c_int,
        ui: *mut ffi::game_ui,
    ) -> f32 {
        G::anim_length(&*(old as *const G::State), &*(new as *const G::State), dir, &mut *(ui as *mut G::Ui))
    }

    pub unsafe extern "C" fn flash_length<G: Game>(
        old: *const ffi::game_state,
        new: *const ffi::game_state,
        dir: c_int,
        ui: *mut ffi::game_ui,
    ) -> f32 {
        G::flash_length(&*(old as *const G::State), &*(new as *const G::State), dir, &mut *(ui as *mut G::Ui))
    }

    pub unsafe extern "C" fn get_cursor_location<G: Game>(
        ui: *const ffi::game_ui,
        ds: *const ffi::game_drawstate,
        state: *const ffi::game_state,
        p: *const ffi::game_params,
        x: *mut c_int,
        y: *mut c_int,
        w: *mut c_int,
        h: *mut c_int,
    ) {
        let location = G::cursor_location(
            &*(ui as *const G::Ui),
            &*(ds as *const G::DrawState),
            &*(state as *const G::State),
            &*(p as *const G::Params),
        );
        if let Some((cx, cy, cw, ch)) = location {
            *x = cx;
            *y = cy;
            *w = cw;
            *h = ch;
        }
    }

    pub unsafe extern "C" fn status<G: Game>(state: *const ffi::game_state) -> c_int {
        G::status(&*(state as *const G::State))
    }

    pub unsafe extern "C" fn timing_state<G: Game>(
        state: *const ffi::game_state,
        ui: *mut ffi::game_ui,
    ) -> bool {
        G::timing_state(&*(state as *const G::State), &mut *(ui as *mut G::Ui))
    }
}

/// Builds the C function table for a puzzle.
pub const fn table<G: Game>() -> GameTable {
    GameTable(ffi::game {
        name: G::NAME.as_ptr(),
        winhelp_topic: G::WINHELP_TOPIC.as_ptr(),
        htmlhelp_topic: G::HTMLHELP_TOPIC.as_ptr(),
        default_params: Some(shims::default_params::<G>),
        fetch_preset: if G::HAS_PRESET_MENU { None } else { Some(shims::fetch_preset::<G>) },
        preset_menu: if G::HAS_PRESET_MENU { Some(shims::preset_menu::<G>) } else { None },
        decode_params: Some(shims::decode_params::<G>),
        encode_params: Some(shims::encode_params::<G>),
        free_params: Some(shims::free_params::<G>),
        dup_params: Some(shims::dup_params::<G>),
        can_configure: G::CAN_CONFIGURE,
        configure: Some(shims::configure::<G>),
        custom_params: Some(shims::custom_params::<G>),
        validate_params: Some(shims::validate_params::<G>),
        new_desc: Some(shims::new_desc::<G>),
        validate_desc: Some(shims::validate_desc::<G>),
        new_game: Some(shims::new_game::<G>),
        set_public_desc: if G::HAS_PUBLIC_DESC { Some(shims::set_public_desc::<G>) } else { None },
        dup_game: Some(shims::dup_game::<G>),
        free_game: Some(shims::free_game::<G>),
        can_solve: G::CAN_SOLVE,
        solve: if G::CAN_SOLVE { Some(shims::solve::<G>) } else { None },
        can_format_as_text_ever: G::CAN_FORMAT_AS_TEXT_EVER,
        can_format_as_text_now: if G::CAN_FORMAT_AS_TEXT_EVER {
            Some(shims::can_format_as_text_now::<G>)
        } else {
            None
        },
        text_format: if G::CAN_FORMAT_AS_TEXT_EVER { Some(shims::text_format::<G>) } else { None },
        get_prefs: if G::HAS_PREFS { Some(shims::get_prefs::<G>) } else { None },
        set_prefs: if G::HAS_PREFS { Some(shims::set_prefs::<G>) } else { None },
        new_ui: Some(shims::new_ui::<G>),
        free_ui: Some(shims::free_ui::<G>),
        encode_ui: if G::HAS_UI_ENCODING { Some(shims::encode_ui::<G>) } else { None },
        decode_ui: if G::HAS_UI_ENCODING { Some(shims::decode_ui::<G>) } else { None },
        request_keys: if G::HAS_REQUEST_KEYS { Some(shims::request_keys::<G>) } else { None },
        android_cursor_visibility: if G::HAS_CURSOR_VISIBILITY {
            Some(shims::android_cursor_visibility::<G>)
        } else {
            None
        },
        changed_state: Some(shims::changed_state::<G>),
        current_key_label: if G::HAS_KEY_LABELS { Some(shims::current_key_label::<G>) } else { None },
        interpret_move: Some(shims::interpret_move::<G>),
        execute_move: Some(shims::execute_move::<G>),
        preferred_tilesize: G::PREFERRED_TILESIZE,
        compute_size: Some(shims::compute_size::<G>),
        set_size: Some(shims::set_size::<G>),
        colours: Some(shims::colours::<G>),
        new_drawstate: Some(shims::new_drawstate::<G>),
        free_drawstate: Some(shims::free_drawstate::<G>),
        redraw: Some(shims::redraw::<G>),
        anim_length: Some(shims::anim_length::<G>),
        flash_length: Some(shims::flash_length::<G>),
        get_cursor_location: Some(shims::get_cursor_location::<G>),
        status: Some(shims::status::<G>),
        wants_statusbar: G::WANTS_STATUSBAR,
        is_timed: G::IS_TIMED,
        timing_state: if G::IS_TIMED { Some(shims::timing_state::<G>) } else { None },
        flags: G::FLAGS,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_ring_of_arrows_matches_c() {
        for (w, h) in [(2, 2), (3, 5), (6, 4), (1, 7)] {
            let ring: Vec<(i32, i32)> = (0..w)
                .map(|x| (x, -1))
                .chain((0..h).map(|y| (w, y)))
                .chain((0..w).map(|x| (x, h)))
                .chain((0..h).map(|y| (-1, y)))
                .collect();
            for &(cx, cy) in &ring {
                let pos = c2pos(w, h, cx, cy);
                assert_eq!(pos, unsafe { ffi::c2pos(w, h, cx, cy) });
                assert_eq!(pos2c(w, h, pos), (cx, cy));
                for button in [ffi::CURSOR_UP, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_RIGHT] {
                    let diff = c2diff(w, h, cx, cy, button);
                    assert_eq!(diff, unsafe { ffi::c2diff(w, h, cx, cy, button) });
                    assert!((-1..=1).contains(&diff));
                }
            }
            for pos in -3..2 * (w + h) + 3 {
                let (mut cx, mut cy) = (0, 0);
                unsafe { ffi::pos2c(w, h, pos, &mut cx, &mut cy) };
                assert_eq!(pos2c(w, h, pos), (cx, cy));
            }
        }
    }

    #[test]
    fn move_cursor_matches_c() {
        let buttons = [
            ffi::CURSOR_UP,
            ffi::CURSOR_DOWN,
            ffi::CURSOR_LEFT,
            ffi::CURSOR_RIGHT,
            ffi::CURSOR_SELECT,
            'x' as i32,
        ];
        for (maxw, maxh) in [(1, 1), (2, 3), (5, 4)] {
            for x0 in -1..=maxw {
                for y0 in -1..=maxh {
                    for button in buttons {
                        for wrap in [false, true] {
                            for visible in [None, Some(false), Some(true)] {
                                let (mut cx, mut cy, mut cv) = (x0, y0, visible.unwrap_or(false));
                                let c = unsafe {
                                    let v = if visible.is_some() {
                                        &mut cv as *mut bool
                                    } else {
                                        ptr::null_mut()
                                    };
                                    ffi::move_cursor(button, &mut cx, &mut cy, maxw, maxh, wrap, v)
                                };
                                let c = if c == ptr::addr_of_mut!(ffi::CREF_MOVE_UNUSED) as *mut c_char {
                                    Move::Unused
                                } else if c == ptr::addr_of_mut!(ffi::CREF_MOVE_NO_EFFECT) as *mut c_char {
                                    Move::NoEffect
                                } else {
                                    assert!(c == ptr::addr_of_mut!(ffi::CREF_MOVE_UI_UPDATE) as *mut c_char);
                                    Move::UiUpdate
                                };
                                let (mut rx, mut ry, mut rv) = (x0, y0, visible.unwrap_or(false));
                                let r = move_cursor(
                                    button,
                                    &mut rx,
                                    &mut ry,
                                    maxw,
                                    maxh,
                                    wrap,
                                    visible.map(|_| &mut rv),
                                );
                                assert_eq!((c, cx, cy, cv), (r, rx, ry, rv));
                            }
                        }
                    }
                }
            }
        }
    }
}
