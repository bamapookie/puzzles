//! `drawing.c`: what stands between the drawing calls a puzzle makes and
//! the front end's table of functions that carry them out.
//!
//! Nearly every call is passed straight through. The exceptions: a
//! thick line the front end cannot draw becomes a polygon, the status
//! bar goes through the mid-end (which may put the time in front of it)
//! and is only sent on when it has changed, and the notices a front end
//! need not take (updates, undo state) are dropped if it has no function
//! for them. Printing is not built into the app and is left out.

// This module is still in C's shape: nearly every function is an `unsafe
// fn` over raw pointers, whose whole body would sit in one `unsafe`
// block and say no more for it.
#![allow(unsafe_op_in_unsafe_fn)]

use crate::ffi::{blitter, drawing, frontend, midend};
use crate::glyphs;
use crate::midend::midend_rewrite_statusbar;
use crate::sys;
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ffi::{c_char, c_int, c_void, CStr};

/// A saved piece of the picture, as the front end knows it: the number
/// it gave it, and its size.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Blit {
    pub id: c_int,
    pub w: c_int,
    pub h: c_int,
}

/// A front end: what the mid-end and the puzzles ask of whatever is
/// showing the game. This is `struct drawing_api` and the front end's
/// handful of functions in `puzzles.h`, with the printing left out.
///
/// What has a body here is what a front end need not take.
pub trait Host {
    /// The background colour the puzzle works its own colours out from.
    fn default_colour(&mut self) -> [f32; 3];
    /// Asks for the mid-end's timer to be called from now on.
    fn activate_timer(&mut self);
    fn deactivate_timer(&mut self);
    /// The game has just been won.
    fn completed(&mut self) {}
    /// Whether the flash at the end of a game is wanted.
    fn allow_flash(&mut self) -> bool {
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn draw_text(
        &mut self,
        x: c_int,
        y: c_int,
        fonttype: c_int,
        fontsize: c_int,
        align: c_int,
        colour: c_int,
        text: &CStr,
    );
    fn draw_rect(&mut self, x: c_int, y: c_int, w: c_int, h: c_int, colour: c_int);
    fn draw_line(&mut self, x1: c_int, y1: c_int, x2: c_int, y2: c_int, colour: c_int);
    /// A line of some thickness. A front end that cannot draw one says
    /// `false`, and is given a polygon.
    fn draw_thick_line(
        &mut self,
        _thickness: f32,
        _x1: f32,
        _y1: f32,
        _x2: f32,
        _y2: f32,
        _colour: c_int,
    ) -> bool {
        false
    }
    /// A polygon, its corners as x and y in turn.
    fn draw_polygon(&mut self, coords: &[c_int], fillcolour: c_int, outlinecolour: c_int);
    fn draw_thick_polygon(
        &mut self,
        thickness: f32,
        coords: &[c_int],
        fillcolour: c_int,
        outlinecolour: c_int,
    );
    fn draw_circle(&mut self, cx: c_int, cy: c_int, radius: c_int, fillcolour: c_int, outlinecolour: c_int);
    fn draw_thick_circle(
        &mut self,
        thickness: f32,
        cx: f32,
        cy: f32,
        radius: f32,
        fillcolour: c_int,
        outlinecolour: c_int,
    );
    /// A rectangle has been drawn in and may be shown.
    fn draw_update(&mut self, _x: c_int, _y: c_int, _w: c_int, _h: c_int) {}
    fn clip(&mut self, x: c_int, y: c_int, w: c_int, h: c_int);
    fn unclip(&mut self);
    fn start_draw(&mut self);
    fn end_draw(&mut self);
    fn status_bar(&mut self, text: &CStr);
    /// Room for a `w` by `h` piece of the picture: the number it is to
    /// be known by.
    fn blitter_new(&mut self, w: c_int, h: c_int) -> c_int;
    fn blitter_free(&mut self, blit: Blit);
    fn blitter_save(&mut self, blit: Blit, x: c_int, y: c_int);
    fn blitter_load(&mut self, blit: Blit, x: c_int, y: c_int);
    /// Picks one of several ways of writing the same text. A front end
    /// with no opinion is given the first that is plain ASCII.
    fn text_fallback(&mut self, _options: &[&CStr]) -> Option<Vec<u8>> {
        None
    }
    /// Whether there is now anything to undo or redo.
    fn changed_state(&mut self, _can_undo: c_int, _can_redo: c_int) {}
    /// The moves after the present one are about to be forgotten.
    fn purging_states(&mut self) {}
    fn inertia_follow(&mut self, _is_solved: bool) {}
}

/// A drawing surface: what a `*mut drawing` points to.
struct DrawingInternal {
    host: *mut dyn Host,
    /// The mid-end the status bar goes through.
    me: *mut midend,
    /// The status text last sent on, allocated by the mid-end.
    laststatus: *mut c_char,
    /// What is drawn in place of text (`glyphs::DOTS`, `glyphs::ICONS`):
    /// nothing, unless the app has asked.
    glyphs: c_int,
    /// The value the app says is held ready to be put down (the key that
    /// enters it), or 0: squares that hold it are ringed.
    held: u8,
    /// The app's look (see [`drawing_set_look`]); the original's when false.
    look: bool,
    /// Under the app's look, how wide a plain line is in pixels.
    hair: f32,
}

unsafe fn host<'a>(dr: *mut drawing) -> &'a mut dyn Host {
    &mut *(*(dr as *mut DrawingInternal)).host
}

/// What a puzzle is given as its `frontend *`: where the mid-end keeps
/// its host.
pub type HostCell = *mut dyn Host;

/// The background colour, for a puzzle that has only the `frontend *`
/// it was handed. With none at all, a light grey.
///
/// # Safety
/// `fe` must be null or what the mid-end gave the puzzle, and `output`
/// room for three floats.
pub unsafe fn frontend_default_colour(fe: *mut frontend, output: *mut f32) {
    let bg = if fe.is_null() { [0.8; 3] } else { (**(fe as *mut HostCell)).default_colour() };
    core::ptr::copy_nonoverlapping(bg.as_ptr(), output, 3);
}

/// # Safety
/// `host` must outlive the drawing, and not be in use by anything else
/// while a call on the drawing runs; `me` may be null if the status bar
/// is never used.
pub unsafe fn drawing_new(host: *mut dyn Host, me: *mut midend) -> *mut drawing {
    Box::into_raw(Box::new(DrawingInternal {
        host,
        me,
        laststatus: core::ptr::null_mut(),
        glyphs: 0,
        held: 0,
        look: false,
        hair: 1.0,
    })) as *mut drawing
}

/// # Safety
/// `dr` must have come from [`drawing_new`] and not be used again.
pub unsafe fn drawing_free(dr: *mut drawing) {
    let dri = Box::from_raw(dr as *mut DrawingInternal);
    sys::free(dri.laststatus as *mut c_void);
}

// Safety, for all the calls below: `dr` must be a live drawing from
// `drawing_new`, and the other pointers as `puzzles.h` says of the
// function of the same name.

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_text(
    dr: *mut drawing,
    x: c_int,
    y: c_int,
    fonttype: c_int,
    fontsize: c_int,
    align: c_int,
    colour: c_int,
    text: *const c_char,
) {
    if (*(dr as *mut DrawingInternal)).glyphs & glyphs::DOTS != 0 {
        let bytes = CStr::from_ptr(text).to_bytes();
        if glyphs::has_digits(bytes) {
            return glyphs::dots(dr, x, y, fonttype, fontsize, align, colour, bytes);
        }
    }
    plain_text(dr, x, y, fonttype, fontsize, align, colour, text)
}

/// Text that is written whatever the app has asked for in place of it.
#[allow(clippy::missing_safety_doc, clippy::too_many_arguments)]
pub unsafe fn plain_text(
    dr: *mut drawing,
    x: c_int,
    y: c_int,
    fonttype: c_int,
    fontsize: c_int,
    align: c_int,
    colour: c_int,
    text: *const c_char,
) {
    host(dr).draw_text(x, y, fonttype, fontsize, align, colour, CStr::from_ptr(text))
}

/// Text that is only a label: a symbol that has to differ from the
/// others and means nothing by its value. Written as it is, never as
/// dots, or drawn as an icon if the app has asked for those.
#[allow(clippy::missing_safety_doc, clippy::too_many_arguments)]
pub unsafe fn draw_label(
    dr: *mut drawing,
    x: c_int,
    y: c_int,
    fonttype: c_int,
    fontsize: c_int,
    align: c_int,
    colour: c_int,
    text: *const c_char,
) {
    if (*(dr as *mut DrawingInternal)).glyphs & glyphs::ICONS != 0 {
        if let Some(index) = glyphs::icon_for(CStr::from_ptr(text).to_bytes()) {
            return glyphs::icon(dr, x, y, fontsize, align, colour, index);
        }
    }
    plain_text(dr, x, y, fonttype, fontsize, align, colour, text)
}

/// Says what is to be drawn in place of text from now on. Returns
/// whether that is a change.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn drawing_set_glyphs(dr: *mut drawing, glyphs: c_int) -> bool {
    let dri = dr as *mut DrawingInternal;
    let changed = (*dri).glyphs != glyphs;
    (*dri).glyphs = glyphs;
    changed
}

/// Says which value is held ready (0 for none). Returns whether that is
/// a change.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn drawing_set_held(dr: *mut drawing, held: u8) -> bool {
    let dri = dr as *mut DrawingInternal;
    let changed = (*dri).held != held;
    (*dri).held = held;
    changed
}

/// Says whether things are drawn in the app's look rather than the
/// original's (flat rounded tiles for bevelled ones, which each puzzle
/// sees to by asking [`drawing_look`]), and how wide a plain line then
/// is. Only the app asks for it. Returns whether the look changed.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn drawing_set_look(dr: *mut drawing, look: bool, hair: f32) -> bool {
    let dri = dr as *mut DrawingInternal;
    let changed = (*dri).look != look;
    (*dri).look = look;
    (*dri).hair = if look { hair.max(1.0) } else { 1.0 };
    changed
}

/// Whether the app's look is wanted.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn drawing_look(dr: *mut drawing) -> bool {
    (*(dr as *mut DrawingInternal)).look
}

/// Whether `text` is the value held ready: the one character its key
/// enters, in either case.
fn is_held(held: u8, text: &[u8]) -> bool {
    held != 0 && text.len() == 1 && text[0].eq_ignore_ascii_case(&held)
}

/// For a puzzle to call where it has drawn the value a square holds:
/// rings it, if it is the value the app says is held ready. Nothing is
/// drawn unless the app has said so, which the original never does.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_held(
    dr: *mut drawing,
    cx: c_int,
    cy: c_int,
    radius: c_int,
    colour: c_int,
    text: *const c_char,
) {
    if !is_held((*(dr as *mut DrawingInternal)).held, CStr::from_ptr(text).to_bytes()) {
        return;
    }
    // Heavier on a large square, so that it shows when zoomed in.
    for inset in 0..(radius / 10).clamp(1, 4) {
        host(dr).draw_circle(cx, cy, radius - inset, -1, colour);
    }
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_rect(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int, colour: c_int) {
    host(dr).draw_rect(x, y, w, h, colour)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_line(dr: *mut drawing, x1: c_int, y1: c_int, x2: c_int, y2: c_int, colour: c_int) {
    let hair = (*(dr as *mut DrawingInternal)).hair;
    if hair > 1.0 && host(dr).draw_thick_line(hair, x1 as f32, y1 as f32, x2 as f32, y2 as f32, colour) {
        return;
    }
    host(dr).draw_line(x1, y1, x2, y2, colour)
}

/// A line of some thickness, never under a pixel. A front end with no
/// function for it gets a filled polygon; the 0.2 taken off its half
/// width makes up for the polygon's whole-number corners.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_thick_line(
    dr: *mut drawing,
    thickness: f32,
    x1: f32,
    y1: f32,
    x2: f32,
    y2: f32,
    colour: c_int,
) {
    let thickness = if thickness < 1.0 { 1.0 } else { thickness };
    let host = host(dr);
    if !host.draw_thick_line(thickness, x1, y1, x2, y2, colour) {
        let len = sys::sqrt(((x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1)) as f64) as f32;
        let tvhatx = (x2 - x1) / len * (thickness / 2.0 - 0.2);
        let tvhaty = (y2 - y1) / len * (thickness / 2.0 - 0.2);
        let p = [
            (x1 - tvhaty) as c_int,
            (y1 + tvhatx) as c_int,
            (x2 - tvhaty) as c_int,
            (y2 + tvhatx) as c_int,
            (x2 + tvhaty) as c_int,
            (y2 - tvhatx) as c_int,
            (x1 + tvhaty) as c_int,
            (y1 - tvhatx) as c_int,
        ];
        host.draw_polygon(&p, colour, colour);
    }
}

/// The corners of a polygon as a slice: none, if there are said to be
/// fewer than one.
unsafe fn corners<'a>(coords: *const c_int, npoints: c_int) -> &'a [c_int] {
    if npoints <= 0 {
        &[]
    } else {
        core::slice::from_raw_parts(coords, 2 * npoints as usize)
    }
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_polygon(
    dr: *mut drawing,
    coords: *const c_int,
    npoints: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    host(dr).draw_polygon(corners(coords, npoints), fillcolour, outlinecolour)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_thick_polygon(
    dr: *mut drawing,
    thickness: f32,
    coords: *mut c_int,
    npoints: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    host(dr).draw_thick_polygon(thickness, corners(coords, npoints), fillcolour, outlinecolour)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_circle(
    dr: *mut drawing,
    cx: c_int,
    cy: c_int,
    radius: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    host(dr).draw_circle(cx, cy, radius, fillcolour, outlinecolour)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_thick_circle(
    dr: *mut drawing,
    thickness: f32,
    cx: f32,
    cy: f32,
    radius: f32,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    host(dr).draw_thick_circle(thickness, cx, cy, radius, fillcolour, outlinecolour)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn draw_update(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int) {
    host(dr).draw_update(x, y, w, h)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn clip(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int) {
    host(dr).clip(x, y, w, h)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn unclip(dr: *mut drawing) {
    host(dr).unclip()
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn start_draw(dr: *mut drawing) {
    host(dr).start_draw()
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn end_draw(dr: *mut drawing) {
    host(dr).end_draw()
}

/// Picks, from several ways of writing the same text, one the front end
/// can show: its own choice if it has a function for that (and there is
/// a drawing at all), or else the first that is plain ASCII, of which
/// the caller must have given at least one. The answer is the caller's
/// to free.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn text_fallback(dr: *mut drawing, strings: *const *const c_char, nstrings: c_int) -> *mut c_char {
    let options: Vec<&CStr> =
        (0..nstrings.max(0) as usize).map(|i| CStr::from_ptr(*strings.add(i))).collect();
    if !dr.is_null() {
        if let Some(chosen) = host(dr).text_fallback(&options) {
            return sys::c_string(&chosen);
        }
    }
    for s in options {
        if s.to_bytes().is_ascii() {
            return sys::c_string(s.to_bytes());
        }
    }
    panic!("Should never get here");
}

/// Sets the status bar, by way of the mid-end, and only if the text
/// that comes back is not what is there already.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn status_bar(dr: *mut drawing, text: *const c_char) {
    let dri = dr as *mut DrawingInternal;
    assert!(!(*dri).me.is_null());
    let rewritten = midend_rewrite_statusbar((*dri).me, text);
    if (*dri).laststatus.is_null() || CStr::from_ptr(rewritten) != CStr::from_ptr((*dri).laststatus) {
        host(dr).status_bar(CStr::from_ptr(rewritten));
        sys::free((*dri).laststatus as *mut c_void);
        (*dri).laststatus = rewritten;
    } else {
        sys::free(rewritten as *mut c_void);
    }
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn blitter_new(dr: *mut drawing, w: c_int, h: c_int) -> *mut blitter {
    let id = host(dr).blitter_new(w, h);
    Box::into_raw(Box::new(Blit { id, w, h })) as *mut blitter
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn blitter_free(dr: *mut drawing, bl: *mut blitter) {
    let blit = Box::from_raw(bl as *mut Blit);
    host(dr).blitter_free(*blit)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn blitter_save(dr: *mut drawing, bl: *mut blitter, x: c_int, y: c_int) {
    host(dr).blitter_save(*(bl as *mut Blit), x, y)
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn blitter_load(dr: *mut drawing, bl: *mut blitter, x: c_int, y: c_int) {
    host(dr).blitter_load(*(bl as *mut Blit), x, y)
}

/// Tells the front end whether there is now anything to undo or redo.
/// A mid-end made without a drawing has nobody to tell.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn changed_state(dr: *mut drawing, can_undo: c_int, can_redo: c_int) {
    if dr.is_null() {
        return;
    }
    host(dr).changed_state(can_undo, can_redo)
}

/// Tells the front end that the moves after the present one are about
/// to be forgotten.
#[allow(clippy::missing_safety_doc)]
pub unsafe fn purging_states(dr: *mut drawing) {
    if dr.is_null() {
        return;
    }
    host(dr).purging_states()
}

#[allow(clippy::missing_safety_doc)]
pub unsafe fn inertia_follow(dr: *mut drawing, is_solved: bool) {
    host(dr).inertia_follow(is_solved)
}
