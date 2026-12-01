//! `drawing.c`: what stands between the drawing calls a puzzle makes and
//! the front end's table of functions that carry them out.
//!
//! Nearly every call is passed straight through. The exceptions: a
//! thick line the front end cannot draw becomes a polygon, the status
//! bar goes through the mid-end (which may put the time in front of it)
//! and is only sent on when it has changed, and the notices a front end
//! need not take (updates, undo state) are dropped if it has no function
//! for them. Printing is not built into the app and is left out.

use crate::ffi::{blitter, drawing, midend};
use crate::glyphs;
use crate::midend::midend_rewrite_statusbar;
use crate::sys;
use core::ffi::{c_char, c_int, c_void, CStr};

/// The version of [`DrawingApi`] this code is written for.
const DRAWING_API_VERSION: c_int = 1;

/// The front end's functions, as `struct drawing_api` in `puzzles.h`.
#[repr(C)]
pub struct DrawingApi {
    pub version: c_int,
    pub draw_text:
        Option<unsafe extern "C" fn(*mut drawing, c_int, c_int, c_int, c_int, c_int, c_int, *const c_char)>,
    pub draw_rect: Option<unsafe extern "C" fn(*mut drawing, c_int, c_int, c_int, c_int, c_int)>,
    pub draw_line: Option<unsafe extern "C" fn(*mut drawing, c_int, c_int, c_int, c_int, c_int)>,
    pub draw_polygon: Option<unsafe extern "C" fn(*mut drawing, *const c_int, c_int, c_int, c_int)>,
    pub draw_thick_polygon:
        Option<unsafe extern "C" fn(*mut drawing, f32, *const c_int, c_int, c_int, c_int)>,
    pub draw_circle: Option<unsafe extern "C" fn(*mut drawing, c_int, c_int, c_int, c_int, c_int)>,
    pub draw_thick_circle: Option<unsafe extern "C" fn(*mut drawing, f32, f32, f32, f32, c_int, c_int)>,
    pub draw_update: Option<unsafe extern "C" fn(*mut drawing, c_int, c_int, c_int, c_int)>,
    pub clip: Option<unsafe extern "C" fn(*mut drawing, c_int, c_int, c_int, c_int)>,
    pub unclip: Option<unsafe extern "C" fn(*mut drawing)>,
    pub start_draw: Option<unsafe extern "C" fn(*mut drawing)>,
    pub end_draw: Option<unsafe extern "C" fn(*mut drawing)>,
    pub status_bar: Option<unsafe extern "C" fn(*mut drawing, *const c_char)>,
    pub blitter_new: Option<unsafe extern "C" fn(*mut drawing, c_int, c_int) -> *mut blitter>,
    pub blitter_free: Option<unsafe extern "C" fn(*mut drawing, *mut blitter)>,
    pub blitter_save: Option<unsafe extern "C" fn(*mut drawing, *mut blitter, c_int, c_int)>,
    pub blitter_load: Option<unsafe extern "C" fn(*mut drawing, *mut blitter, c_int, c_int)>,
    /// The eight printing functions, which nothing here calls.
    pub printing: [Option<unsafe extern "C" fn()>; 8],
    pub text_fallback: Option<unsafe extern "C" fn(*mut drawing, *const *const c_char, c_int) -> *mut c_char>,
    pub changed_state: Option<unsafe extern "C" fn(*mut drawing, c_int, c_int)>,
    pub purging_states: Option<unsafe extern "C" fn(*mut drawing)>,
    pub draw_thick_line: Option<unsafe extern "C" fn(*mut drawing, f32, f32, f32, f32, f32, c_int)>,
    pub inertia_follow: Option<unsafe extern "C" fn(*mut drawing, bool)>,
}

/// A drawing surface. The front end sees only the first two fields
/// (`struct drawing`), through which it finds its own handle.
#[repr(C)]
struct DrawingInternal {
    api: *const DrawingApi,
    handle: *mut c_void,
    /// The mid-end the status bar goes through.
    me: *mut midend,
    /// The status text last sent on, allocated by the mid-end.
    laststatus: *mut c_char,
    /// What is drawn in place of text (`glyphs::DOTS`, `glyphs::ICONS`):
    /// nothing, unless the app has asked.
    glyphs: c_int,
}

unsafe fn api<'a>(dr: *mut drawing) -> &'a DrawingApi {
    &*(*(dr as *mut DrawingInternal)).api
}

/// # Safety
/// `api` must outlive the drawing; `me` may be null if the status bar is
/// never used.
#[no_mangle]
pub unsafe extern "C" fn drawing_new(
    api: *const DrawingApi,
    me: *mut midend,
    handle: *mut c_void,
) -> *mut drawing {
    assert!(
        (*api).version == DRAWING_API_VERSION,
        "Drawing API version mismatch: expected: {DRAWING_API_VERSION}, actual: {}",
        (*api).version
    );
    let dri = sys::c_alloc(core::mem::size_of::<DrawingInternal>()) as *mut DrawingInternal;
    dri.write(DrawingInternal { api, handle, me, laststatus: core::ptr::null_mut(), glyphs: 0 });
    dri as *mut drawing
}

/// # Safety
/// `dr` must have come from [`drawing_new`] and not be used again.
#[no_mangle]
pub unsafe extern "C" fn drawing_free(dr: *mut drawing) {
    let dri = dr as *mut DrawingInternal;
    sys::free((*dri).laststatus as *mut c_void);
    sys::free(dri as *mut c_void);
}

// Safety, for all the calls below: `dr` must be a live drawing from
// `drawing_new`, and the other pointers as the front end's function of
// the same name requires.

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_text(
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
    (api(dr).draw_text.unwrap())(dr, x, y, fonttype, fontsize, align, colour, text)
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

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_rect(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int, colour: c_int) {
    (api(dr).draw_rect.unwrap())(dr, x, y, w, h, colour)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_line(
    dr: *mut drawing,
    x1: c_int,
    y1: c_int,
    x2: c_int,
    y2: c_int,
    colour: c_int,
) {
    (api(dr).draw_line.unwrap())(dr, x1, y1, x2, y2, colour)
}

/// A line of some thickness, never under a pixel. A front end with no
/// function for it gets a filled polygon; the 0.2 taken off its half
/// width makes up for the polygon's whole-number corners.
#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_thick_line(
    dr: *mut drawing,
    thickness: f32,
    x1: f32,
    y1: f32,
    x2: f32,
    y2: f32,
    colour: c_int,
) {
    let thickness = if thickness < 1.0 { 1.0 } else { thickness };
    let api = api(dr);
    if let Some(f) = api.draw_thick_line {
        f(dr, thickness, x1, y1, x2, y2, colour);
    } else {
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
        (api.draw_polygon.unwrap())(dr, p.as_ptr(), 4, colour, colour);
    }
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_polygon(
    dr: *mut drawing,
    coords: *const c_int,
    npoints: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    (api(dr).draw_polygon.unwrap())(dr, coords, npoints, fillcolour, outlinecolour)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_thick_polygon(
    dr: *mut drawing,
    thickness: f32,
    coords: *mut c_int,
    npoints: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    (api(dr).draw_thick_polygon.unwrap())(dr, thickness, coords, npoints, fillcolour, outlinecolour)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_circle(
    dr: *mut drawing,
    cx: c_int,
    cy: c_int,
    radius: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    (api(dr).draw_circle.unwrap())(dr, cx, cy, radius, fillcolour, outlinecolour)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_thick_circle(
    dr: *mut drawing,
    thickness: f32,
    cx: f32,
    cy: f32,
    radius: f32,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    (api(dr).draw_thick_circle.unwrap())(dr, thickness, cx, cy, radius, fillcolour, outlinecolour)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn draw_update(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int) {
    if let Some(f) = api(dr).draw_update {
        f(dr, x, y, w, h);
    }
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn clip(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int) {
    (api(dr).clip.unwrap())(dr, x, y, w, h)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn unclip(dr: *mut drawing) {
    (api(dr).unclip.unwrap())(dr)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn start_draw(dr: *mut drawing) {
    (api(dr).start_draw.unwrap())(dr)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn end_draw(dr: *mut drawing) {
    (api(dr).end_draw.unwrap())(dr)
}

/// Picks, from several ways of writing the same text, one the front end
/// can show: its own choice if it has a function for that (and there is
/// a drawing at all), or else the first that is plain ASCII, of which
/// the caller must have given at least one. The answer is the caller's
/// to free.
#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn text_fallback(
    dr: *mut drawing,
    strings: *const *const c_char,
    nstrings: c_int,
) -> *mut c_char {
    if !dr.is_null() {
        if let Some(f) = api(dr).text_fallback {
            return f(dr, strings, nstrings);
        }
    }
    for i in 0..nstrings.max(0) as usize {
        let s = CStr::from_ptr(*strings.add(i)).to_bytes();
        if s.is_ascii() {
            return sys::c_string(s);
        }
    }
    panic!("Should never get here");
}

/// Sets the status bar, by way of the mid-end, and only if the text
/// that comes back is not what is there already.
#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn status_bar(dr: *mut drawing, text: *const c_char) {
    let dri = dr as *mut DrawingInternal;
    let Some(f) = (*(*dri).api).status_bar else {
        return;
    };
    assert!(!(*dri).me.is_null());
    let rewritten = midend_rewrite_statusbar((*dri).me, text);
    if (*dri).laststatus.is_null() || CStr::from_ptr(rewritten) != CStr::from_ptr((*dri).laststatus) {
        f(dr, rewritten);
        sys::free((*dri).laststatus as *mut c_void);
        (*dri).laststatus = rewritten;
    } else {
        sys::free(rewritten as *mut c_void);
    }
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn blitter_new(dr: *mut drawing, w: c_int, h: c_int) -> *mut blitter {
    (api(dr).blitter_new.unwrap())(dr, w, h)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn blitter_free(dr: *mut drawing, bl: *mut blitter) {
    (api(dr).blitter_free.unwrap())(dr, bl)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn blitter_save(dr: *mut drawing, bl: *mut blitter, x: c_int, y: c_int) {
    (api(dr).blitter_save.unwrap())(dr, bl, x, y)
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn blitter_load(dr: *mut drawing, bl: *mut blitter, x: c_int, y: c_int) {
    (api(dr).blitter_load.unwrap())(dr, bl, x, y)
}

/// Tells the front end whether there is now anything to undo or redo.
/// A mid-end made without a drawing has nobody to tell.
#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn changed_state(dr: *mut drawing, can_undo: c_int, can_redo: c_int) {
    if dr.is_null() {
        return;
    }
    if let Some(f) = api(dr).changed_state {
        f(dr, can_undo, can_redo);
    }
}

/// Tells the front end that the moves after the present one are about
/// to be forgotten.
#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn purging_states(dr: *mut drawing) {
    if dr.is_null() {
        return;
    }
    if let Some(f) = api(dr).purging_states {
        f(dr);
    }
}

#[no_mangle]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn inertia_follow(dr: *mut drawing, is_solved: bool) {
    if let Some(f) = api(dr).inertia_follow {
        f(dr, is_solved);
    }
}
