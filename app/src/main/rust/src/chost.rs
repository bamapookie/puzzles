//! A front end written in C, as the mid-end's host: for the tests, whose
//! own front end (`cref/harness.c`) plays the Rust puzzles on the Rust
//! mid-end through the same C interface the original has. This is that
//! interface (`struct drawing_api` and the front end's functions in
//! `puzzles.h`) laid over [`Host`].

use crate::drawing::{Blit, Host};
use crate::ffi::{blitter, drawing, frontend};
use crate::sys;
use alloc::vec::Vec;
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

extern "C" {
    fn frontend_default_colour(fe: *mut frontend, output: *mut f32);
    fn activate_timer(fe: *mut frontend);
    fn deactivate_timer(fe: *mut frontend);
    fn android_completed(fe: *mut frontend);
    fn allow_flash(fe: *mut frontend) -> c_int;
}

/// A C front end and its table of drawing functions.
pub struct CHost {
    fe: *mut frontend,
    api: *const DrawingApi,
    /// What the drawing functions are handed: `struct drawing`, by which
    /// they find their own handle.
    dr: drawing,
    /// The front end's blitters, by the numbers they are known by here.
    blitters: Vec<*mut blitter>,
}

impl CHost {
    /// # Safety
    /// `fe` must be what the front end's functions take, and `api` (which
    /// may be null, if nothing will be drawn) its functions, taking
    /// `handle`; all must outlive the host.
    pub unsafe fn new(fe: *mut frontend, api: *const DrawingApi, handle: *mut c_void) -> CHost {
        unsafe {
            if !api.is_null() {
                assert!(
                    (*api).version == DRAWING_API_VERSION,
                    "Drawing API version mismatch: expected: {DRAWING_API_VERSION}, actual: {}",
                    (*api).version
                );
            }
            CHost { fe, api, dr: drawing { api: api as *const c_void, handle }, blitters: Vec::new() }
        }
    }

    fn api(&self) -> &DrawingApi {
        // SAFETY: see `new`. Nothing is drawn through a host with no
        // functions.
        unsafe { self.api.as_ref() }.expect("this front end does not draw")
    }
}

// SAFETY, for every block below: see `new`; each function is called as
// `puzzles.h` declares it.
impl Host for CHost {
    fn default_colour(&mut self) -> [f32; 3] {
        let mut out = [0.0; 3];
        unsafe { frontend_default_colour(self.fe, out.as_mut_ptr()) };
        out
    }
    fn activate_timer(&mut self) {
        unsafe { activate_timer(self.fe) }
    }
    fn deactivate_timer(&mut self) {
        unsafe { deactivate_timer(self.fe) }
    }
    fn completed(&mut self) {
        unsafe { android_completed(self.fe) }
    }
    fn allow_flash(&mut self) -> bool {
        unsafe { allow_flash(self.fe) != 0 }
    }

    fn draw_text(
        &mut self,
        x: c_int,
        y: c_int,
        fonttype: c_int,
        fontsize: c_int,
        align: c_int,
        colour: c_int,
        text: &CStr,
    ) {
        let f = self.api().draw_text.unwrap();
        unsafe { f(&mut self.dr, x, y, fonttype, fontsize, align, colour, text.as_ptr()) }
    }
    fn draw_rect(&mut self, x: c_int, y: c_int, w: c_int, h: c_int, colour: c_int) {
        let f = self.api().draw_rect.unwrap();
        unsafe { f(&mut self.dr, x, y, w, h, colour) }
    }
    fn draw_line(&mut self, x1: c_int, y1: c_int, x2: c_int, y2: c_int, colour: c_int) {
        let f = self.api().draw_line.unwrap();
        unsafe { f(&mut self.dr, x1, y1, x2, y2, colour) }
    }
    fn draw_thick_line(&mut self, thickness: f32, x1: f32, y1: f32, x2: f32, y2: f32, colour: c_int) -> bool {
        let Some(f) = self.api().draw_thick_line else {
            return false;
        };
        unsafe { f(&mut self.dr, thickness, x1, y1, x2, y2, colour) };
        true
    }
    fn draw_polygon(&mut self, coords: &[c_int], fillcolour: c_int, outlinecolour: c_int) {
        let f = self.api().draw_polygon.unwrap();
        unsafe { f(&mut self.dr, coords.as_ptr(), (coords.len() / 2) as c_int, fillcolour, outlinecolour) }
    }
    fn draw_thick_polygon(
        &mut self,
        thickness: f32,
        coords: &[c_int],
        fillcolour: c_int,
        outlinecolour: c_int,
    ) {
        let f = self.api().draw_thick_polygon.unwrap();
        let n = (coords.len() / 2) as c_int;
        unsafe { f(&mut self.dr, thickness, coords.as_ptr(), n, fillcolour, outlinecolour) }
    }
    fn draw_circle(&mut self, cx: c_int, cy: c_int, radius: c_int, fillcolour: c_int, outlinecolour: c_int) {
        let f = self.api().draw_circle.unwrap();
        unsafe { f(&mut self.dr, cx, cy, radius, fillcolour, outlinecolour) }
    }
    fn draw_thick_circle(
        &mut self,
        thickness: f32,
        cx: f32,
        cy: f32,
        radius: f32,
        fillcolour: c_int,
        outlinecolour: c_int,
    ) {
        let f = self.api().draw_thick_circle.unwrap();
        unsafe { f(&mut self.dr, thickness, cx, cy, radius, fillcolour, outlinecolour) }
    }
    fn draw_update(&mut self, x: c_int, y: c_int, w: c_int, h: c_int) {
        if let Some(f) = self.api().draw_update {
            unsafe { f(&mut self.dr, x, y, w, h) }
        }
    }
    fn clip(&mut self, x: c_int, y: c_int, w: c_int, h: c_int) {
        let f = self.api().clip.unwrap();
        unsafe { f(&mut self.dr, x, y, w, h) }
    }
    fn unclip(&mut self) {
        let f = self.api().unclip.unwrap();
        unsafe { f(&mut self.dr) }
    }
    fn start_draw(&mut self) {
        let f = self.api().start_draw.unwrap();
        unsafe { f(&mut self.dr) }
    }
    fn end_draw(&mut self) {
        let f = self.api().end_draw.unwrap();
        unsafe { f(&mut self.dr) }
    }
    fn status_bar(&mut self, text: &CStr) {
        if let Some(f) = self.api().status_bar {
            unsafe { f(&mut self.dr, text.as_ptr()) }
        }
    }
    fn blitter_new(&mut self, w: c_int, h: c_int) -> c_int {
        let f = self.api().blitter_new.unwrap();
        self.blitters.push(unsafe { f(&mut self.dr, w, h) });
        self.blitters.len() as c_int - 1
    }
    fn blitter_free(&mut self, blit: Blit) {
        let f = self.api().blitter_free.unwrap();
        let bl = core::mem::replace(&mut self.blitters[blit.id as usize], core::ptr::null_mut());
        unsafe { f(&mut self.dr, bl) }
    }
    fn blitter_save(&mut self, blit: Blit, x: c_int, y: c_int) {
        let f = self.api().blitter_save.unwrap();
        unsafe { f(&mut self.dr, self.blitters[blit.id as usize], x, y) }
    }
    fn blitter_load(&mut self, blit: Blit, x: c_int, y: c_int) {
        let f = self.api().blitter_load.unwrap();
        unsafe { f(&mut self.dr, self.blitters[blit.id as usize], x, y) }
    }
    fn text_fallback(&mut self, options: &[&CStr]) -> Option<Vec<u8>> {
        let f = self.api().text_fallback?;
        let strings: Vec<*const c_char> = options.iter().map(|s| s.as_ptr()).collect();
        // The answer is ours to free.
        unsafe {
            let chosen = f(&mut self.dr, strings.as_ptr(), strings.len() as c_int);
            let ret = CStr::from_ptr(chosen).to_bytes().to_vec();
            sys::free(chosen as *mut c_void);
            Some(ret)
        }
    }
    fn changed_state(&mut self, can_undo: c_int, can_redo: c_int) {
        if let Some(f) = self.api().changed_state {
            unsafe { f(&mut self.dr, can_undo, can_redo) }
        }
    }
    fn purging_states(&mut self) {
        if let Some(f) = self.api().purging_states {
            unsafe { f(&mut self.dr) }
        }
    }
    fn inertia_follow(&mut self, is_solved: bool) {
        if let Some(f) = self.api().inertia_follow {
            unsafe { f(&mut self.dr, is_solved) }
        }
    }
}
