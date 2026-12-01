//! The few C library and platform functions the Rust code needs.

#![allow(dead_code)]

use core::ffi::{c_char, c_int, c_void};

extern "C" {
    pub fn malloc(size: usize) -> *mut c_void;
    pub fn realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
    pub fn free(ptr: *mut c_void);
    pub fn posix_memalign(out: *mut *mut c_void, align: usize, size: usize) -> c_int;
    pub fn abort() -> !;
    pub fn getenv(name: *const c_char) -> *const c_char;

    // The C library's maths functions: `core` has none of its own, and
    // the results must be the ones the C code got.
    pub fn sqrt(x: f64) -> f64;
    pub fn ceil(x: f64) -> f64;
    pub fn floor(x: f64) -> f64;
    pub fn sin(x: f64) -> f64;
    pub fn cos(x: f64) -> f64;
    pub fn cosf(x: f32) -> f32;
    pub fn sinf(x: f32) -> f32;
    pub fn acosf(x: f32) -> f32;
    pub fn floorf(x: f32) -> f32;
    pub fn atan(x: f64) -> f64;
    pub fn atan2(y: f64, x: f64) -> f64;

    // Number formatting and parsing exactly as the C did them.
    pub fn snprintf(buf: *mut c_char, size: usize, format: *const c_char, ...) -> c_int;
    pub fn strtod(s: *const c_char, end: *mut *mut c_char) -> f64;
}

#[cfg(not(test))]
extern "C" {
    /// Supplied by the front end; reports the message and does not return
    /// normally.
    pub fn fatal(fmt: *const c_char, ...);
}

/// Allocates `size` bytes that C code may release with `sfree`, aborting if
/// memory runs out (as `smalloc` does).
pub unsafe fn c_alloc(size: usize) -> *mut c_void {
    let p = malloc(size.max(1));
    if p.is_null() {
        abort();
    }
    p
}

/// Copies `bytes` into a new NUL-terminated C string that C code may release
/// with `sfree`.
pub unsafe fn c_string(bytes: &[u8]) -> *mut c_char {
    let p = c_alloc(bytes.len() + 1) as *mut u8;
    core::ptr::copy_nonoverlapping(bytes.as_ptr(), p, bytes.len());
    *p.add(bytes.len()) = 0;
    p as *mut c_char
}
