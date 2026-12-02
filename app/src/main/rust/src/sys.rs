//! The few C library and platform functions the Rust code needs.

#![allow(dead_code)]

use core::ffi::{c_char, c_int, c_long, c_void};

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

/// `struct timespec`, as it is wherever the app or its tests are built.
#[repr(C)]
pub struct Timespec {
    pub tv_sec: c_long,
    pub tv_nsec: c_long,
}

pub const CLOCK_REALTIME: c_int = 0;
#[cfg(not(target_vendor = "apple"))]
pub const CLOCK_MONOTONIC: c_int = 1;
#[cfg(target_vendor = "apple")]
pub const CLOCK_MONOTONIC: c_int = 6;

extern "C" {
    pub fn clock_gettime(clock: c_int, ts: *mut Timespec) -> c_int;
    pub fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
    pub fn exit(status: c_int) -> !;
}

#[cfg(all(target_os = "android", not(test)))]
extern "C" {
    fn __android_log_write(prio: c_int, tag: *const c_char, text: *const c_char) -> c_int;
}

/// Writes all of `bytes` to a file descriptor. Returns whether it could.
pub fn write_all(fd: c_int, mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        let n = unsafe { write(fd, bytes.as_ptr() as *const c_void, bytes.len()) };
        if n <= 0 {
            return false;
        }
        bytes = &bytes[n as usize..];
    }
    true
}

/// Reports why the program cannot go on, where it will be found: on the
/// standard error stream and, in the app, in the system log. The caller
/// then aborts.
#[cfg(not(test))]
pub fn report_fatal(message: &core::ffi::CStr) {
    #[cfg(target_os = "android")]
    unsafe {
        // 7 is ANDROID_LOG_FATAL.
        __android_log_write(7, c"puzzles".as_ptr(), message.as_ptr());
    }
    write_all(2, b"fatal error: ");
    write_all(2, message.to_bytes());
    write_all(2, b"\n");
}

/// Allocates `size` bytes that C code may release with `sfree`, aborting if
/// memory runs out (as `smalloc` does).
pub unsafe fn c_alloc(size: usize) -> *mut c_void {
    unsafe {
        let p = malloc(size.max(1));
        if p.is_null() {
            abort();
        }
        p
    }
}

/// Copies `bytes` into a new NUL-terminated C string that C code may release
/// with `sfree`.
pub unsafe fn c_string(bytes: &[u8]) -> *mut c_char {
    unsafe {
        let p = c_alloc(bytes.len() + 1) as *mut u8;
        core::ptr::copy_nonoverlapping(bytes.as_ptr(), p, bytes.len());
        *p.add(bytes.len()) = 0;
        p as *mut c_char
    }
}
