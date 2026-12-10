//! Rust port of Simon Tatham's Portable Puzzle Collection.
//!
//! The collection was moved from C to Rust one module at a time. Each ported
//! module exported the same C symbols as the file it replaced, so whatever C
//! was left could not tell the difference, and the build simply left the C
//! file out. Now none is left: the app's front end (`frontend`, `jni`,
//! `generator`) is Rust as well, and the library exports only what the JVM
//! and the generator process start from. The tests still build the original
//! C and play it side by side with every port: see `docs/RUST_PORT.md`. What
//! the tests' C front end calls keeps its C name in the test build alone.
//!
//! The library is `no_std` so that it adds nothing to the app but the code
//! itself; memory comes from the C allocator, which lets C free what Rust
//! allocates and the other way round.

#![deny(unsafe_op_in_unsafe_fn)]
#![cfg_attr(not(test), no_std)]
// The ports are meant to be read side by side with the C they replace, so
// these purely stylistic lints give way to keeping the same shape.
#![allow(
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::int_plus_one,
    clippy::manual_range_contains,
    clippy::needless_range_loop,
    clippy::too_many_arguments
)]

extern crate alloc;

pub mod celebrate;
#[cfg(test)]
mod chost;
pub mod divvy;
pub mod drawing;
pub mod dsf;
pub mod ffi;
pub mod findloop;
pub mod frontend;
pub mod game;
pub mod glyphs;
pub mod grid;
pub mod hat;
pub mod latin;
pub mod laydomino;
pub mod list;
pub mod loopgen;
pub mod matching;
pub mod midend;
pub mod misc;
pub mod penrose;
pub mod penrose_legacy;
pub mod puzzles;
pub mod random;
pub mod sort;
pub mod spectre;
mod sys;
pub mod tree234;
pub mod util;

// Where the JVM and the generator process come in, which is nothing
// the tests can call.
#[cfg(not(test))]
mod generator;
#[cfg(not(test))]
mod jni;
#[cfg(not(test))]
mod jvm;

#[cfg(all(test, not(feature = "c-reference")))]
compile_error!("the tests compare against the original C: run `cargo test --features c-reference`");

#[cfg(test)]
mod harness;

#[cfg(not(test))]
mod runtime {
    use crate::sys;
    use core::alloc::{GlobalAlloc, Layout};
    use core::fmt::Write;

    /// Allocates from the C heap, as the rest of the collection does.
    struct CAllocator;

    /// Alignment `malloc` guarantees on every platform we build for.
    const MALLOC_ALIGN: usize = 8;

    unsafe impl GlobalAlloc for CAllocator {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            unsafe {
                if layout.align() <= MALLOC_ALIGN {
                    sys::malloc(layout.size()) as *mut u8
                } else {
                    let mut out = core::ptr::null_mut();
                    if sys::posix_memalign(
                        &mut out,
                        layout.align().max(core::mem::size_of::<usize>()),
                        layout.size(),
                    ) != 0
                    {
                        return core::ptr::null_mut();
                    }
                    out as *mut u8
                }
            }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, _layout: Layout) {
            unsafe { sys::free(ptr as *mut core::ffi::c_void) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            unsafe {
                if layout.align() <= MALLOC_ALIGN {
                    sys::realloc(ptr as *mut core::ffi::c_void, new_size) as *mut u8
                } else {
                    let new_layout = Layout::from_size_align_unchecked(new_size, layout.align());
                    let new_ptr = self.alloc(new_layout);
                    if !new_ptr.is_null() {
                        core::ptr::copy_nonoverlapping(ptr, new_ptr, layout.size().min(new_size));
                        self.dealloc(ptr, layout);
                    }
                    new_ptr
                }
            }
        }
    }

    #[global_allocator]
    static ALLOCATOR: CAllocator = CAllocator;

    /// A fixed buffer to format a panic message into without allocating.
    struct MessageBuffer {
        bytes: [u8; 256],
        len: usize,
    }

    impl Write for MessageBuffer {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            // Leave room for the terminating NUL.
            let space = self.bytes.len() - 1 - self.len;
            let n = s.len().min(space);
            self.bytes[self.len..self.len + n].copy_from_slice(&s.as_bytes()[..n]);
            self.len += n;
            Ok(())
        }
    }

    /// The precompiled core library refers to this even though panics abort
    /// and nothing ever unwinds, so that it is never called.
    #[no_mangle]
    extern "C" fn rust_eh_personality() {}

    /// A Rust panic is reported the same way as a failed assertion in C.
    #[panic_handler]
    fn panic(info: &core::panic::PanicInfo) -> ! {
        let mut msg = MessageBuffer { bytes: [0; 256], len: 0 };
        let _ = write!(msg, "{info}");
        // The buffer was zeroed and its last byte is never written.
        let text = core::ffi::CStr::from_bytes_until_nul(&msg.bytes).unwrap_or(c"panic");
        sys::report_fatal(text);
        unsafe { sys::abort() }
    }
}
