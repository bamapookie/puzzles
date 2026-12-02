//! The JVM, as far as the bridge needs it: the one place that calls
//! through its tables.
//!
//! The few JNI functions used are called by their fixed places in the
//! table of functions, which is all that `jni.h` would have said. What
//! comes out of this module is safe to use because of where its values
//! come from: an `Env`, a `Str` or a `StrArray` cannot be made in Rust;
//! they are the types of a native method's arguments, and it is the JVM
//! that fills them in, for the length of that call. `load` is where the
//! natives are handed over, and where that has to be promised.

#![deny(unsafe_op_in_unsafe_fn)]

use alloc::vec::Vec;
use core::ffi::{c_char, c_void, CStr};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, Ordering};

pub type Jint = i32;
pub type Jlong = i64;
pub type Jboolean = u8;

type Raw = *mut c_void;
type Table = *mut *const *const c_void;

/// `JNIEnv *`, as a native method is given it: good for that call, on
/// that thread.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct Env(Table);

/// A `jstring` argument, which may be null.
#[repr(transparent)]
pub struct Str(Raw);

/// A `jobjectArray` argument of strings, which may be null.
#[repr(transparent)]
pub struct StrArray(Raw);

/// A `jclass` argument: the class a static native belongs to.
#[repr(transparent)]
pub struct Class(Raw);

/// Something to give back to the JVM: a string, an array, or null.
#[repr(transparent)]
pub struct Object(Raw);

impl Object {
    pub const NULL: Object = Object(null_mut());
}

pub const JNI_VERSION_1_6: Jint = 0x0001_0006;
pub const JNI_ERR: Jint = -1;

// Places in the table of `JNIEnv` (`struct JNINativeInterface`).
const FIND_CLASS: usize = 6;
const THROW_NEW: usize = 14;
const NEW_GLOBAL_REF: usize = 21;
const DELETE_LOCAL_REF: usize = 23;
const NEW_STRING_UTF: usize = 167;
const GET_STRING_UTF_CHARS: usize = 169;
const RELEASE_STRING_UTF_CHARS: usize = 170;
const GET_ARRAY_LENGTH: usize = 171;
const GET_OBJECT_ARRAY_ELEMENT: usize = 173;
const NEW_INT_ARRAY: usize = 179;
const NEW_FLOAT_ARRAY: usize = 181;
const SET_INT_ARRAY_REGION: usize = 211;
const SET_FLOAT_ARRAY_REGION: usize = 213;
const REGISTER_NATIVES: usize = 215;
// And in that of `JavaVM` (`struct JNIInvokeInterface`).
const GET_ENV: usize = 6;

/// The function at a place in a table, as the type the caller says it
/// is. For use in `unsafe`: the table must be the JVM's and the type
/// what JNI gives for that place.
macro_rules! entry {
    ($table:expr, $at:expr, fn($($arg:ty),*) $(-> $ret:ty)?) => {
        core::mem::transmute::<*const c_void, unsafe extern "C" fn($($arg),*) $(-> $ret)?>(
            *(*$table).add($at),
        )
    };
}

/// `java.lang.IllegalArgumentException`, held from `load` on.
static ILLEGAL_ARGUMENT: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

// SAFETY, for every block below: `self.0` is the JVM's own (see `Env`),
// each function is called as JNI declares it, and the objects passed are
// ones the JVM gave for this call, of the kind their types say.
impl Env {
    /// Leaves an `IllegalArgumentException` saying `why` for the JVM to
    /// throw when the native returns.
    pub fn throw(self, why: &CStr) {
        let class = ILLEGAL_ARGUMENT.load(Ordering::Relaxed);
        if class.is_null() {
            return;
        }
        unsafe {
            entry!(self.0, THROW_NEW, fn(Table, Raw, *const c_char) -> Jint)(self.0, class, why.as_ptr());
        }
    }

    /// A Java string of `text`.
    pub fn string_c(self, text: &CStr) -> Object {
        Object(unsafe {
            entry!(self.0, NEW_STRING_UTF, fn(Table, *const c_char) -> Raw)(self.0, text.as_ptr())
        })
    }

    /// A Java string of `text`, up to the first NUL if it has one.
    pub fn string(self, mut text: Vec<u8>) -> Object {
        text.push(0);
        match CStr::from_bytes_until_nul(&text) {
            Ok(text) => self.string_c(text),
            Err(_) => Object::NULL,
        }
    }

    /// The bytes of a Java string; `None` for null.
    pub fn bytes(self, s: &Str) -> Option<Vec<u8>> {
        unsafe { self.bytes_of(s.0) }
    }

    /// # Safety
    /// `js` must be null or a string the JVM gave during this call.
    unsafe fn bytes_of(self, js: Raw) -> Option<Vec<u8>> {
        if js.is_null() {
            return None;
        }
        unsafe {
            let get = entry!(self.0, GET_STRING_UTF_CHARS, fn(Table, Raw, *mut Jboolean) -> *const c_char);
            let c = get(self.0, js, null_mut());
            if c.is_null() {
                return None;
            }
            let ret = CStr::from_ptr(c).to_bytes().to_vec();
            entry!(self.0, RELEASE_STRING_UTF_CHARS, fn(Table, Raw, *const c_char))(self.0, js, c);
            Some(ret)
        }
    }

    /// The strings of an array, `None` for each that is null. Nothing
    /// for a null array.
    pub fn strings(self, array: &StrArray) -> Vec<Option<Vec<u8>>> {
        if array.0.is_null() {
            return Vec::new();
        }
        unsafe {
            let n = entry!(self.0, GET_ARRAY_LENGTH, fn(Table, Raw) -> Jint)(self.0, array.0);
            let element = entry!(self.0, GET_OBJECT_ARRAY_ELEMENT, fn(Table, Raw, Jint) -> Raw);
            let delete = entry!(self.0, DELETE_LOCAL_REF, fn(Table, Raw));
            let mut ret = Vec::with_capacity(n.max(0) as usize);
            for i in 0..n {
                let js = element(self.0, array.0, i);
                ret.push(self.bytes_of(js));
                if !js.is_null() {
                    delete(self.0, js);
                }
            }
            ret
        }
    }

    /// A Java `int[]` of `values`; null if the JVM has no room.
    pub fn int_array(self, values: &[i32]) -> Object {
        let n = values.len() as Jint;
        unsafe {
            let ret = entry!(self.0, NEW_INT_ARRAY, fn(Table, Jint) -> Raw)(self.0, n);
            if !ret.is_null() {
                let set = entry!(self.0, SET_INT_ARRAY_REGION, fn(Table, Raw, Jint, Jint, *const i32));
                set(self.0, ret, 0, n, values.as_ptr());
            }
            Object(ret)
        }
    }

    /// A Java `float[]`, likewise.
    pub fn float_array(self, values: &[f32]) -> Object {
        let n = values.len() as Jint;
        unsafe {
            let ret = entry!(self.0, NEW_FLOAT_ARRAY, fn(Table, Jint) -> Raw)(self.0, n);
            if !ret.is_null() {
                let set = entry!(self.0, SET_FLOAT_ARRAY_REGION, fn(Table, Raw, Jint, Jint, *const f32));
                set(self.0, ret, 0, n, values.as_ptr());
            }
            Object(ret)
        }
    }
}

/// A native method for `load`: its Java name, its JNI signature and the
/// function.
#[repr(C)]
pub struct Method {
    name: *const c_char,
    signature: *const c_char,
    function: *mut c_void,
}

impl Method {
    pub fn new(name: &'static CStr, signature: &'static CStr, function: *mut c_void) -> Method {
        Method { name: name.as_ptr(), signature: signature.as_ptr(), function }
    }
}

/// What `JNI_OnLoad` has to do: gives the class called `class` its
/// native methods, and returns what `JNI_OnLoad` is to return.
///
/// # Safety
/// `vm` must be the `JavaVM *` that `JNI_OnLoad` was called with. Each
/// method's function must be an `extern "C" fn` taking an `Env`, a
/// `Class` and then what its signature says (`Str` for a string,
/// `StrArray` for an array of them, the `J` types for numbers), and
/// returning what it says (`Object` for anything that is not a number).
/// Whatever those functions need of their callers beyond that (see
/// `frontend::Handle`), the Java class must keep to.
pub unsafe fn load(vm: *mut c_void, class: &CStr, methods: &[Method]) -> Jint {
    let vm = vm as Table;
    let mut env: Table = null_mut();
    // SAFETY: the tables are the JVM's, and the functions are called as
    // JNI declares them.
    unsafe {
        let get_env = entry!(vm, GET_ENV, fn(Table, *mut Table, Jint) -> Jint);
        if get_env(vm, &mut env, JNI_VERSION_1_6) != 0 {
            return JNI_ERR;
        }
        let find_class = entry!(env, FIND_CLASS, fn(Table, *const c_char) -> Raw);
        let iae = find_class(env, c"java/lang/IllegalArgumentException".as_ptr());
        if iae.is_null() {
            return JNI_ERR;
        }
        let global = entry!(env, NEW_GLOBAL_REF, fn(Table, Raw) -> Raw)(env, iae);
        ILLEGAL_ARGUMENT.store(global, Ordering::Relaxed);
        let class = find_class(env, class.as_ptr());
        if class.is_null() {
            return JNI_ERR;
        }
        let register = entry!(env, REGISTER_NATIVES, fn(Table, Raw, *const Method, Jint) -> Jint);
        if register(env, class, methods.as_ptr(), methods.len() as Jint) != 0 {
            return JNI_ERR;
        }
    }
    JNI_VERSION_1_6
}
