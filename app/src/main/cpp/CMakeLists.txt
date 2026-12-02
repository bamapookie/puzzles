# Native build for the puzzle collection and the app's front end.
#
# All of it is Rust (../rust, see docs/RUST_PORT.md), built by Cargo into
# one static library. What CMake adds is the linking, with the toolchain
# Gradle hands it. On Android this produces:
#   libpuzzles.so     - the puzzles, the front end and the JNI bridge
#   libpuzzlesgen.so  - a small executable that generates a new game in a
#                       separate, killable process (named like a library so
#                       that it is packaged and extracted with the APK)
#
# On a desktop host it builds the generator alone, as `puzzlesgen`.
#
# The C files in puzzles/ are the original collection, kept as the
# reference the Rust is tested against (`cargo test --features
# c-reference`). None of them is compiled here.
cmake_minimum_required(VERSION 3.18)
project(puzzles C)

# The Rust library carries its own copies of the maths functions whose
# results IEEE 754 fixes exactly (sqrt, floor, fmod and the like), and the
# linker may pick those over the system's. That cannot change any result.
# Functions that are allowed to differ between implementations (sin, pow,
# ...) always come from the system.
find_program(CARGO cargo REQUIRED)
set(RUST_DIR ${CMAKE_CURRENT_SOURCE_DIR}/../rust)
set(RUST_TARGET_DIR ${CMAKE_CURRENT_BINARY_DIR}/rust)
set(RUST_TARGET_ARGS)
set(RUST_OUT_DIR ${RUST_TARGET_DIR}/release)
if(ANDROID)
  if(ANDROID_ABI STREQUAL "arm64-v8a")
    set(RUST_TARGET aarch64-linux-android)
  elseif(ANDROID_ABI STREQUAL "armeabi-v7a")
    set(RUST_TARGET armv7-linux-androideabi)
  elseif(ANDROID_ABI STREQUAL "x86")
    set(RUST_TARGET i686-linux-android)
  elseif(ANDROID_ABI STREQUAL "x86_64")
    set(RUST_TARGET x86_64-linux-android)
  else()
    message(FATAL_ERROR "No Rust target known for Android ABI ${ANDROID_ABI}")
  endif()
  set(RUST_TARGET_ARGS --target ${RUST_TARGET})
  set(RUST_OUT_DIR ${RUST_TARGET_DIR}/${RUST_TARGET}/release)
endif()
set(RUST_LIB ${RUST_OUT_DIR}/libpuzzles_rs.a)
file(GLOB_RECURSE RUST_SOURCES CONFIGURE_DEPENDS ${RUST_DIR}/src/*.rs)
add_custom_command(
  OUTPUT ${RUST_LIB}
  COMMAND ${CARGO} build --release --locked
    --manifest-path ${RUST_DIR}/Cargo.toml
    --target-dir ${RUST_TARGET_DIR} ${RUST_TARGET_ARGS}
  DEPENDS ${RUST_SOURCES} ${RUST_DIR}/Cargo.toml ${RUST_DIR}/Cargo.lock
  WORKING_DIRECTORY ${RUST_DIR}
  COMMENT "Building the Rust puzzle code"
  VERBATIM)
add_custom_target(puzzles_rs_build DEPENDS ${RUST_LIB})
add_library(puzzles_rs STATIC IMPORTED GLOBAL)
set_target_properties(puzzles_rs PROPERTIES IMPORTED_LOCATION ${RUST_LIB})
add_dependencies(puzzles_rs puzzles_rs_build)
find_library(MATH_LIB m)
if(MATH_LIB)
  target_link_libraries(puzzles_rs INTERFACE ${MATH_LIB})
endif()

# CMake links what it has compiled, and there is nothing to compile: each
# target is given a source file with nothing in it, and gets all it is
# made of from the Rust library.
set(NOTHING ${CMAKE_CURRENT_BINARY_DIR}/nothing.c)
if(NOT EXISTS ${NOTHING})
  file(WRITE ${NOTHING} "typedef int nothing_to_compile;\n")
endif()

# The JVM looks for JNI_OnLoad when the app loads the library; asking the
# linker for it brings the rest in. The generator starts at
# puzzlesgen_main, under the name the C runtime calls.
set(BRIDGE_LINK_OPTIONS LINKER:-u,JNI_OnLoad)
set(GENERATOR_LINK_OPTIONS LINKER:-u,puzzlesgen_main LINKER:--defsym=main=puzzlesgen_main)

# Devices with 16 KB memory pages load only what is laid out for them. NDK
# r28 and later do this without being asked; earlier ones need telling.
set(PAGE_LINK_OPTIONS LINKER:-z,max-page-size=16384 LINKER:-z,common-page-size=16384)

if(ANDROID)
  add_library(puzzles SHARED ${NOTHING})
  target_link_options(puzzles PRIVATE ${BRIDGE_LINK_OPTIONS} ${PAGE_LINK_OPTIONS})
  target_link_libraries(puzzles PRIVATE puzzles_rs log)

  # Only executables with library-like file names get packaged and
  # extracted on device.
  add_executable(libpuzzlesgen.so ${NOTHING})
  target_link_options(libpuzzlesgen.so PRIVATE ${GENERATOR_LINK_OPTIONS} ${PAGE_LINK_OPTIONS})
  target_link_libraries(libpuzzlesgen.so PRIVATE puzzles_rs log)
else()
  enable_testing()
  add_executable(puzzlesgen ${NOTHING})
  target_link_options(puzzlesgen PRIVATE ${GENERATOR_LINK_OPTIONS})
  target_link_libraries(puzzlesgen PRIVATE puzzles_rs)
  add_test(NAME generator COMMAND puzzlesgen net 5x5w\#cmake)
  set_tests_properties(generator PROPERTIES PASS_REGULAR_EXPRESSION "SAVEFILE:41:Simon Tatham's Portable Puzzle Collection")
endif()
