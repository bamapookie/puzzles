# Native build for the puzzle engines and the app's front-end layer.
#
# On Android (built by Gradle) this produces:
#   libpuzzles.so     - the puzzle engines plus the JNI bridge
#   libpuzzlesgen.so  - a small executable that generates a new game in a
#                       separate, killable process (named like a library so
#                       that it is packaged and extracted with the APK)
#
# On a desktop host it builds `puzzles-hosttest`, a harness that exercises
# every puzzle (generation, drawing, input, save/load) without Android.
cmake_minimum_required(VERSION 3.18)
project(puzzles C)

set(CMAKE_C_STANDARD 99)
set(CMAKE_C_STANDARD_REQUIRED ON)

set(PUZZLE_NAMES
  blackbox bridges cube dominosa fifteen filling flip flood galaxies guess
  inertia keen lightup loopy magnets map mines mosaic net netslide palisade
  pattern pearl pegs range rect samegame signpost singles sixteen slant solo
  tents towers tracks twiddle undead unequal unruly untangle)

# Parts of the collection that have been ported to Rust and are built from
# ../rust instead (see docs/RUST_PORT.md). Their C files stay in puzzles/ as
# the reference the Rust tests compare against, but are not compiled here.
set(RUST_PUZZLES fifteen sixteen twiddle flip flood pegs blackbox guess samegame cube netslide mosaic inertia untangle range dominosa mines net palisade unruly singles towers unequal keen filling pattern slant lightup signpost magnets tents undead rect tracks pearl bridges galaxies map loopy solo)

set(P ${CMAKE_CURRENT_SOURCE_DIR}/puzzles)

set(CORE_SOURCES
  ${P}/combi.c ${P}/divvy.c ${P}/draw-poly.c ${P}/drawing.c ${P}/dsf.c
  ${P}/findloop.c ${P}/grid.c ${P}/latin.c ${P}/laydomino.c ${P}/loopgen.c
  ${P}/malloc.c ${P}/matching.c ${P}/midend.c ${P}/misc.c ${P}/penrose.c
  ${P}/penrose-legacy.c ${P}/sort.c ${P}/tdq.c ${P}/tree234.c
  ${P}/version.c ${P}/hat.c ${P}/spectre.c ${P}/list.c
  ${CMAKE_CURRENT_SOURCE_DIR}/frontend/pfe.c)

set(PUZZLE_SOURCES)
set(GAMES_HEADER_CONTENT "")
foreach(name ${PUZZLE_NAMES})
  if(NOT name IN_LIST RUST_PUZZLES)
    list(APPEND PUZZLE_SOURCES ${P}/${name}.c)
  endif()
  string(APPEND GAMES_HEADER_CONTENT "GAME(${name})\n")
endforeach()

set(GENERATED_INCLUDE_DIR ${CMAKE_CURRENT_BINARY_DIR}/include)
file(MAKE_DIRECTORY ${GENERATED_INCLUDE_DIR})
file(WRITE ${GENERATED_INCLUDE_DIR}/generated-games.h.pre "${GAMES_HEADER_CONTENT}")
configure_file(${GENERATED_INCLUDE_DIR}/generated-games.h.pre
  ${GENERATED_INCLUDE_DIR}/generated-games.h COPYONLY)

include(CheckIncludeFile)
check_include_file(tgmath.h HAVE_TGMATH_H)

add_library(puzzles_core STATIC ${CORE_SOURCES} ${PUZZLE_SOURCES})
target_include_directories(puzzles_core PUBLIC ${P} ${GENERATED_INCLUDE_DIR}
  ${CMAKE_CURRENT_SOURCE_DIR}/frontend)
# ANDROID enables Chris Boyle's touch-friendly additions to the backends,
# which we want on every platform this code is built for.
target_compile_definitions(puzzles_core PUBLIC ANDROID COMBINED SMALL_SCREEN
  STYLUS_BASED NO_PRINTING VIVID_COLOURS HAVE_STDINT_H=1)
if(NOT HAVE_TGMATH_H)
  target_compile_definitions(puzzles_core PUBLIC NO_TGMATH_H)
endif()
set_target_properties(puzzles_core PROPERTIES POSITION_INDEPENDENT_CODE ON)
target_compile_options(puzzles_core PRIVATE -fmacro-prefix-map=${P}=/puzzles
  -Wno-unused-parameter)
find_library(MATH_LIB m)
if(MATH_LIB)
  target_link_libraries(puzzles_core PUBLIC ${MATH_LIB})
endif()

# The Rust part: a static library built by Cargo for the same target. It
# and puzzles_core call each other, which CMake allows between static
# libraries.
#
# Rust's runtime support library carries its own copies of the maths
# functions whose results IEEE 754 fixes exactly (sqrt, floor, fmod and
# the like), and the linker may pick those over the system's for the C
# code as well. That cannot change any result. Functions that are allowed
# to differ between implementations (sin, pow, ...) always come from the
# system.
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
set_target_properties(puzzles_rs PROPERTIES
  IMPORTED_LOCATION ${RUST_LIB}
  INTERFACE_LINK_LIBRARIES puzzles_core)
add_dependencies(puzzles_rs puzzles_rs_build)
target_link_libraries(puzzles_core PUBLIC puzzles_rs)

if(ANDROID)
  add_library(puzzles SHARED frontend/jni_bridge.c)
  target_link_libraries(puzzles puzzles_core log)

  # Only executables with library-like file names get packaged and
  # extracted on device.
  add_executable(libpuzzlesgen.so frontend/gen_main.c)
  target_link_libraries(libpuzzlesgen.so puzzles_core)
else()
  enable_testing()
  add_executable(puzzles-hosttest ${CMAKE_CURRENT_SOURCE_DIR}/../../test/native/hosttest.c)
  target_link_libraries(puzzles-hosttest puzzles_core)
  add_executable(puzzlesgen frontend/gen_main.c)
  target_link_libraries(puzzlesgen puzzles_core)
  add_test(NAME hosttest COMMAND puzzles-hosttest)
endif()
