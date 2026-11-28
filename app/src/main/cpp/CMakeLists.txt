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

set(P ${CMAKE_CURRENT_SOURCE_DIR}/puzzles)

set(CORE_SOURCES
  ${P}/combi.c ${P}/divvy.c ${P}/draw-poly.c ${P}/drawing.c ${P}/dsf.c
  ${P}/findloop.c ${P}/grid.c ${P}/latin.c ${P}/laydomino.c ${P}/loopgen.c
  ${P}/malloc.c ${P}/matching.c ${P}/midend.c ${P}/misc.c ${P}/penrose.c
  ${P}/penrose-legacy.c ${P}/random.c ${P}/sort.c ${P}/tdq.c ${P}/tree234.c
  ${P}/version.c ${P}/hat.c ${P}/spectre.c ${P}/list.c
  ${CMAKE_CURRENT_SOURCE_DIR}/frontend/pfe.c)

set(PUZZLE_SOURCES)
set(GAMES_HEADER_CONTENT "")
foreach(name ${PUZZLE_NAMES})
  list(APPEND PUZZLE_SOURCES ${P}/${name}.c)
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
  STYLUS_BASED NO_PRINTING VIVID_COLOURS)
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
