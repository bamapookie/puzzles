# Architecture

## The main decision: keep the C puzzle engines

The 40 puzzles are about 100,000 lines of carefully tuned C: generators that guarantee unique
solutions, solvers, and game logic. Rewriting them would risk the one thing that must not change,
which is how the puzzles play. So the app is in two parts:

```
┌──────────────────────────────────────────────────────────────┐
│ Kotlin / Jetpack Compose (app/src/main/kotlin)               │
│   ui/chooser   puzzle list with live thumbnails              │
│   ui/game      game screen, PuzzleView, control bar, dialogs │
│   ui/settings, ui/help, ui/about                             │
│   data         settings, saved games                         │
│   engine       GameEngine, Generator (thin wrappers)         │
├────────────────────── JNI (flat, handle based) ──────────────┤
│ C (app/src/main/cpp)                                         │
│   frontend/pfe.c         drawing command buffer + culling    │
│   frontend/jni_bridge.c  JNI entry points                    │
│   frontend/gen_main.c    generator executable                │
│   puzzles/               the puzzle collection (vendored)    │
│ Rust (app/src/main/rust)                                     │
│   puzzles ported so far; same C interface as the files       │
│   they replace (see RUST_PORT.md)                            │
└──────────────────────────────────────────────────────────────┘
```

The engines are now being moved to Rust one at a time, each port checked against the C it replaces
for identical behaviour. [RUST_PORT.md](RUST_PORT.md) describes how.

## Drawing: a command buffer, not callbacks

The puzzles draw through a small API (rectangles, lines, polygons, circles, text, clipping and
"blitters"). The previous port called from C into Java once per primitive. A large board can issue
tens of thousands of primitives per redraw, and each JNI call costs far more than the drawing it
asks for.

Here, `pfe.c` records primitives into one `int32` array. Kotlin fetches the array with a single
call (`takeDraw`) and `DrawReplayer` plays it onto a bitmap.

### Viewport culling

`PuzzleView` lays the puzzle out at *fit size x zoom* but keeps a bitmap only the size of the view.
It tells the native side which rectangle of the puzzle is visible, and `pfe.c` drops any primitive
that falls completely outside it before it is ever recorded. A clip rectangle that is off screen
discards everything drawn inside it.

Measured on a desktop build (`puzzles-hosttest --big`), with the board laid out about 6000 pixels
square and a phone-sized viewport:

| Puzzle | Full redraw | Visible part only |
| --- | --- | --- |
| Mines 60x60 | 122,000 words | 8,400 words |
| Net 40x40 | 129,000 words | 8,200 words |
| Loopy 30x30 | 23,000 words | 1,700 words |

Panning or zooming asks the puzzle for a full redraw of the new viewport, which costs well under a
millisecond of native time.

## Generating games out of process

Generators cannot be interrupted and some take a long time on big or hard settings. `Generator.kt`
runs `libpuzzlesgen.so` (really an executable; the name makes Android package and extract it) and
reads a complete saved game from its output. Cancelling kills the process. The app then loads the
save, which also carries the solution so that Solve is instant.

One exception: Mines generates its grid on the first tap (so the first tap is always safe), which
still happens in-process.

## Events instead of callbacks

Nothing in the native layer calls into the JVM. Things the UI needs to know (timer wanted, undo
state changed, status text changed, puzzle completed) are collected as bit flags and fetched with
`takeEvents()` after each call that can cause them.

## Touch

`PuzzleView` maps touches to the three "mouse buttons" the puzzles expect:

- tap: primary button press and release
- long press: secondary button (then drag, if the finger moves)
- drag: primary button drag
- two fingers: pan and pinch-zoom, never sent to the puzzle

The Primary/Secondary switch in the control bar swaps which button a plain tap sends, for puzzles
where the secondary action is the common one. The choice is remembered per puzzle.

## State and persistence

- `GameSession` holds the open puzzle for the life of the activity. The activity handles
  configuration changes itself, so rotation never rebuilds the native game.
- The game in progress is saved (in the collection's own text format) when the app is paused, when
  leaving a puzzle and after generating. One save per puzzle.
- Per-puzzle preferences use the collection's own preferences format.
- App settings, favourites and saved custom types are in SharedPreferences.

## Testing

- `app/src/test/native/hosttest.c` runs on a desktop under AddressSanitizer: for every puzzle it
  generates a game, checks the draw buffer parses, throws random input at it and round-trips a save.
- `cargo test --features c-reference` in `app/src/main/rust` plays every ported puzzle side by side
  with its C original and requires identical output.
- `EngineTest` runs on a device: generator process, JNI bridge and thumbnails for every puzzle.
- `ScreenshotTest` drives the real app on an emulator and saves screenshots, which CI uploads.

## Updating the puzzles from upstream

1. Copy the `.c` and `.h` files from `app/src/main/jni/` of Chris Boyle's repository over
   `app/src/main/cpp/puzzles/` (skip `android.c`, `android.h` and the other platforms' front ends).
2. Re-apply the fixes listed in [NOTICE.md](../NOTICE.md) if they are not upstream yet.
3. Run `tools/gen_catalog.py` to refresh names, descriptions and colours.
4. If a puzzle was added, add it to `PUZZLE_NAMES` in `app/src/main/cpp/CMakeLists.txt`.
5. Run the host tests.
