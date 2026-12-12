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
│ Rust (app/src/main/rust)                                     │
│   src/jni.rs        JNI entry points (safe functions)        │
│   src/jvm.rs        the calls into the JVM (all the unsafe)  │
│   src/frontend.rs   drawing command buffer + culling         │
│   src/generator.rs  generator executable                     │
│   src/midend.rs, src/puzzles/, ...  the puzzle collection    │
│ C (app/src/main/cpp/puzzles)                                 │
│   the original collection: the reference the Rust is tested  │
│   against, not built into the app (see RUST_PORT.md)         │
└──────────────────────────────────────────────────────────────┘
```

That was the decision the app started from. Since then the engines, and after them the front end
under the JNI, have been moved to Rust one module at a time, each port checked against the C it
replaces for identical behaviour. [RUST_PORT.md](RUST_PORT.md) describes how. No C is built into
the app now.

## Inside the engine: where the unsafe code is

The Rust began as a port of C, one module at a time, and kept C's shapes while there was C on the
other side of them. Now that the app is Rust throughout, its layers meet through ordinary Rust
types:

- `jvm.rs` is the only place that calls into the JVM. The native methods in `jni.rs` are safe
  functions over types that only the JVM can fill in.
- `frontend::Game` owns one game. It holds a `midend::Play`, which owns the mid-end and the front
  end (`Frontend`) the mid-end draws into. `midend::Fresh` is a mid-end that has no game yet, so
  nothing that needs a game can be asked of one that has none.
- The mid-end and the puzzles reach the front end through the trait `drawing::Host`. `Frontend`
  implements it for the app. In the tests, `chost.rs` implements it over the C interface of
  `puzzles.h`, so that the tests' own C front end can play the Rust puzzles on the Rust mid-end
  and be compared with the original.

The mid-end's inside and the puzzles' tables of functions are still in C's shape, with raw
pointers, because the comparison tests drive them through the original's interface. Their C names
are exported in the test build only: the app's library exports `JNI_OnLoad`, the generator's
`main` and the puzzles' tables, and nothing else.

## Drawing: a command buffer, not callbacks

The puzzles draw through a small API (rectangles, lines, polygons, circles, text, clipping and
"blitters"). The previous port called from C into Java once per primitive. A large board can issue
tens of thousands of primitives per redraw, and each JNI call costs far more than the drawing it
asks for.

Here, the front end (`frontend.rs`) records primitives into one `int32` array. Kotlin fetches the array with a single
call (`takeDraw`) and `DrawReplayer` plays it onto a bitmap.

### Viewport culling

`PuzzleView` lays the puzzle out at *fit size x zoom* but keeps a bitmap only the size of the view.
It tells the native side which rectangle of the puzzle is visible, and the front end drops any primitive
that falls completely outside it before it is ever recorded. A clip rectangle that is off screen
discards everything drawn inside it.

Measured on a desktop build, with the board laid out about 6000 pixels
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

## Screen readers

The board is one custom view, so on its own it is a blank to TalkBack. What a screen reader is told
comes from the engine: a puzzle may have a `describe` function (`describe.rs`, and the foot of the
puzzle's own file), which lists the things on its board for the position in play. Each has a
rectangle in the puzzle's pixels, the words to read (contents first, then notes, clue, state and
error), its row and column if the board is a grid, and the moves it offers beyond a touch, each a
name and the input events that carry it out ("Enter 4" is a click off the board, a click on the
square and the key). It goes to the app as text, like the presets and keys, clipped to what is on
the screen so that a huge board costs no more than a small one.

`BoardAccessibility` (an `ExploreByTouchHelper`) makes a virtual node of each thing and knows nothing
about any one puzzle. A double tap is a touch on the thing and a double tap and hold is a long
press, sent exactly as a finger's would be; the named moves are custom actions. A grid is marked up
as a table, so TalkBack gives rows and columns itself. `PuzzleView` takes the board afresh a moment
after anything is drawn or moved, only while an accessibility service is running, and announces
what changed: the words of up to three things, or a count. The status line is a live region. All
forty puzzles have a `describe`; a puzzle without one would be a single node that reads its name
and status and offers "Read board", the engine's text form.

What a thing is depends on the puzzle. Most are the squares of a grid, with clues round the edge
as headings. Loopy has a thing for each face, with a move for each of its sides, named by where
the side lies; Bridges one for each island and Map one for each region; Untangle one for each
point, which can be moved a step or in among the points it is joined to; Guess the pegs of each
row and the result beside it. Where a move has an outcome that sight would give (where the ball
stops in Inertia), the name of the move says it. A move is offered only where the puzzle would
take it.

One test in `frontend.rs` plays every puzzle that describes its board through its own named moves
and checks that each does what its name says. `AccessibilityTest` reads the real accessibility tree
on the emulator. How it sounds has to be judged by a person with TalkBack on.

## State and persistence

- `GameSession` holds the open puzzle for the life of the activity. The activity handles
  configuration changes itself, so rotation never rebuilds the native game.
- The game in progress is saved (in the collection's own text format) when the app is paused, when
  leaving a puzzle and after generating. One save per puzzle.
- Per-puzzle preferences use the collection's own preferences format.
- App settings, favourites and saved custom types are in SharedPreferences.

## Memory

The app holds few large things, and each has a bound. The board's picture is one bitmap the size
of the view, however far the board is zoomed. The chooser's pictures sit in a cache counted in
bytes (an eighth of the heap, 48 MB at most), since on a tablet one picture is several megabytes.
When the app leaves the screen (`onTrimMemory` at `TRIM_MEMORY_UI_HIDDEN` or above) the chooser's
pictures and the minimap's are let go and drawn again on return; the board's picture is kept, so
the app comes back exactly as it was left. Engines are native memory and are closed as soon as
their screen is.

## Testing

- `cargo test --features c-reference` in `app/src/main/rust` plays every puzzle side by side with
  its C original and requires identical output.
- The same run puts every puzzle through the app's front end (the tests in `src/frontend.rs`): it
  generates a game, checks the draw buffer parses, throws random input at it and round-trips a save.
- `EngineTest` runs on a device: generator process, JNI bridge and thumbnails for every puzzle.
- `ScreenshotTest` drives the real app on an emulator and saves screenshots, which CI uploads.

## Updating the puzzles from upstream

1. Copy the `.c` and `.h` files from `app/src/main/jni/` of Chris Boyle's repository over
   `app/src/main/cpp/puzzles/` (skip `android.c`, `android.h` and the other platforms' front ends).
2. Re-apply the fixes listed in [NOTICE.md](../NOTICE.md) if they are not upstream yet.
3. If a puzzle gained or lost a colour, bring its list in `app/src/main/assets/palette_roles.json`
   into line (see "Colour themes" below), and its entry in `PuzzleCatalog.kt` if its name or
   controls changed.
4. If a puzzle was added, port it (see [RUST_PORT.md](RUST_PORT.md)) and add it to the list in
   `app/src/main/rust/src/list.rs`.
5. Run the tests.

## Colour themes

Every puzzle numbers its own colours, and asks for them as fractions of a background it is given.
The app does not use those as they come. A theme is twenty-one base colours (`BasePalette`:
background, lines and text, grid, selection, cursor, the user's entries, pencil marks, mistakes,
done, dark and light squares, and ten colours for things told apart by colour), and
`app/src/main/assets/palette_roles.json` says for each puzzle which of them each of its colours
is: a base colour, a bevel worked out from the background (`HI`, `LO`), a fixed colour, or a mix
of two (`BG~INK:25` is a quarter of the way from the background to the ink). `L|D` gives one
answer for a light background and another for a dark one. `OUT` is what lies beyond the playing
surface (black in a dark theme, whose own background is a dark grey so that the two differ; the
background darkened in a light one), and `@3:50` is the list's colour 3 half seen through over it:
a wrapping Net's rows shown again past its edges are drawn so. `Themes.apply` does the sum.

The themes the app comes with are in `app/src/main/assets/palettes.json`, a light and a dark form
of each. "Material You" takes the structural colours from the app's own colour scheme, and
"Custom" is a palette the user edits in Settings, with a puzzle drawn in it as a sample.

### The app's look

The original draws raised tiles and sunken borders as bevels, and every plain line a pixel wide.
The app asks the engine for its own look instead (`ffi::APP_LOOK`, sent by the front end to every
game it makes, so the chooser's pictures and the minimap have it too). The mid-end takes the event
and tells the drawing, and then:

- a plain line is as wide as the tile size divided by 16, never under a pixel, with round ends. This
  is done in one place (`drawing::draw_line`). A few puzzles draw a square's lines so that a heavier
  one would be cut off when the square next to it is drawn again; they are named in the mid-end's
  `PLAIN_LINES` and keep the pixel.
- a puzzle that draws bevels asks `Drawing::modern()` and draws `Drawing::tile` (a flat tile with
  round corners, standing on a thin edge) or `Drawing::frame` (a rounded outline) in their place.

Without the event nothing differs from the original, which is what the comparison tests play.
`PUZZLES_PREVIEW_LOOK=1` gives the preview tool below the look, and `PUZZLES_PREVIEW_INCR=1` has it
also write each puzzle's picture as built up move by move (`<name>.incr.txt`), to be compared with
the picture drawn in one go: a difference is a move leaving something behind on the screen.

`tools/preview.py` draws every puzzle in any of these themes on a desktop, from the same two
files, so a change to them can be looked at without a device:

```
cd app/src/main/rust
PUZZLES_PREVIEW_DIR=/tmp/preview cargo test --features c-reference write_previews -- --ignored
cd ../../../..
tools/preview.py /tmp/preview --theme dark --sheet /tmp/preview/dark.png
```
