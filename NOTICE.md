# Credits and origins

This app exists because of two projects. Both are MIT licensed, and so is this one.

## Simon Tatham's Portable Puzzle Collection

- Home page: <https://www.chiark.greenend.org.uk/~sgtatham/puzzles/>
- Source: <https://git.tartarus.org/?p=simon/puzzles.git>
- Copyright (c) 2004-2024 Simon Tatham, with portions copyright Richard Boulton, James Harvey,
  Mike Pinna, Jonas Kölker, Dariusz Olszewski, Michael Schierl, Lambros Lambrou, Bernd Schmidt,
  Steffen Bauer, Lennard Sprong, Rogier Goossens, Michael Quevillon, Asher Gordon, Didi Kohen,
  Ben Harris, Chris Boyle and Phil Tunstall.

The puzzles, their generators and solvers, the mid-end that manages games, and the manual are all
from this collection.

## Chris Boyle's Android port

- Source: <https://github.com/chrisboyle/sgtpuzzles>
- Google Play: <https://play.google.com/store/apps/details?id=name.boyle.chris.sgtpuzzles>

This app is an improvement on that port and takes the following from it (at commit
`d1e10eb57dd80af4999e698a9ab31f546e9a0b9d`, 21 October 2025):

| What | Where it lives here |
| --- | --- |
| The puzzle engine sources, which are upstream's plus Chris Boyle's Android changes (on-screen key lists, cursor handling, small-screen tweaks) | `app/src/main/cpp/puzzles/` |
| The Android edition of the manual | `app/src/main/assets/help/` |
| Example saved games, used to draw the chooser pictures | `app/src/main/assets/icons/` |
| Puzzle descriptions and control hints | `app/src/main/kotlin/.../catalog/PuzzleCatalog.kt` |
| A few of his night-mode colours (Signpost's) | `app/src/main/assets/palette_roles.json` |

None of the additional graphics from the Google Play version of that port, which are not covered
by its licence, are used.

## Changes made here to the vendored puzzle sources

The files in `app/src/main/cpp/puzzles/` are kept as close to Chris Boyle's as possible so that
future upstream changes are easy to merge. The only edits are bug fixes found by this project's
tests (with the ones left as they are, and how to reproduce each, in
[docs/UPSTREAM_BUGS.md](docs/UPSTREAM_BUGS.md)):

- `filling.c`: a drag that left the grid could move the cursor off the board and read out of bounds. The label for the secondary select key was looked up in a selection that might not exist. And the greatest digit a description may hold rose with the size of the grid past 9, into punctuation, and on some platforms overflowed so that every digit was refused; it now stops at 9. Solve on a description with two 1s given side by side stopped the program with a failed assertion.
- `pattern.c`: Solve took a white square given in the description for one not known, so a puzzle that needed it was reported as one the solver cannot complete.
- `slant.c`: the solver filled a square in even where that closed a loop or the square already held the other line, because the two checks only stopped it in a diagnostic build. Solve could then show a "solution" with a loop in it for clues that cannot be met; it now says the puzzle is not self-consistent.
- `signpost.c`: the text format of a board looped over the height where it meant the width, writing past its buffer on a board taller than wide and losing columns on one wider than tall. And hiding the keyboard cursor in the middle of a drag made with it left the drag going, so that the next touch failed an assertion.
- `rect.c`: hiding the keyboard cursor in the middle of a rectangle drawn with it left the rectangle going, so that the next press of Enter or Backspace failed an assertion. And a grid one square wide or high with an expansion factor stopped the program in the generator ("allocation too large"); a side of 1 is now left as it is.
- `magnets.c`: width and height are limited to 122, the most for which every number round the edge has a character in the description; larger sizes were accepted and then made descriptions the game refused.
- `tracks.c`: a drag that began outside the grid could read out of bounds. Squares drawn under six pixels across divided by zero when the board was clicked. A button let go over the grid with no press on it read a position that was never set. And the text format wrote clues of 72 and over as bytes that are not characters; they are question marks now.
- `pearl.c`: a drag that crossed its own path, or went through every square and back to its start, wrote past the end of its list of squares. The list is two longer now and a drag stops when it is full.
- `guess.c`: deleting a peg with the cursor on the submit position read and wrote one past the end of the row. Dragging a peg out of a complete row while the cursor was on the submit position, then pressing select, aborted the program; the cursor now leaves the submit position.
- `mosaic.c`: a generated game with more than 26 hidden squares in a row got an invalid description; such runs are now split. A solution move longer than the board (possible only in an edited save file) made the program loop for ever.
- `untangle.c`: the build did not define `HAVE_STDINT_H`, so the crossing test used the file's fallback 64-bit arithmetic, which assumes a 32-bit `long` and gave wrong answers on graphs of about a hundred points and more. The build now defines it, so the test uses `int64_t`. Separately, two edges lying along the same line but apart could be judged as crossing when their points had different denominators (for example a snapped point and one placed by Solve); the comparison now allows for that.
- `range.c`: asking for a hint with every square black read and wrote one element past the end of two arrays.
- `dominosa.c`: a description written by hand in which the highest-numbered dominoes cannot be placed anywhere stopped the program with a failed assertion once the solver reached its forcing-chain step; the check for unknown key codes used `isdigit` on values outside its range; and the cursor-hiding code read the previous state before checking that there was one.
- `net.c`: on a wrapping grid two squares across, a tile can be joined to the same neighbour on both sides. The loop finder was then given that neighbour twice and never returned, which froze the game as soon as two such tiles were turned to face each other. The generator looks for loops as if every grid wrapped, so making a board two squares wide or high could hang the same way, wrapping or not (`2x3` does within a few tries). The neighbour is now given once, and the two wires are marked as the loop they are.
- `midend.c`: Restart read the current game's description with the parameters set for the next new game. If those were for a different size of grid (after choosing a new type and before starting a game, or from a save file that says so) the board was built wrongly and drawing it wrote past the end of memory sized for the game in play. Restart now uses the parameters of the game in play.
- `singles.c`: a grid 62 squares wide or tall was accepted, but there is no character for the number 62, so the generated description was invalid. The limit is now 61.
- `keen.c`: in a description, `z` is written for 25 squares in a row joined with more to follow, but it was read as 26 followed by a boundary, so a description with a block that large (only ever one written by hand, or by the game for such a one) could not be read back. It is now read as it is written.
- `grid.c`: the description of a spectres grid, as Loopy reads it from a typed game ID, crashed the program if it was empty (a pointer was freed that had never been set) and asked for all the memory there is if it was one character long. Both are refused now.
- `solo.c`: a second dimension of zero or less was not refused and overran a buffer. A Killer description was not required to give each cage a sum, and one that did not stopped the program. The solver read cages it had never worked out when the Killer level was below the hardest. And in the description of a jigsaw's blocks `z` was read as one place more than it is written for, so blocks with a long enough run could not be read back.

## Rust ports

The Rust code in `app/src/main/rust` is a translation of parts of the collection (see
[docs/RUST_PORT.md](docs/RUST_PORT.md)). It is a derivative of Simon Tatham's work and of the
contributors named in the collection's licence, and is under the same MIT licence.

## New in this project

Everything outside the directories listed above: the Kotlin and Jetpack Compose app, the drawing
command buffer and JNI bridge (`frontend.rs` and `jni.rs` in `app/src/main/rust/src/`), the tests, and the documentation.
Copyright (c) 2026 Shawn Kovalchick.
