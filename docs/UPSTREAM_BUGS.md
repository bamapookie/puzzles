# Bugs found in the original C sources

A running list of defects found in the vendored puzzle sources (`app/src/main/cpp/puzzles/`) while
porting them to Rust and testing the two against each other, kept so that they can be reported
upstream.

The sources here were taken from Chris Boyle's Android port, which follows Simon Tatham's Portable
Puzzle Collection. Each entry says where the faulty code is thought to come from:

- **Tatham**: code shared with the main collection. Report to Simon Tatham.
- **Boyle**: code inside `#ifdef ANDROID` or otherwise specific to the Android port. Report to
  Chris Boyle.

**Before reporting, check each one against the current upstream source.** None has been checked
against Simon Tatham's current tree (his repository could not be reached from where this work was
done), so some may already be fixed there, and the attribution is a best guess from reading the
code.

Status is one of:

- **Fixed here**: corrected in the vendored C and in the Rust port; also listed in `NOTICE.md`.
- **Kept**: the behaviour is reproduced by the Rust port (usually because changing it would change
  which puzzles are generated, or because it is a hang on parameters nobody would choose), and the
  case is left out of the tests.

Game IDs below are in the form the collection's own command-line tools and "Enter game ID" dialogs
accept (`params:description`), and parameter strings are what "Custom" encodes to.

## Memory safety

| # | File | From | Status | What happens | How to reproduce |
|---|------|------|--------|--------------|------------------|
| 1 | `midend.c` | Tatham | Fixed here | `midend_restart_game` builds the restarted state from the current description but with the parameters set for the *next* new game. If those are for another size of grid, the board is built wrongly and drawing it writes past the end of memory sized for the game in play. | In any puzzle whose description depends on size: start a game, choose a different size from the Type menu without starting a new game (or load a save file whose `PARAMS` and `CPARAMS` differ), then choose Restart. Run under AddressSanitizer to see the write. |
| 2 | `guess.c` | Tatham | Fixed here | Deleting a peg with the cursor on the submit position reads and writes one past the end of the row. Separately, dragging a peg out of a complete row while the cursor is on the submit position and then pressing select fails an assertion. | Fill a row so the submit marker shows, move the keyboard cursor onto the marker, press Backspace. For the second: with the cursor on the marker, drag one peg off the row with the mouse, then press Enter. |
| 3 | `range.c` | Tatham | Fixed here | Asking for a hint when every square is black reads and writes one element past the end of two arrays. | Blacken every square of a small grid, then press `h`. Run under AddressSanitizer. |
| 4 | `dominosa.c` | Tatham | Fixed here | (a) A description in which the highest-numbered dominoes cannot be placed anywhere fails an assertion once the solver reaches its forcing-chain step. (b) The check for unknown key codes calls `isdigit` on values outside `unsigned char` range. (c) The cursor-hiding code reads the previous state before checking that there is one. | (a) Load a hand-written description where no two adjacent squares hold the highest pair, and press Solve. (b) Send a key code above 255 that is not otherwise handled. (c) Seen under AddressSanitizer on the first redraw. |
| 5 | `keen.c` | Tatham | Kept in C, harmless in Rust | A division clue of 0 makes the solver index its candidate table at `-1`. Only a hand-written description can contain one. | Load `3:a_5ab_,a3s2m6d0a2` and press Solve under AddressSanitizer. |
| 6 | `filling.c` | Tatham | Fixed here | `current_key_label` reads `ui->sel[...]` when there is no selection (`ui->sel` is `NULL`). | Show the keyboard cursor on an empty square with nothing selected and ask for the label of the secondary select key (the midend does this whenever it refreshes key labels). |
| 6a | `filling.c` | Tatham | Fixed here | Solve on a description with two 1s given side by side fails `assert(s->board[i] != 1)` in `learn_critical_square`: the two make one group of size 2 holding the number 1. `validate_desc` accepts such a description. | Load `3x3:11g` and press Solve. |
| 7 | `filling.c` | Boyle | Fixed here | A drag that leaves the grid moves the cursor off the board; later cursor-relative indexing reads out of bounds. | Press on a square and drag off the edge of the grid, then press a number. |
| 8 | `tracks.c` | Boyle or Tatham (unchecked) | Fixed here | A drag that begins outside the grid reads out of bounds. | Press in the border outside the grid and drag onto it. |
| 9 | `unequal.c` | Tatham | Kept in C, harmless in Rust | `encode_params` indexes its table of difficulty letters with a difficulty that `decode_params` has set out of range (`DIFFCOUNT + 1`, for an unknown letter). | Decode the parameter string `4dz` and encode it again in full. |
| 29 | `signpost.c` | Tatham | Fixed here | `game_text_format` sizes its buffer for `w` columns but loops over `h` of them in each row (`for (x = 0; x < state->h; x++)`, twice). On a grid taller than it is wide it writes past the end of the buffer and reads numbers from beyond the row (and, in the last rows, beyond the grid); on a grid wider than tall the text is missing its right-hand columns. | Start a `2x5` game and ask for the text format (copy to clipboard in the desktop versions). |
| 30 | `signpost.c` | Boyle | Fixed here | `android_cursor_visibility` hides the keyboard cursor without ending a drag begun from the keyboard, so the next mouse press arrives with `ui->dragging` still set and fails `assert(!ui->dragging)` in `interpret_move`. | Start a link with the cursor keys and Enter, have the app hide the cursor (touch the screen outside the grid), then press on a square. |

## Wrong results

| # | File | From | Status | What happens | How to reproduce |
|---|------|------|--------|--------------|------------------|
| 10 | `mosaic.c` | Tatham | Fixed here | A generated game with more than 26 hidden squares in a row gets a description the game then refuses. Separately, a Solve move longer than the board (from an edited save file) loops for ever. | Generate large boards until one has a run of 27 or more blank squares (wide boards at low clue density do it quickly). |
| 11 | `singles.c` | Tatham | Fixed here (limit is now 61) | A grid 62 squares wide or tall is accepted, but there is no character for the number 62, so the description generated is one `validate_desc` refuses. | Ask for a `62x62` game. |
| 12 | `keen.c` | Tatham | Fixed here | In the block structure of a description, `z` is *written* for "25 joined squares in a row, more to follow" but *read* as "26 and then a boundary". A description with so long a run cannot be read back. The generator never makes one (blocks have at most six squares), so it takes a hand-made grid. | Encode a 6x6 grid that is all one block: the encoder gives `zzj`, and `6:zzj,a126` is refused with "Too much data in block structure specification". |
| 13 | `filling.c` | Tatham | Fixed here (limit is now `9`) | `validate_desc` takes the greatest digit allowed as `'0' + max(w, h, 3)` in a `char`. Above 9 that admits `:`, `;`, `<` and so on as numbers 10 and up, which nothing else in the game can enter or draw sensibly, and whose bit in the solver's masks is out of range from 32. From 80 it overflows a signed `char`, so that on such platforms every digit is refused, including those in descriptions the game has just generated. | `13x9` with a description containing `:` is accepted. On x86, ask for `80x2` and paste the generated game ID back in. |
| 14 | `filling.c` | Tatham | Kept (it decides which puzzles are generated) | In `learn_critical_square` the search for a square of the group within reach of the empty square starts at square `i` and treats arriving back at `i` as "none found". If `i` itself is the one within reach, the loop stops there at once and the empty square is passed over as out of range, so the deduction is only ever tried for squares that are out of reach of the group's first square but in reach of another. | Read the loop `do { ... if (...) break; k = s->connected[k]; } while (i != k); if (i == k) continue;`. A fix would make the solver stronger and so change the puzzles made from a given seed. |
| 14a | `filling.c` | Tatham | Kept | `solve_game` sets the error "Sorry, I couldn't find a solution" when the solver cannot finish, but returns the move as well; the midend looks at the error only when no move comes back. So the message is never shown: Solve fills in whatever could be worked out and marks the game as solved by the computer. | Load `3x3:i` (an empty grid) and press Solve: no message, and the undo chain gains a move. |
| 14b | `filling.c` | Tatham | Kept (it decides which puzzles are generated) | `make_board` starts the whole board again whenever one square in conflict has no region it may join, and a tenth of the candidate regions are passed over at random, so that happens often. The number of tries grows very fast with the size of the grid: generation takes a fraction of a second at 20x20, several seconds at 25x25 and minutes at 30x30. More a limitation than a bug, but the game accepts any size. The Rust port keeps this method up to 400 squares and, above that, only when "Original generators" is switched on in the app's settings. | Ask for `30x30`. |
| 15 | `untangle.c` | Tatham (fallback arithmetic); build setting here | Fixed here | Without `HAVE_STDINT_H` the crossing test uses fallback 64-bit arithmetic that assumes a 32-bit `long`, and gives wrong answers on graphs of about a hundred points and more where `long` is 64 bits. Separately, two edges lying along the same line but apart could be judged as crossing when their points have different denominators (a snapped point and one placed by Solve, say). | Build without `HAVE_STDINT_H` on a 64-bit platform and generate a 100-point game: edges are marked as crossing that are not. |
| 24 | `pattern.c` | Tatham | Fixed here | Solve takes no notice of white squares given in a description. `solve_puzzle` copies each given square from the grid into the solver's matrix as it is, but the two are numbered differently: an empty square is `GRID_EMPTY` (0) in the grid, and 0 in the matrix is `UNKNOWN` (`DOT` is 2). Black ones happen to agree (`GRID_FULL` and `BLOCK` are both 1). So a puzzle that needs a white square it was given is reported as one the solver cannot complete. Descriptions with squares given come from the standalone picture generator in the same file, where the same call decides which squares to keep, so that tool can never choose to give a white one. | Load `2x2:1/1/1/1,ad` (the top left square given as white) and press Solve: "Solving algorithm cannot complete this puzzle". With `2x2:1/1/1/1,Ad` it solves. |
| 25 | `pattern.c` | Tatham | Kept in C, right in Rust | The line solver keeps the positions it has tried for each run (`minpos_done`, `maxpos_done`, `minpos_ok`, `maxpos_ok`) in `unsigned char`, so on a line of more than 256 squares they wrap round and its shortcut answers for the wrong positions. Read from the code, not seen to fail: no grid that size can be generated (see 26), so it needs a description from elsewhere. | Load a description for a grid more than 256 squares wide and press Solve. |
| 27 | `slant.c` | Tatham or Boyle (check which) | Fixed here | In `fill_square` the two tests for a line that cannot go in (the square already holds the other line; the line would close a loop) have their `return false` inside `#ifdef SOLVER_DIAGNOSTICS`, next to the message, so in an ordinary build the function carries on and always returns true. The callers that check its result (`return 0; /* impossible */`) therefore never see a failure, and clues that force a loop are "solved" with the loop in place. The generator is not affected: it only ever solves subsets of the clues of a real grid, where neither case arises. | Load `2x2:d0d` (a 0 in the middle, which makes all four lines avoid it and so form a diamond) and press Solve: the loop is filled in and marked as an error. With the fix: "This puzzle is not self-consistent". |

## Hangs

| # | File | From | Status | What happens | How to reproduce |
|---|------|------|--------|--------------|------------------|
| 16 | `net.c` | Tatham | Fixed here | On a wrapping grid two squares across, a tile can be joined to the same neighbour on both sides. The loop finder is then given that neighbour twice and never returns. The generator looks for loops as if every grid wrapped, so a board two squares wide or high can hang during generation, wrapping or not. | Ask for `2x3`: it hangs within a few tries. Or on `2x3w`, turn two such tiles to face each other. |
| 17 | `flip.c` | Tatham | Kept | `1x2` with a random matrix never finishes generating. | Ask for `1x2r`. |
| 18 | `pegs.c` | Tatham | Kept | Long thin boards can keep the generator looking indefinitely. | Ask for a board one or two squares wide and many long. |
| 19 | `blackbox.c` | Tatham | Kept | A maximum ball count above the number of squares can hang the generator. | Ask for `2x2` with more than four balls as the maximum. |
| 20 | `guess.c` | Tatham | Kept | The hint search does not come back in reasonable time on the largest settings. | With 10 colours and 10 pegs, press `h`. |
| 21 | `mosaic.c`, `inertia.c` | Tatham | Kept | Long thin boards can keep the generator looking indefinitely. | Ask for a board one square wide and many long. |
| 22 | `range.c` | Tatham | Kept | Asking for a hint on a board where the solver has stalled can take unreasonably long above about 5x4. | Fill in a large board partly so that no simple deduction is left, then press `h`. |
| 23 | `keen.c` | Tatham | Kept | Asking for a kind of puzzle that hardly exists keeps the generator looking indefinitely. | Ask for `4dum` (4x4, Unreasonable, multiplication only). |
| 26 | `pattern.c` | Tatham | Kept (it decides which puzzles are generated) | The generator makes random pictures until the solver can do one from the clues alone. That takes a few tries at 30x30, a couple of hundred at 40x40, tens of thousands at 50x50, and beyond that it does not end. Long thin grids are slow as well, because a picture with any row or column all of one colour is passed over. More a limitation than a bug, but the game accepts any size. The Rust port gives up after about a million squares' worth of pictures and gives the player some squares of the last one instead, unless "Original generators" is switched on. | Ask for `60x60`, or `3x20`. |
| 28 | `lightup.c` | Tatham | Kept (it decides which puzzles are generated) | At 3x3 with four-way symmetry (mirror or rotation) and difficulty Tricky, the generator does not finish: it makes grids until one is a Tricky puzzle that is not also an Easy one, adding black squares as it goes, and at that size and symmetry there seems to be none. `validate_params` accepts the settings. (Small sizes at Tricky or Hard with other symmetries can take a long time for the same reason.) | Ask for `3x3b30s4d1` or `3x3b30s3d1`. |
| 31 | `signpost.c` | Tatham | Kept (it decides which puzzles are generated) | The generator fills the grid with one chain grown from both ends at random and starts again whenever an end has nowhere to go. The number of tries grows about tenfold for each five squares on the side: about 15 at 10x10, 1,600 at 20x20, 15,000 at 25x25 (3 to 14 seconds), and 30x30 takes minutes. More a limitation than a bug, but the game accepts any size. The Rust port stops after a number of tries and makes the chain another way, unless "Original generators" is switched on. | Ask for `30x30` or `40x40c`. |

## Notes for whoever files these

- Entries 17 to 23 are recorded from tests that had to leave those cases out; the exact parameters
  that trigger them were not all written down at the time, so confirm each before reporting.
- The fixes made here are small and are in this repository's history, one puzzle per commit; the
  diff of each file under `app/src/main/cpp/puzzles/` against Chris Boyle's is the patch to offer.
- When a new one is found, add it here in the same commit as the fix or the test that works round
  it.
