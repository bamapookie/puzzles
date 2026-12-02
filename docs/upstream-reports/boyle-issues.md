# Draft issues for Chris Boyle's Android port

**Draft for review. Not sent.**

Checked against `d1e10eb` (2025-10-21) of https://github.com/chrisboyle/sgtpuzzles; line numbers are
at that commit, under `app/src/main/jni`. These are the defects that are in the Android port's own
code and not in Simon Tatham's tree. One issue each is suggested. (Everything in the three reports
to Simon Tatham is also present in the port, and would reach it by a merge from upstream.)

### 7. `filling.c`: A drag that leaves the grid moves the cursor off the board; later cursor-relative indexing reads out of bounds

- **Where:** filling.c:1503-1505 (inside #ifdef ANDROID)
- **What happens:** A drag that leaves the grid moves the cursor off the board; later cursor-relative indexing reads out of bounds.
- **To reproduce:** Press on a square and drag off the edge of the grid, then press a number.
- **Proposed fix:** not in any file under patches/ (the copy this project started from already had it), so here it is. Only move the cursor when the touch is on the grid:

  ```c
  #ifdef ANDROID
          if (tx >= 0 && tx < w && ty >= 0 && ty < h) {
              ui->cur_x = tx;
              ui->cur_y = ty;
          }
  #else
  ```

### 30. `signpost.c`: `android_cursor_visibility` hides the keyboard cursor without ending a drag begun from the keyboard, so the next mouse press arrives with `ui->dragging` still set and fails `assert(!ui->dragging)` in `interpret_move`

- **Where:** signpost.c:1467-1470
- **What happens:** `android_cursor_visibility` hides the keyboard cursor without ending a drag begun from the keyboard, so the next mouse press arrives with `ui->dragging` still set and fails `assert(!ui->dragging)` in `interpret_move`.
- **To reproduce:** Start a link with the cursor keys and Enter, have the app hide the cursor (touch the screen outside the grid), then press on a square.
- **Proposed fix:** in [patches/signpost.c.patch](patches/signpost.c.patch) (the file's whole diff; pick out the hunk).

### 40. `undead.c`: The Android port makes the three monsters above the grid work as buttons

- **Where:** undead.c:1837-1840 (reads ds->counts_*, set only in draw_monster_count :2532-2540)
- **What happens:** The Android port makes the three monsters above the grid work as buttons: `interpret_move` tests the pointer against `ds->counts_y1` and seven more fields, which only `draw_monster_count` sets. `game_new_drawstate` does not, so an event that arrives before the first redraw reads them uninitialised. The port starts them at zero.
- **To reproduce:** Read `game_new_drawstate` and the top of `interpret_move`.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.
- **Note:** Boyle's commit 77c88733, not inside #ifdef. Tatham's own version (e83975c, 2025-10-24) uses COUNT_X/COUNT_Y macros and is unaffected.

### 44. `rect.c`: `android_cursor_visibility` hides the keyboard cursor without ending a rectangle begun from the keyboard (`ui->cur_dragging`)

- **Where:** rect.c:2226-2229
- **What happens:** `android_cursor_visibility` hides the keyboard cursor without ending a rectangle begun from the keyboard (`ui->cur_dragging`). The next press of Enter then fails `assert(!ui->cur_dragging)` in `interpret_move`, and Backspace or Escape fails `assert(ui->cur_visible)`. Hiding the cursor now gives the rectangle up.
- **To reproduce:** Start a rectangle with the cursor keys and Enter, have the app hide the cursor (touch the screen outside the grid), then press Enter or Backspace.
- **Proposed fix:** in [patches/rect.c.patch](patches/rect.c.patch) (the file's whole diff; pick out the hunk).

### 80. `loopy.c`: `game_redraw_dot` works out `dot_colour` (the cursor's colour for the dots of the edge under the keyboard cursor) and then draws the dot in `COL_FOREGROUND` regardless, so the ends of the edge under the cursor are never highlighted

- **Where:** loopy.c:3498-3501
- **What happens:** `game_redraw_dot` works out `dot_colour` (the cursor's colour for the dots of the edge under the keyboard cursor) and then draws the dot in `COL_FOREGROUND` regardless, so the ends of the edge under the cursor are never highlighted.
- **To reproduce:** Move the keyboard cursor in Loopy and look at the dots.
- **Fix:** none offered. In this repository: kept (harmless).

### 103. `drawing.c`: `changed_state` and `purging_states`, added so the app can enable its undo and redo buttons, read the drawing's table of functions without checking that there is a drawing

- **Where:** drawing.c:419-431, called from midend.c:262, :669, :767
- **What happens:** `changed_state` and `purging_states`, added so the app can enable its undo and redo buttons, read the drawing's table of functions without checking that there is a drawing. A mid-end made with no drawing, as `midend_new` allows and the generator and tools do, crashes on its first new game or move.
- **To reproduce:** `midend_new(NULL, &thegame, NULL, NULL)`, then `midend_new_game`.
- **Fix:** none offered. In this repository: kept in the C; the port checks for a missing drawing.

### 104 (parts a and c). `midend.c`: two small leaks in the port's own changes

- **Where:** midend.c:2121-2122 (`midend_solve`), midend.c:2040-2041 (`midend_config_to_encoded_params`)
- **What happens:** `midend_solve` loses the move the puzzle's solver returned when `execute_move` then refuses it and the port shows "Solve unavailable" (upstream asserts there instead). `midend_config_to_encoded_params` never frees the parameters it built when they are valid.
- **To reproduce:** Run under a leak checker: Guess, Solve twice; any custom size dialog.
- **Fix:** none offered as a patch. The Rust port in this repository frees both.
