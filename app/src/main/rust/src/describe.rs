//! What a screen reader is told of a board.
//!
//! This is the app's own; the original has nothing like it. A puzzle
//! that takes part has a `describe` function, which lists the things on
//! its board for the position in play: for each a rectangle in board
//! pixels, the words to read, where it sits in the grid if the board is
//! one, and the moves it offers beyond a touch, each with a name and
//! the events that carry it out. The app makes a node of each for
//! TalkBack and knows nothing about any one puzzle. A puzzle with no
//! `describe` is one node to the app, which reads its text form.
//!
//! Nothing here is seen by the comparison with the original C: a board
//! is only described when the app asks.

use crate::ffi::{self, game_drawstate, game_state, game_ui};
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::CStr;

/// One event of a move: where, and which button or key.
pub type Event = (i32, i32, i32);

/// A move a thing offers, other than a touch on it.
pub struct Action {
    /// What the screen reader calls it: "Enter 4", "Clear".
    pub name: String,
    pub events: Vec<Event>,
}

/// A thing on the board.
pub struct Item {
    /// The same for the same thing in every position of one game, and
    /// not negative.
    pub id: i32,
    /// Its rectangle, in the pixels the puzzle draws in.
    pub x: i32,
    pub y: i32,
    pub w: i32,
    pub h: i32,
    /// Its row and column, from 0, on a board that is a grid; -1 each
    /// for a thing that is in no square (a clue beside the grid).
    pub row: i32,
    pub col: i32,
    /// A clue or a label, which heads a row or column and takes no touch
    /// (though it may offer moves by name).
    pub heading: bool,
    /// What is read: the contents first, then notes, clue, state and
    /// error, with commas between.
    pub text: String,
    pub actions: Vec<Action>,
}

/// A board described.
#[derive(Default)]
pub struct Board {
    /// The size of the grid, or 0 by 0 for a board that is not one.
    pub rows: i32,
    pub cols: i32,
    pub items: Vec<Item>,
}

impl Board {
    /// Says the board is a grid of this size.
    pub fn grid(&mut self, rows: i32, cols: i32) {
        self.rows = rows;
        self.cols = cols;
    }

    /// Adds the square at `row` and `col` of a grid `cols` wide, and
    /// gives it back for its moves to be added.
    pub fn square(&mut self, row: i32, col: i32, at: (i32, i32), size: i32, text: String) -> &mut Item {
        let id = row * self.cols.max(1) + col;
        self.thing(id, (at.0, at.1, size, size), text).place(row, col)
    }

    /// Adds a thing that is in no square.
    pub fn thing(&mut self, id: i32, (x, y, w, h): (i32, i32, i32, i32), text: String) -> &mut Item {
        self.items.push(Item { id, x, y, w, h, row: -1, col: -1, heading: false, text, actions: Vec::new() });
        self.items.last_mut().expect("just pushed")
    }

    /// Adds a clue or label: `id` should be past every square's.
    pub fn heading(&mut self, id: i32, rect: (i32, i32, i32, i32), text: String) -> &mut Item {
        let item = self.thing(id, rect, text);
        item.heading = true;
        item
    }
}

impl Item {
    pub fn place(&mut self, row: i32, col: i32) -> &mut Item {
        self.row = row;
        self.col = col;
        self
    }

    /// The middle of the thing, where a touch on it lands.
    pub fn middle(&self) -> (i32, i32) {
        (self.x + self.w / 2, self.y + self.h / 2)
    }

    /// Adds a move made of these events.
    pub fn action(&mut self, name: impl Into<String>, events: Vec<Event>) -> &mut Item {
        self.actions.push(Action { name: name.into(), events });
        self
    }

    /// Adds a move that is one key, sent with the thing as it is.
    pub fn key(&mut self, name: impl Into<String>, key: i32) -> &mut Item {
        self.action(name, alloc::vec![(-1, -1, key)])
    }
}

/// A button pressed and let go at one place.
pub fn click((x, y): (i32, i32), button: i32) -> [Event; 2] {
    [(x, y, button), (x, y, button + (ffi::LEFT_RELEASE - ffi::LEFT_BUTTON))]
}

/// A place far off every board: a click there lets go of whatever is
/// selected, in the puzzles where that is how it is done.
pub const OFF: (i32, i32) = (-100_000, -100_000);

/// Which squares of an `n` by `n` grid of numbers (0 for none) hold a
/// number that is in their row or column twice.
pub fn twice_in_line(n: usize, at: impl Fn(usize, usize) -> i32) -> Vec<bool> {
    let mut out = alloc::vec![false; n * n];
    for a in 0..n {
        for line in 0..2 {
            let get = |i: usize| if line == 0 { at(i, a) } else { at(a, i) };
            for i in 0..n {
                let v = get(i);
                if v != 0 && (0..n).any(|j| j != i && get(j) == v) {
                    out[if line == 0 { a * n + i } else { i * n + a }] = true;
                }
            }
        }
    }
    out
}

/// The moves of a square that takes one of the numbers 1 to `max`, in
/// the puzzles where a square is highlighted with a click (the left
/// button for a number, the right for notes) and a key then goes into
/// it, and where a click off the board lets go of the highlight: "Enter
/// n" for each, "Clear" when there is something to clear, and "Note n"
/// for each when the square is empty. `key` is the key for a number.
pub fn number_moves(item: &mut Item, max: i32, filled: bool, noted: bool, key: impl Fn(i32) -> i32) {
    // A number is called by its key, which is how the board shows it.
    let values: Vec<(String, i32)> =
        (1..=max).map(|n| (String::from((key(n) as u8 as char).to_ascii_uppercase()), key(n))).collect();
    entry_moves(item, &values, filled, noted);
}

/// The same for values of any kind, each with its name and its key.
pub fn entry_moves(item: &mut Item, values: &[(String, i32)], filled: bool, noted: bool) {
    let middle = item.middle();
    let typed = |button: i32, key: i32| {
        [click(OFF, ffi::LEFT_BUTTON).as_slice(), &click(middle, button), &[(-1, -1, key)]].concat()
    };
    for (name, key) in values {
        item.action(alloc::format!("Enter {name}"), typed(ffi::LEFT_BUTTON, *key));
    }
    if filled || noted {
        item.action("Clear", typed(ffi::LEFT_BUTTON, 8));
    }
    if !filled {
        for (name, key) in values {
            item.action(alloc::format!("Note {name}"), typed(ffi::RIGHT_BUTTON, *key));
        }
    }
}

/// The moves of a square that is in one of three states, where the left
/// button goes from plain to `first` to `second` and back to plain, and
/// the right button goes the other way round (or the buttons the other
/// way about, with `swapped`): "Mark as" each of the other two, or
/// "Unmark". `state` is 0 for plain, 1 for `first` and 2 for `second`.
pub fn three_way(item: &mut Item, state: usize, first: &str, second: &str, swapped: bool) {
    let (mut left, mut right) = (ffi::LEFT_BUTTON, ffi::RIGHT_BUTTON);
    if swapped {
        core::mem::swap(&mut left, &mut right);
    }
    let middle = item.middle();
    let press = |button: i32| click(middle, button).to_vec();
    let (first, second) = (alloc::format!("Mark as {first}"), alloc::format!("Mark as {second}"));
    match state {
        1 => item.action(second, press(left)).action("Unmark", press(right)),
        2 => item.action(first, press(right)).action("Unmark", press(left)),
        _ => item.action(first, press(left)).action(second, press(right)),
    };
}

/// Words joined with ", ", leaving out the empty ones.
pub fn phrase(parts: &[&str]) -> String {
    let mut out = String::new();
    for part in parts.iter().filter(|p| !p.is_empty()) {
        if !out.is_empty() {
            out.push_str(", ");
        }
        out.push_str(part);
    }
    out
}

/// A list of numbers as it is read: "1, 3, 7".
pub fn numbers(list: impl Iterator<Item = i32>) -> String {
    let mut out = String::new();
    for n in list {
        if !out.is_empty() {
            out.push_str(", ");
        }
        out.push_str(&alloc::format!("{n}"));
    }
    out
}

/// A puzzle's way of describing its board.
pub struct Describer {
    /// The puzzle's name, as in its `game` structure.
    pub name: &'static CStr,
    pub describe:
        unsafe fn(state: *const game_state, ui: *const game_ui, ds: *const game_drawstate, board: &mut Board),
}

/// Makes a [`Describer`] from a puzzle's own types and its
/// `describe(&State, &Ui, &DrawState, &mut Board)`.
#[macro_export]
macro_rules! describer {
    ($name:expr, $state:ty, $ds:ty, $ui:ty, $describe:path) => {
        $crate::describe::Describer {
            name: $name,
            describe: {
                unsafe fn raw(
                    state: *const $crate::ffi::game_state,
                    ui: *const $crate::ffi::game_ui,
                    ds: *const $crate::ffi::game_drawstate,
                    board: &mut $crate::describe::Board,
                ) {
                    // SAFETY: the mid-end passes this puzzle's own state,
                    // UI and drawstate.
                    unsafe {
                        $describe(
                            &*(state as *const $state),
                            &*(ui as *const $ui),
                            &*(ds as *const $ds),
                            board,
                        )
                    }
                }
                raw
            },
        }
    };
}

/// Every puzzle that describes its board.
static DESCRIBERS: &[&Describer] = &[
    &crate::puzzles::blackbox::DESCRIBER,
    &crate::puzzles::bridges::DESCRIBER,
    &crate::puzzles::cube::DESCRIBER,
    &crate::puzzles::dominosa::DESCRIBER,
    &crate::puzzles::fifteen::DESCRIBER,
    &crate::puzzles::filling::DESCRIBER,
    &crate::puzzles::flip::DESCRIBER,
    &crate::puzzles::flood::DESCRIBER,
    &crate::puzzles::galaxies::DESCRIBER,
    &crate::puzzles::guess::DESCRIBER,
    &crate::puzzles::inertia::DESCRIBER,
    &crate::puzzles::keen::DESCRIBER,
    &crate::puzzles::lightup::DESCRIBER,
    &crate::puzzles::loopy::DESCRIBER,
    &crate::puzzles::magnets::DESCRIBER,
    &crate::puzzles::map::DESCRIBER,
    &crate::puzzles::mines::DESCRIBER,
    &crate::puzzles::mosaic::DESCRIBER,
    &crate::puzzles::net::DESCRIBER,
    &crate::puzzles::netslide::DESCRIBER,
    &crate::puzzles::palisade::DESCRIBER,
    &crate::puzzles::pattern::DESCRIBER,
    &crate::puzzles::pearl::DESCRIBER,
    &crate::puzzles::pegs::DESCRIBER,
    &crate::puzzles::range::DESCRIBER,
    &crate::puzzles::rect::DESCRIBER,
    &crate::puzzles::samegame::DESCRIBER,
    &crate::puzzles::signpost::DESCRIBER,
    &crate::puzzles::singles::DESCRIBER,
    &crate::puzzles::sixteen::DESCRIBER,
    &crate::puzzles::slant::DESCRIBER,
    &crate::puzzles::solo::DESCRIBER,
    &crate::puzzles::tents::DESCRIBER,
    &crate::puzzles::towers::DESCRIBER,
    &crate::puzzles::tracks::DESCRIBER,
    &crate::puzzles::twiddle::DESCRIBER,
    &crate::puzzles::undead::DESCRIBER,
    &crate::puzzles::unequal::DESCRIBER,
    &crate::puzzles::unruly::DESCRIBER,
    &crate::puzzles::untangle::DESCRIBER,
];

/// How many puzzles describe their boards.
pub fn count() -> usize {
    DESCRIBERS.len()
}

/// The describer of the puzzle called `name`, if it has one.
pub fn describer_for(name: &CStr) -> Option<&'static Describer> {
    DESCRIBERS.iter().copied().find(|d| d.name == name)
}

const UNIT: char = '\u{1f}';
const RECORD: char = '\u{1e}';
const GROUP: char = '\u{1d}';

/// The board as text for the app: records with the record separator
/// between them and the unit separator between their fields. The first
/// is the grid's rows and columns. Each of the rest is a thing: id, x,
/// y, width, height, row, column, 1 for a heading, its words, and then
/// a field for each move, which is its name, the group separator, and
/// its events as `x,y,button` with semicolons between.
///
/// Things wholly outside `clip` (x, y, width, height) are left out, so
/// that a board far larger than the screen costs no more than what
/// shows of it.
pub fn encode(board: &Board, clip: Option<[i32; 4]>) -> Vec<u8> {
    use core::fmt::Write;
    let mut out = String::new();
    let _ = write!(out, "{}{UNIT}{}", board.rows, board.cols);
    for item in &board.items {
        if let Some([cx, cy, cw, ch]) = clip {
            if item.x >= cx + cw || item.y >= cy + ch || item.x + item.w <= cx || item.y + item.h <= cy {
                continue;
            }
        }
        let _ = write!(
            out,
            "{RECORD}{}{UNIT}{}{UNIT}{}{UNIT}{}{UNIT}{}{UNIT}{}{UNIT}{}{UNIT}{}{UNIT}",
            item.id, item.x, item.y, item.w, item.h, item.row, item.col, item.heading as i32
        );
        out.extend(item.text.chars().filter(|c| !matches!(*c, UNIT | RECORD | GROUP)));
        for action in &item.actions {
            out.push(UNIT);
            out.extend(action.name.chars().filter(|c| !matches!(*c, UNIT | RECORD | GROUP)));
            out.push(GROUP);
            for (i, (x, y, button)) in action.events.iter().enumerate() {
                let _ = write!(out, "{}{x},{y},{button}", if i > 0 { ";" } else { "" });
            }
        }
    }
    out.into_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    #[test]
    fn a_board_is_written_as_records_and_clipped() {
        let mut board = Board::default();
        board.grid(1, 2);
        board.square(0, 0, (10, 10), 20, "given 5".to_string());
        let second = board.square(0, 1, (30, 10), 20, "empty".to_string());
        let at = second.middle();
        second.action("Enter 4", [click(at, ffi::LEFT_BUTTON).as_slice(), &[(-1, -1, b'4' as i32)]].concat());
        board.heading(2, (0, 10, 10, 20), "row clue 9".to_string());

        let text = String::from_utf8(encode(&board, None)).unwrap();
        let records: Vec<&str> = text.split(RECORD).collect();
        assert_eq!(records.len(), 4);
        assert_eq!(records[0], "1\u{1f}2");
        assert_eq!(records[1], "0\u{1f}10\u{1f}10\u{1f}20\u{1f}20\u{1f}0\u{1f}0\u{1f}0\u{1f}given 5");
        assert_eq!(
            records[2],
            "1\u{1f}30\u{1f}10\u{1f}20\u{1f}20\u{1f}0\u{1f}1\u{1f}0\u{1f}empty\u{1f}Enter 4\u{1d}40,20,512;40,20,518;-1,-1,52"
        );
        assert!(
            records[3].starts_with("2\u{1f}0\u{1f}10\u{1f}10\u{1f}20\u{1f}-1\u{1f}-1\u{1f}1\u{1f}row clue 9")
        );

        // Only what shows.
        let text = String::from_utf8(encode(&board, Some([30, 0, 100, 100]))).unwrap();
        assert_eq!(text.split(RECORD).count(), 2);
    }

    #[test]
    fn words_are_joined_without_the_empty_ones() {
        assert_eq!(phrase(&["5", "", "selected"]), "5, selected");
        assert_eq!(numbers([1, 3, 7].into_iter()), "1, 3, 7");
    }
}
