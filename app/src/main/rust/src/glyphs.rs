//! Dots and icons in place of what a puzzle writes, for players who find
//! shapes easier to tell apart than digits and letters. The app's own:
//! the original has nothing like it, and nothing here is used unless the
//! app asks (`ffi::APP_GLYPHS`).
//!
//! A number that counts or orders something is drawn as dots, one glyph
//! for each decimal digit, laid out as on dice in a grid of three by
//! three; zero is a ring. Whatever stands beside the digits (the sign of
//! a Keen cage, say) is written as before.
//!
//! A symbol that only has to differ from the others (a Solo digit, a
//! Black Box laser number) is drawn as one of thirty-six icons: twelve
//! shapes, each solid, then in outline, then in outline with a dot in the
//! middle. A puzzle says which of its text is of that kind by drawing it
//! as a label (`Drawing::label`).

// This module is still in C's shape: nearly every function is an `unsafe
// fn` over raw pointers, whose whole body would sit in one `unsafe`
// block and say no more for it.
#![allow(unsafe_op_in_unsafe_fn)]

use crate::drawing::{draw_circle, draw_polygon, draw_rect, draw_thick_circle, draw_thick_line, plain_text};
use crate::ffi::{self, drawing};
use alloc::vec::Vec;
use core::ffi::{c_char, c_int};

/// Numbers are drawn as dots.
pub const DOTS: c_int = 1;
/// Labels are drawn as icons.
pub const ICONS: c_int = 2;

/// The sizes of things, as fractions of the font size the text asked for.
/// A digit by itself has room to be wider than one of several.
const DIGIT_W: f32 = 0.66;
const LONE_DIGIT_W: f32 = 0.9;
const DIGIT_H: f32 = 1.05;
const DIGIT_GAP: f32 = 0.14;
const CHAR_W: f32 = 0.58;
const SPACE_W: f32 = 0.3;
/// How far above the baseline the middle of a line of text is.
const MIDLINE: f32 = 0.36;

/// Which of the nine places have a dot, for each digit from 1: bit
/// `3 * row + column`.
const DICE: [u16; 9] = [
    0b000_010_000,
    0b100_000_001,
    0b100_010_001,
    0b101_000_101,
    0b101_010_101,
    0b101_101_101,
    0b101_111_101,
    0b111_101_111,
    0b111_111_111,
];

/// Whether a text has anything to draw as dots.
pub fn has_digits(text: &[u8]) -> bool {
    text.iter().any(u8::is_ascii_digit)
}

fn round(v: f32) -> c_int {
    if v < 0.0 {
        -((0.5 - v) as c_int)
    } else {
        (v + 0.5) as c_int
    }
}

/// One dot of the given width, its top left corner given: a square when
/// it is too small for a circle to look like one.
unsafe fn dot(dr: *mut drawing, left: c_int, top: c_int, width: c_int, colour: c_int) {
    if width >= 5 {
        let r = (width - 1) / 2;
        draw_circle(dr, left + r, top + r, r, colour, colour);
    } else {
        draw_rect(dr, left, top, width, width, colour);
    }
}

/// One digit as dots, in the box of the given width and height whose
/// left edge and vertical middle are given. The dots sit on whole pixels
/// a whole number apart, with at least a pixel between them, so that at
/// the smallest sizes they stay apart and evenly spaced.
unsafe fn digit(dr: *mut drawing, left: f32, cy: f32, w: f32, h: f32, value: u8, colour: c_int) {
    let (cx, pitch_x, pitch_y) = (left + w / 2.0, round(w / 3.0).max(2), round(h / 3.0).max(2));
    let pitch = pitch_x.min(pitch_y);
    if value == 0 {
        let r = pitch as f32 * 1.1;
        if r >= 3.0 {
            draw_thick_circle(dr, (h * 0.09).max(1.0), cx, cy, r, -1, colour);
        } else {
            draw_circle(dr, round(cx), round(cy), round(r).max(1), -1, colour);
        }
        return;
    }
    let width = round(pitch as f32 * 0.8).clamp(1, pitch - 1);
    // The top left corner of the dot in the middle.
    let (mx, my) = (round(cx - width as f32 / 2.0), round(cy - width as f32 / 2.0));
    let places = DICE[value as usize - 1];
    for row in 0..3 {
        for column in 0..3 {
            if places & (1 << (3 * row + column)) != 0 {
                dot(dr, mx + (column - 1) * pitch_x, my + (row - 1) * pitch_y, width, colour);
            }
        }
    }
}

/// Draws a text with its digits as dots.
///
/// # Safety
/// `dr` must be a live drawing.
#[allow(clippy::too_many_arguments)]
pub unsafe fn dots(
    dr: *mut drawing,
    x: c_int,
    y: c_int,
    fonttype: c_int,
    fontsize: c_int,
    align: c_int,
    colour: c_int,
    text: &[u8],
) {
    let Ok(text) = core::str::from_utf8(text) else { return };
    let size = fontsize as f32;
    let digit_w = if text.chars().filter(char::is_ascii_digit).count() == 1 { LONE_DIGIT_W } else { DIGIT_W };
    let width = |c: char| match c {
        '0'..='9' => digit_w + DIGIT_GAP,
        ' ' => SPACE_W,
        _ => CHAR_W,
    };
    let total: f32 = text.chars().map(width).sum::<f32>() * size;
    let mut left = if align & ffi::ALIGN_HCENTRE != 0 {
        x as f32 - total / 2.0
    } else if align & ffi::ALIGN_HRIGHT != 0 {
        x as f32 - total
    } else {
        x as f32
    };
    let cy = if align & ffi::ALIGN_VCENTRE != 0 { y as f32 } else { y as f32 - MIDLINE * size };

    for c in text.chars() {
        let w = width(c) * size;
        match c {
            '0'..='9' => {
                let gap = DIGIT_GAP * size / 2.0;
                digit(dr, left + gap, cy, digit_w * size, DIGIT_H * size, c as u8 - b'0', colour);
            }
            ' ' => {}
            _ => {
                // By itself, where it comes in the row.
                let mut one = [0u8; 5];
                c.encode_utf8(&mut one[..4]);
                let align = (align & ffi::ALIGN_VCENTRE) | ffi::ALIGN_HCENTRE;
                plain_text(
                    dr,
                    round(left + w / 2.0),
                    y,
                    fonttype,
                    fontsize,
                    align,
                    colour,
                    one.as_ptr() as *const c_char,
                );
            }
        }
        left += w;
    }
}

/// A filled circle about a point.
unsafe fn disc(dr: *mut drawing, cx: f32, cy: f32, r: f32, colour: c_int) {
    let width = round(2.0 * r).max(1);
    dot(dr, round(cx - width as f32 / 2.0), round(cy - width as f32 / 2.0), width, colour);
}

/// How many icons there are.
pub const ICON_COUNT: usize = 36;
const SHAPES: usize = 12;

/// Which icon stands for a label: a number by its value, from 1, and a
/// letter after the nine digits, as the puzzles that run out of digits
/// go on to letters. None for anything else, which is then written: so
/// is a number there is no icon for (Singles goes up to 61), since an
/// icon used twice would make two different numbers look the same.
pub fn icon_for(text: &[u8]) -> Option<usize> {
    if text.is_empty() || text.len() > 4 {
        return None;
    }
    if text.iter().all(u8::is_ascii_digit) {
        let n = text.iter().fold(0usize, |n, &d| n * 10 + (d - b'0') as usize);
        return (1..=ICON_COUNT).contains(&n).then(|| n - 1);
    }
    match text {
        [c] if c.is_ascii_alphabetic() => Some((9 + (c.to_ascii_lowercase() - b'a') as usize) % ICON_COUNT),
        _ => None,
    }
}

/// The corners of a shape, in a square from -1 to 1 with y downwards.
/// None is the circle.
fn outline(shape: usize) -> Option<Vec<(f32, f32)>> {
    let star = |points: usize, inner: f32| -> Vec<(f32, f32)> {
        (0..2 * points)
            .map(|i| {
                let angle = core::f32::consts::PI * i as f32 / points as f32;
                let r = if i % 2 == 0 { 1.0 } else { inner };
                unsafe { (r * crate::sys::sinf(angle), -r * crate::sys::cosf(angle)) }
            })
            .collect()
    };
    const ARM: f32 = 0.34;
    let plus: [(f32, f32); 12] = [
        (-ARM, -1.0),
        (ARM, -1.0),
        (ARM, -ARM),
        (1.0, -ARM),
        (1.0, ARM),
        (ARM, ARM),
        (ARM, 1.0),
        (-ARM, 1.0),
        (-ARM, ARM),
        (-1.0, ARM),
        (-1.0, -ARM),
        (-ARM, -ARM),
    ];
    Some(match shape {
        0 => return None,
        1 => [(-0.85, -0.85), (0.85, -0.85), (0.85, 0.85), (-0.85, 0.85)].to_vec(),
        2 => [(0.0, -0.95), (1.0, 0.8), (-1.0, 0.8)].to_vec(),
        3 => [(0.0, -1.0), (0.8, 0.0), (0.0, 1.0), (-0.8, 0.0)].to_vec(),
        4 => plus.to_vec(),
        5 => star(5, 0.42),
        6 => [(0.0, 0.95), (-1.0, -0.8), (1.0, -0.8)].to_vec(),
        // The plus, turned an eighth of a turn and brought back inside.
        7 => plus.iter().map(|&(x, y)| ((x - y) * 0.62, (x + y) * 0.62)).collect(),
        // An hourglass.
        8 => [(-0.8, -0.95), (0.8, -0.95), (0.12, 0.0), (0.8, 0.95), (-0.8, 0.95), (-0.12, 0.0)].to_vec(),
        // A bar.
        9 => [(-1.0, -0.4), (1.0, -0.4), (1.0, 0.4), (-1.0, 0.4)].to_vec(),
        // A house.
        10 => [(0.0, -1.0), (0.95, -0.15), (0.7, 0.9), (-0.7, 0.9), (-0.95, -0.15)].to_vec(),
        _ => star(4, 0.3),
    })
}

/// Draws icon number `index` where a text of that size would have gone.
///
/// # Safety
/// `dr` must be a live drawing.
pub unsafe fn icon(
    dr: *mut drawing,
    x: c_int,
    y: c_int,
    fontsize: c_int,
    align: c_int,
    colour: c_int,
    index: usize,
) {
    let size = fontsize as f32;
    let r = 0.4 * size;
    let cx = if align & ffi::ALIGN_HCENTRE != 0 {
        x as f32
    } else if align & ffi::ALIGN_HRIGHT != 0 {
        x as f32 - r
    } else {
        x as f32 + r
    };
    let cy = if align & ffi::ALIGN_VCENTRE != 0 { y as f32 } else { y as f32 - MIDLINE * size };
    let (shape, style) = (index % SHAPES, index % ICON_COUNT / SHAPES);
    let thick = (0.11 * size).max(1.0);
    // An outline too small to have an inside is drawn solid: at that
    // size nothing tells thirty-six icons apart, and twelve is the most
    // that can be hoped for.
    let solid = style == 0 || r < 4.0;

    match outline(shape) {
        None => {
            if solid {
                disc(dr, cx, cy, r * 0.9, colour);
            } else {
                draw_thick_circle(dr, thick, cx, cy, r * 0.9 - thick / 2.0, -1, colour);
            }
        }
        Some(corners) => {
            if solid {
                let mut coords = Vec::with_capacity(2 * corners.len());
                for &(px, py) in &corners {
                    coords.push(round(cx + px * r));
                    coords.push(round(cy + py * r));
                }
                draw_polygon(dr, coords.as_ptr(), corners.len() as c_int, colour, colour);
            } else {
                // Drawn a little inside, so that the thick line stays
                // within the shape's own bounds.
                let inset = r - thick / 2.0;
                for (i, &(x1, y1)) in corners.iter().enumerate() {
                    let (x2, y2) = corners[(i + 1) % corners.len()];
                    draw_thick_line(
                        dr,
                        thick,
                        cx + x1 * inset,
                        cy + y1 * inset,
                        cx + x2 * inset,
                        cy + y2 * inset,
                        colour,
                    );
                }
            }
        }
    }
    if style == 2 && !solid {
        disc(dr, cx, cy, (r * 0.2).max(1.0), colour);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn labels_have_icons_of_their_own() {
        // The digits from 1, then the letters, as Solo and Singles count.
        assert_eq!(icon_for(b"1"), Some(0));
        assert_eq!(icon_for(b"9"), Some(8));
        assert_eq!(icon_for(b"a"), Some(9));
        assert_eq!(icon_for(b"A"), Some(9));
        assert_eq!(icon_for(b"10"), Some(9));
        assert_eq!(icon_for(b"36"), Some(35));
        // Numbers past the icons are written, not given one a second time.
        assert_eq!(icon_for(b"37"), None);
        assert_eq!(icon_for(b"61"), None);
        assert_eq!(icon_for(b"0"), None);
        // Anything else is written.
        assert_eq!(icon_for(b""), None);
        assert_eq!(icon_for(b"a+1"), None);
        assert_eq!(icon_for(b"?"), None);
        // Thirty-six different ones.
        let all: std::collections::HashSet<usize> =
            (1..=36).map(|n| icon_for(format!("{n}").as_bytes()).unwrap()).collect();
        assert_eq!(all.len(), ICON_COUNT);
    }

    #[test]
    fn every_digit_has_its_own_dots() {
        for (i, &places) in DICE.iter().enumerate() {
            assert_eq!(places.count_ones() as usize, i + 1);
        }
        // Each is the same turned half way round, as on dice.
        for &places in &DICE {
            let turned = (0..9).fold(0u16, |t, bit| t | (((places >> bit) & 1) << (8 - bit)));
            assert_eq!(turned, places);
        }
    }

    #[test]
    fn shapes_stay_inside_their_square() {
        for shape in 1..SHAPES {
            let corners = outline(shape).unwrap();
            assert!(corners.len() >= 3);
            assert!(corners.iter().all(|&(x, y)| x.abs() <= 1.0001 && y.abs() <= 1.0001), "{shape}");
        }
        assert!(outline(0).is_none());
    }
}
