//! Port of `loopgen.c`: a random closed loop on a grid, as a colouring
//! of its faces in two colours (inside and outside the loop).
//!
//! The random numbers are drawn exactly as the C draws them, so a seed
//! gives the same loop. The C's caller can also give a function to bias
//! the choice of faces; only Pearl does, and Pearl has its own copy of
//! this for square grids, so that is left out here.

use crate::grid::{Grid, OUTSIDE};
use crate::random::RandomState;
use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::c_ulong;

pub const FACE_WHITE: u8 = 0;
pub const FACE_GREY: u8 = 1;
pub const FACE_BLACK: u8 = 2;

/// The outside of the grid is black.
fn face_colour(board: &[u8], face: u32) -> u8 {
    if face == OUTSIDE {
        FACE_BLACK
    } else {
        board[face as usize]
    }
}

/// Whether a face may be given a colour: it must have a neighbour of
/// that colour, and going round all the faces that touch it (at an edge
/// or only at a corner) the colour must begin and end exactly once.
/// Anything else would make a ring of the colour round some of the
/// other, or two regions of it meeting at a corner.
fn can_colour_face(g: &Grid, board: &[u8], face_index: usize, colour: u8) -> bool {
    let test_face = face_index as u32;
    debug_assert!(board[face_index] != colour);

    let neighbour = g.face_edges(face_index).iter().any(|&e| {
        let f = g.edges[e as usize].other_face(test_face).unwrap_or(OUTSIDE);
        face_colour(board, f) == colour
    });
    if !neighbour {
        return false;
    }

    // `i` is a dot of the face and `j` a face round that dot. (A face
    // can be beside the same face more than once, the outside most
    // easily, so the walk ends when it is back at the same face by the
    // same dot, and its start is taken one step in.)
    let dots = g.face_dots(face_index);
    let order = dots.len();
    let (mut i, mut j) = (0, 0);
    let mut current_face = g.dot_faces(dots[0] as usize)[0];
    if current_face == test_face {
        j = 1;
        current_face = g.dot_faces(dots[0] as usize)[1];
    }
    let mut transitions = 0;
    let mut current_state = face_colour(board, current_face) == colour;
    let mut starting: Option<(u32, u32)> = None;
    loop {
        // On to the next face, which may take several goes.
        loop {
            j += 1;
            if j == g.dot_order(dots[i] as usize) {
                j = 0;
            }
            if g.dot_faces(dots[i] as usize)[j] == test_face {
                // On to the next dot of the face, and to this same
                // face as seen from there.
                i += 1;
                if i == order {
                    i = 0;
                }
                j = g
                    .dot_faces(dots[i] as usize)
                    .iter()
                    .position(|&f| f == current_face)
                    .expect("faces round a dot in order");
            } else {
                break;
            }
        }
        current_face = g.dot_faces(dots[i] as usize)[j];
        let s = face_colour(board, current_face) == colour;
        match starting {
            None => {
                starting = Some((dots[i], current_face));
                current_state = s;
            }
            Some((starting_dot, starting_face)) => {
                if s != current_state {
                    transitions += 1;
                    current_state = s;
                    if transitions > 2 {
                        break;
                    }
                }
                if dots[i] == starting_dot && current_face == starting_face {
                    break;
                }
            }
        }
    }
    transitions == 2
}

/// How many of a face's neighbours have a colour.
fn face_num_neighbours(g: &Grid, board: &[u8], face: usize, colour: u8) -> i32 {
    g.face_edges(face)
        .iter()
        .filter(|&&e| {
            let f = g.edges[e as usize].other_face(face as u32).unwrap_or(OUTSIDE);
            face_colour(board, f) == colour
        })
        .count() as i32
}

/// Colours every face of the grid white (inside) or black (outside) so
/// that the border between the two is one closed loop.
///
/// All faces start grey but one, chosen at random, which is white; the
/// outside is black. White and black then grow a face at a time, never
/// closing a ring, and the face taken is the one with the fewest
/// neighbours of its new colour, which makes the loop wind about.
pub fn generate_loop(g: &Grid, rs: &mut RandomState) -> Vec<u8> {
    let num_faces = g.num_faces();
    let mut board = vec![FACE_GREY; num_faces];

    // A face is taken by its score, and among equals by a random number
    // that stays the same for the whole run. (The C's score is the
    // number of neighbours of the colour, negated, highest first; here
    // the number itself, lowest first.)
    let random: Vec<c_ulong> = (0..num_faces).map(|_| rs.bits(31)).collect();
    let mut white_score = vec![0i32; num_faces];
    let mut black_score = vec![0i32; num_faces];

    let first = rs.upto(num_faces as c_ulong) as usize;
    board[first] = FACE_WHITE;

    let mut lightable: BTreeSet<(i32, c_ulong, u32)> = BTreeSet::new();
    let mut darkable: BTreeSet<(i32, c_ulong, u32)> = BTreeSet::new();

    // (Every face is looked at to start with, and in full: a neighbour
    // of the outside cannot always be made black.)
    for i in 0..num_faces {
        if board[i] != FACE_GREY {
            continue;
        }
        if can_colour_face(g, &board, i, FACE_BLACK) {
            black_score[i] = face_num_neighbours(g, &board, i, FACE_BLACK);
            darkable.insert((black_score[i], random[i], i as u32));
        }
        if can_colour_face(g, &board, i, FACE_WHITE) {
            white_score[i] = face_num_neighbours(g, &board, i, FACE_WHITE);
            lightable.insert((white_score[i], random[i], i as u32));
        }
    }

    loop {
        if lightable.is_empty() && darkable.is_empty() {
            break;
        }
        assert!(!lightable.is_empty() && !darkable.is_empty());

        let colour = if rs.upto(2) != 0 { FACE_WHITE } else { FACE_BLACK };
        let &(_, _, i) =
            if colour == FACE_WHITE { &lightable } else { &darkable }.first().expect("a face to colour");
        let i = i as usize;
        debug_assert!(board[i] == FACE_GREY);
        board[i] = colour;
        lightable.remove(&(white_score[i], random[i], i as u32));
        darkable.remove(&(black_score[i], random[i], i as u32));

        // Every grey face that touches this one, at an edge or a
        // corner, may have changed in whether it can be coloured and
        // in its score.
        for &d in g.face_dots(i) {
            for &f in g.dot_faces(d as usize) {
                if f == OUTSIDE || f as usize == i || board[f as usize] != FACE_GREY {
                    continue;
                }
                let fi = f as usize;
                lightable.remove(&(white_score[fi], random[fi], f));
                if can_colour_face(g, &board, fi, FACE_WHITE) {
                    white_score[fi] = face_num_neighbours(g, &board, fi, FACE_WHITE);
                    lightable.insert((white_score[fi], random[fi], f));
                }
                darkable.remove(&(black_score[fi], random[fi], f));
                if can_colour_face(g, &board, fi, FACE_BLACK) {
                    black_score[fi] = face_num_neighbours(g, &board, fi, FACE_BLACK);
                    darkable.insert((black_score[fi], random[fi], f));
                }
            }
        }
    }

    // That can leave large clumps of one colour. Faces that may change
    // colour and have just one neighbour of the other colour are
    // changed, which grows tendrils into the clumps, until there are no
    // more; then, as that would let a player count on it, one last pass
    // changes one face in ten of those that may.
    let mut face_list: Vec<i32> = (0..num_faces as i32).collect();
    rs.shuffle(&mut face_list);

    let mut do_random_pass = false;
    loop {
        let mut flipped = false;
        for &j in &face_list {
            let j = j as usize;
            let opp = if board[j] == FACE_WHITE { FACE_BLACK } else { FACE_WHITE };
            if can_colour_face(g, &board, j, opp) {
                if do_random_pass {
                    if rs.upto(10) == 0 {
                        board[j] = opp;
                    }
                } else if face_num_neighbours(g, &board, j, opp) == 1 {
                    board[j] = opp;
                    flipped = true;
                }
            }
        }
        if do_random_pass {
            break;
        }
        if !flipped {
            do_random_pass = true;
        }
    }

    board
}
