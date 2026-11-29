//! The grids of `grid.c`: planar graphs of faces, edges and dots, in the
//! shapes Loopy offers.
//!
//! `grid.c` itself (with the Penrose, hat and spectre tilings behind it)
//! is not ported yet. This module asks the C for a grid and copies what
//! it is told into plain arrays, so that the puzzles ported so far work
//! on indices and never follow a C pointer; the C grid is kept only for
//! the two questions that are still the C's to answer, the nearest edge
//! to a point and the centre of a face.

use crate::random::RandomState;
use crate::sys;
use alloc::vec::Vec;
use core::ffi::{c_char, c_int, CStr};

/// The shapes, numbered as `grid_type` in `grid.h`.
pub const GRID_SQUARE: i32 = 0;
pub const GRID_HONEYCOMB: i32 = 1;
pub const GRID_TRIANGULAR: i32 = 2;
pub const GRID_SNUBSQUARE: i32 = 3;
pub const GRID_CAIRO: i32 = 4;
pub const GRID_GREATHEXAGONAL: i32 = 5;
pub const GRID_KAGOME: i32 = 6;
pub const GRID_OCTAGONAL: i32 = 7;
pub const GRID_KITE: i32 = 8;
pub const GRID_FLORET: i32 = 9;
pub const GRID_DODECAGONAL: i32 = 10;
pub const GRID_GREATDODECAGONAL: i32 = 11;
pub const GRID_GREATGREATDODECAGONAL: i32 = 12;
pub const GRID_COMPASSDODECAGONAL: i32 = 13;
pub const GRID_PENROSE_P2: i32 = 14;
pub const GRID_PENROSE_P3: i32 = 15;
pub const GRID_HATS: i32 = 16;
pub const GRID_SPECTRES: i32 = 17;

mod c {
    use super::*;

    #[repr(C)]
    pub struct Face {
        pub index: c_int,
        pub order: c_int,
        pub edges: *mut *mut Edge,
        pub dots: *mut *mut Dot,
        pub has_incentre: bool,
        pub ix: c_int,
        pub iy: c_int,
    }

    #[repr(C)]
    pub struct Edge {
        pub dot1: *mut Dot,
        pub dot2: *mut Dot,
        pub face1: *mut Face,
        pub face2: *mut Face,
        pub index: c_int,
    }

    #[repr(C)]
    pub struct Dot {
        pub index: c_int,
        pub order: c_int,
        pub edges: *mut *mut Edge,
        pub faces: *mut *mut Face,
        pub x: c_int,
        pub y: c_int,
    }

    #[repr(C)]
    pub struct Grid {
        pub num_faces: c_int,
        pub size_faces: c_int,
        pub faces: *mut *mut Face,
        pub num_edges: c_int,
        pub size_edges: c_int,
        pub edges: *mut *mut Edge,
        pub num_dots: c_int,
        pub size_dots: c_int,
        pub dots: *mut *mut Dot,
        pub lowest_x: c_int,
        pub lowest_y: c_int,
        pub highest_x: c_int,
        pub highest_y: c_int,
        pub tilesize: c_int,
        pub refcount: c_int,
    }

    extern "C" {
        pub fn grid_validate_params(kind: c_int, width: c_int, height: c_int) -> *const c_char;
        pub fn grid_new_desc(kind: c_int, width: c_int, height: c_int, rs: *mut RandomState) -> *mut c_char;
        pub fn grid_validate_desc(
            kind: c_int,
            width: c_int,
            height: c_int,
            desc: *const c_char,
        ) -> *const c_char;
        pub fn grid_new(kind: c_int, width: c_int, height: c_int, desc: *const c_char) -> *mut Grid;
        pub fn grid_free(g: *mut Grid);
        pub fn grid_nearest_edge(g: *mut Grid, x: c_int, y: c_int) -> *mut Edge;
        pub fn grid_compute_size(
            kind: c_int,
            width: c_int,
            height: c_int,
            tilesize: *mut c_int,
            xextent: *mut c_int,
            yextent: *mut c_int,
        );
        pub fn grid_find_incentre(f: *mut Face);
    }
}

/// An edge: the dots it joins and the faces either side of it.
#[derive(Clone, Copy)]
pub struct Edge {
    pub dot1: u32,
    pub dot2: u32,
    /// `None` for the outside of the grid.
    pub face1: Option<u32>,
    pub face2: Option<u32>,
}

impl Edge {
    /// The face on the other side from `face`.
    pub fn other_face(&self, face: u32) -> Option<u32> {
        if self.face1 == Some(face) {
            self.face2
        } else {
            self.face1
        }
    }
}

/// A grid, immutable once made.
pub struct Grid {
    raw: *mut c::Grid,
    pub edges: Vec<Edge>,
    face_start: Vec<u32>,
    face_edges: Vec<u32>,
    face_dots: Vec<u32>,
    dot_start: Vec<u32>,
    dot_edges: Vec<u32>,
    /// `u32::MAX` for the outside.
    dot_faces: Vec<u32>,
    dot_xy: Vec<(i32, i32)>,
    pub lowest_x: i32,
    pub lowest_y: i32,
    pub highest_x: i32,
    pub highest_y: i32,
    /// About the length of a side of one tile, in grid coordinates.
    pub tilesize: i32,
}

/// The outside, in `Grid::dot_faces`.
pub const OUTSIDE: u32 = u32::MAX;

fn with_c_string<T>(s: Option<&[u8]>, f: impl FnOnce(*const c_char) -> T) -> T {
    match s {
        None => f(core::ptr::null()),
        Some(s) => {
            let mut owned = Vec::with_capacity(s.len() + 1);
            owned.extend_from_slice(s);
            owned.push(0);
            f(owned.as_ptr() as *const c_char)
        }
    }
}

unsafe fn message(p: *const c_char) -> Option<&'static CStr> {
    if p.is_null() {
        None
    } else {
        Some(CStr::from_ptr(p))
    }
}

/// What is wrong with a size for a shape of grid, if anything.
pub fn validate_params(kind: i32, width: i32, height: i32) -> Option<&'static CStr> {
    unsafe { message(c::grid_validate_params(kind, width, height)) }
}

/// The extra description a shape needs to say which grid of that size
/// is meant (the aperiodic tilings), or `None`. It never has an
/// underscore in it.
pub fn new_desc(kind: i32, width: i32, height: i32, rs: &mut RandomState) -> Option<Vec<u8>> {
    unsafe {
        let p = c::grid_new_desc(kind, width, height, rs);
        if p.is_null() {
            return None;
        }
        let ret = CStr::from_ptr(p).to_bytes().to_vec();
        sys::free(p as *mut _);
        Some(ret)
    }
}

pub fn validate_desc(kind: i32, width: i32, height: i32, desc: Option<&[u8]>) -> Option<&'static CStr> {
    with_c_string(desc, |d| unsafe { message(c::grid_validate_desc(kind, width, height, d)) })
}

/// The size of a tile and of the whole grid, in grid coordinates.
pub fn compute_size(kind: i32, width: i32, height: i32) -> (i32, i32, i32) {
    let (mut tilesize, mut xextent, mut yextent) = (0, 0, 0);
    unsafe { c::grid_compute_size(kind, width, height, &mut tilesize, &mut xextent, &mut yextent) };
    (tilesize, xextent, yextent)
}

impl Grid {
    /// The grid of a shape and size. `desc` must have passed
    /// `validate_desc`.
    pub fn new(kind: i32, width: i32, height: i32, desc: Option<&[u8]>) -> Grid {
        unsafe {
            let raw = with_c_string(desc, |d| c::grid_new(kind, width, height, d));
            let g = &*raw;
            let (nf, ne, nd) = (g.num_faces as usize, g.num_edges as usize, g.num_dots as usize);
            let face_index = |f: *mut c::Face| if f.is_null() { None } else { Some((*f).index as u32) };

            let mut edges = Vec::with_capacity(ne);
            for i in 0..ne {
                let e = &**g.edges.add(i);
                debug_assert_eq!(e.index as usize, i);
                edges.push(Edge {
                    dot1: (*e.dot1).index as u32,
                    dot2: (*e.dot2).index as u32,
                    face1: face_index(e.face1),
                    face2: face_index(e.face2),
                });
            }

            let mut face_start = Vec::with_capacity(nf + 1);
            let mut face_edges = Vec::new();
            let mut face_dots = Vec::new();
            for i in 0..nf {
                let f = &**g.faces.add(i);
                debug_assert_eq!(f.index as usize, i);
                face_start.push(face_edges.len() as u32);
                for j in 0..f.order as usize {
                    face_edges.push((**f.edges.add(j)).index as u32);
                    face_dots.push((**f.dots.add(j)).index as u32);
                }
            }
            face_start.push(face_edges.len() as u32);

            let mut dot_start = Vec::with_capacity(nd + 1);
            let mut dot_edges = Vec::new();
            let mut dot_faces = Vec::new();
            let mut dot_xy = Vec::with_capacity(nd);
            for i in 0..nd {
                let d = &**g.dots.add(i);
                debug_assert_eq!(d.index as usize, i);
                dot_start.push(dot_edges.len() as u32);
                for j in 0..d.order as usize {
                    dot_edges.push((**d.edges.add(j)).index as u32);
                    dot_faces.push(face_index(*d.faces.add(j)).unwrap_or(OUTSIDE));
                }
                dot_xy.push((d.x, d.y));
            }
            dot_start.push(dot_edges.len() as u32);

            Grid {
                raw,
                edges,
                face_start,
                face_edges,
                face_dots,
                dot_start,
                dot_edges,
                dot_faces,
                dot_xy,
                lowest_x: g.lowest_x,
                lowest_y: g.lowest_y,
                highest_x: g.highest_x,
                highest_y: g.highest_y,
                tilesize: g.tilesize,
            }
        }
    }

    pub fn num_faces(&self) -> usize {
        self.face_start.len() - 1
    }

    pub fn num_edges(&self) -> usize {
        self.edges.len()
    }

    pub fn num_dots(&self) -> usize {
        self.dot_xy.len()
    }

    /// The edges round a face, clockwise: edge `i` joins dot `i` to dot
    /// `i + 1`.
    pub fn face_edges(&self, face: usize) -> &[u32] {
        &self.face_edges[self.face_start[face] as usize..self.face_start[face + 1] as usize]
    }

    /// The corners of a face, clockwise.
    pub fn face_dots(&self, face: usize) -> &[u32] {
        &self.face_dots[self.face_start[face] as usize..self.face_start[face + 1] as usize]
    }

    pub fn face_order(&self, face: usize) -> usize {
        (self.face_start[face + 1] - self.face_start[face]) as usize
    }

    /// The edges that meet at a dot, clockwise.
    pub fn dot_edges(&self, dot: usize) -> &[u32] {
        &self.dot_edges[self.dot_start[dot] as usize..self.dot_start[dot + 1] as usize]
    }

    /// The faces round a dot, clockwise, with `OUTSIDE` for the outside
    /// of the grid: face `i` lies between edges `i` and `i + 1`.
    pub fn dot_faces(&self, dot: usize) -> &[u32] {
        &self.dot_faces[self.dot_start[dot] as usize..self.dot_start[dot + 1] as usize]
    }

    pub fn dot_order(&self, dot: usize) -> usize {
        (self.dot_start[dot + 1] - self.dot_start[dot]) as usize
    }

    /// Where a dot is, in grid coordinates.
    pub fn dot_xy(&self, dot: usize) -> (i32, i32) {
        self.dot_xy[dot]
    }

    /// The edge nearest a point, if the point is near enough to one.
    pub fn nearest_edge(&self, x: i32, y: i32) -> Option<usize> {
        unsafe {
            let e = c::grid_nearest_edge(self.raw, x, y);
            if e.is_null() {
                None
            } else {
                Some((*e).index as usize)
            }
        }
    }

    /// The centre of the largest circle that fits in a face: where to
    /// write in it.
    pub fn incentre(&self, face: usize) -> (i32, i32) {
        unsafe {
            // (The C works it out once and keeps it in the face.)
            let f = *(*self.raw).faces.add(face);
            c::grid_find_incentre(f);
            ((*f).ix, (*f).iy)
        }
    }
}

impl Drop for Grid {
    fn drop(&mut self) {
        unsafe { c::grid_free(self.raw) }
    }
}
