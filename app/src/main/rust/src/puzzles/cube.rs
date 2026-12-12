//! Cube: roll a solid around a grid, picking up the blue squares on its
//! faces until every face is blue.
//!
//! Ported from `cube.c` in Simon Tatham's Portable Puzzle Collection.
//!
//! The geometry is done in single precision in the same order as the C,
//! with the C library's own `cosf`, `sinf` and `acosf`, so that drawing
//! comes out the same to the pixel.

use crate::ffi;
use crate::game::{ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::f64::consts::PI;
use core::ffi::CStr;

const MAXVERTICES: usize = 20;
const MAXFACES: usize = 20;

/// A regular solid, resting on one face, with that face centred on the
/// origin of the x-y plane.
struct Solid {
    /// Three coordinates for each vertex.
    vertices: &'static [f32],
    /// How many vertices each face has.
    order: usize,
    /// `order` vertex indices for each face.
    faces: &'static [usize],
    /// Three components for the outward normal of each face.
    normals: &'static [f32],
    /// The isometric shear that makes the solid look right when drawn.
    shear: f32,
    /// The space needed around the grid.
    border: f32,
}

impl Solid {
    fn nvertices(&self) -> usize {
        self.vertices.len() / 3
    }

    fn nfaces(&self) -> usize {
        self.normals.len() / 3
    }
}

#[allow(clippy::excessive_precision)]
mod solids {
    use super::Solid;

    pub(super) static TETRAHEDRON: Solid = Solid {
        vertices: &[
            0.0,
            -0.57735026919,
            -0.20412414523,
            -0.5,
            0.28867513459,
            -0.20412414523,
            0.0,
            -0.0,
            0.6123724357,
            0.5,
            0.28867513459,
            -0.20412414523,
        ],
        order: 3,
        faces: &[0, 2, 1, 3, 1, 2, 2, 0, 3, 1, 3, 0],
        normals: &[
            -0.816496580928,
            -0.471404520791,
            0.333333333334,
            0.0,
            0.942809041583,
            0.333333333333,
            0.816496580928,
            -0.471404520791,
            0.333333333334,
            0.0,
            0.0,
            -1.0,
        ],
        shear: 0.0,
        border: 0.3,
    };

    pub(super) static CUBE: Solid = Solid {
        vertices: &[
            -0.5, -0.5, -0.5, -0.5, -0.5, 0.5, -0.5, 0.5, -0.5, -0.5, 0.5, 0.5, 0.5, -0.5, -0.5, 0.5, -0.5,
            0.5, 0.5, 0.5, -0.5, 0.5, 0.5, 0.5,
        ],
        order: 4,
        faces: &[0, 1, 3, 2, 1, 5, 7, 3, 5, 4, 6, 7, 4, 0, 2, 6, 0, 4, 5, 1, 3, 7, 6, 2],
        normals: &[
            -1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, -1.0, 0.0, -1.0, 0.0, 0.0, 1.0, 0.0,
        ],
        shear: 0.3,
        border: 0.5,
    };

    pub(super) static OCTAHEDRON: Solid = Solid {
        vertices: &[
            -0.5,
            -0.28867513459472505,
            0.4082482904638664,
            0.5,
            0.28867513459472505,
            -0.4082482904638664,
            -0.5,
            0.28867513459472505,
            -0.4082482904638664,
            0.5,
            -0.28867513459472505,
            0.4082482904638664,
            0.0,
            -0.57735026918945009,
            -0.4082482904638664,
            0.0,
            0.57735026918945009,
            0.4082482904638664,
        ],
        order: 3,
        faces: &[4, 0, 2, 0, 5, 2, 0, 4, 3, 5, 0, 3, 1, 4, 2, 5, 1, 2, 4, 1, 3, 1, 5, 3],
        normals: &[
            -0.816496580928,
            -0.471404520791,
            -0.333333333334,
            -0.816496580928,
            0.471404520791,
            0.333333333334,
            0.0,
            -0.942809041583,
            0.333333333333,
            0.0,
            0.0,
            1.0,
            0.0,
            0.0,
            -1.0,
            0.0,
            0.942809041583,
            -0.333333333333,
            0.816496580928,
            -0.471404520791,
            -0.333333333334,
            0.816496580928,
            0.471404520791,
            0.333333333334,
        ],
        shear: 0.0,
        border: 0.5,
    };

    pub(super) static ICOSAHEDRON: Solid = Solid {
        vertices: &[
            0.0,
            0.57735026919,
            0.75576131408,
            0.0,
            -0.93417235896,
            0.17841104489,
            0.0,
            0.93417235896,
            -0.17841104489,
            0.0,
            -0.57735026919,
            -0.75576131408,
            -0.5,
            -0.28867513459,
            0.75576131408,
            -0.5,
            0.28867513459,
            -0.75576131408,
            0.5,
            -0.28867513459,
            0.75576131408,
            0.5,
            0.28867513459,
            -0.75576131408,
            -0.80901699437,
            0.46708617948,
            0.17841104489,
            0.80901699437,
            0.46708617948,
            0.17841104489,
            -0.80901699437,
            -0.46708617948,
            -0.17841104489,
            0.80901699437,
            -0.46708617948,
            -0.17841104489,
        ],
        order: 3,
        faces: &[
            8, 0, 2, 0, 9, 2, 1, 10, 3, 11, 1, 3, 0, 4, 6, 4, 1, 6, 5, 2, 7, 3, 5, 7, 4, 8, 10, 8, 5, 10, 9,
            6, 11, 7, 9, 11, 0, 8, 4, 9, 0, 6, 10, 1, 4, 1, 11, 6, 8, 2, 5, 2, 9, 7, 3, 10, 5, 11, 3, 7,
        ],
        normals: &[
            -0.356822089773,
            0.87267799625,
            0.333333333333,
            0.356822089773,
            0.87267799625,
            0.333333333333,
            -0.356822089773,
            -0.87267799625,
            -0.333333333333,
            0.356822089773,
            -0.87267799625,
            -0.333333333333,
            -0.0,
            0.0,
            1.0,
            0.0,
            -0.666666666667,
            0.745355992501,
            0.0,
            0.666666666667,
            -0.745355992501,
            0.0,
            0.0,
            -1.0,
            -0.934172358963,
            -0.12732200375,
            0.333333333333,
            -0.934172358963,
            0.12732200375,
            -0.333333333333,
            0.934172358963,
            -0.12732200375,
            0.333333333333,
            0.934172358963,
            0.12732200375,
            -0.333333333333,
            -0.57735026919,
            0.333333333334,
            0.745355992501,
            0.57735026919,
            0.333333333334,
            0.745355992501,
            -0.57735026919,
            -0.745355992501,
            0.333333333334,
            0.57735026919,
            -0.745355992501,
            0.333333333334,
            -0.57735026919,
            0.745355992501,
            -0.333333333334,
            0.57735026919,
            0.745355992501,
            -0.333333333334,
            -0.57735026919,
            -0.333333333334,
            -0.745355992501,
            0.57735026919,
            -0.333333333334,
            -0.745355992501,
        ],
        shear: 0.0,
        border: 0.8,
    };
}
use solids::{CUBE, ICOSAHEDRON, OCTAHEDRON, TETRAHEDRON};

const TETRAHEDRON_ID: i32 = 0;
const CUBE_ID: i32 = 1;
const OCTAHEDRON_ID: i32 = 2;
const ICOSAHEDRON_ID: i32 = 3;

static SOLIDS: [&Solid; 4] = [&TETRAHEDRON, &CUBE, &OCTAHEDRON, &ICOSAHEDRON];

const COL_BACKGROUND: usize = 0;
const COL_BORDER: usize = 1;
const COL_BLUE: usize = 2;
const NCOLOURS: usize = 3;

const LEFT: usize = 0;
const RIGHT: usize = 1;
const UP: usize = 2;
const DOWN: usize = 3;
const UP_LEFT: usize = 4;
const UP_RIGHT: usize = 5;
const DOWN_LEFT: usize = 6;
const DOWN_RIGHT: usize = 7;

const PREFERRED_GRID_SCALE: i32 = 48;
const ROLLTIME: f32 = 0.13;

fn sq(x: f32) -> f32 {
    x * x
}

/// Multiplies the vector `a` by the 3x3 matrix `m` (stored by columns).
fn matmul(m: &[f32; 9], a: &mut [f32]) {
    let (xx, yy, zz) = (a[0], a[1], a[2]);
    a[0] = m[0] * xx + m[3] * yy + m[6] * zz;
    a[1] = m[1] * xx + m[4] * yy + m[7] * zz;
    a[2] = m[2] * xx + m[5] * yy + m[8] * zz;
}

/// One square or triangle of the grid.
#[derive(Clone)]
struct GridSquare {
    /// The centre.
    x: f32,
    y: f32,
    npoints: usize,
    /// x,y for each corner.
    points: [f32; 8],
    /// For each direction, a bit mask of the two corners on the edge the
    /// solid rolls over; 0 if it cannot roll that way.
    directions: [i32; 8],
    /// Whether the solid sits on this square upside down (a triangle that
    /// points down).
    flip: bool,
    /// Which face of a tetrahedron can land here.
    tetra_class: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    solid: i32,
    /// For a square grid, the width and height. Otherwise the grid is a
    /// hexagon whose top side and two lower diagonals have length d1 and
    /// whose other three sides have length d2 (so d1 == d2 is a regular
    /// hexagon and d2 == 0 a triangle).
    d1: i32,
    d2: i32,
}

impl Params {
    fn solid(&self) -> &'static Solid {
        SOLIDS[self.solid as usize]
    }

    /// How many classes of squares there are, such that a face only ever
    /// lands on squares of one class.
    fn nclasses(&self) -> usize {
        match self.solid {
            TETRAHEDRON_ID => 4,
            OCTAHEDRON_ID => 2,
            _ => 1,
        }
    }

    fn class_of(&self, sq: &GridSquare) -> usize {
        match self.nclasses() {
            4 => sq.tetra_class as usize,
            2 => sq.flip as usize,
            _ => 0,
        }
    }
}

#[derive(Clone)]
pub struct State {
    params: Params,
    solid: &'static Solid,
    /// Whether each face is blue.
    facecolours: Vec<bool>,
    grid: Rc<Vec<GridSquare>>,
    /// Whether each grid square is blue.
    blue: Vec<bool>,
    /// The square the solid is on.
    current: usize,
    /// Two corners of the square rolled from, and the vertices of the
    /// solid that stay on them during the roll.
    sgkey: [usize; 2],
    spkey: [usize; 2],
    /// The same for the square the solid is on, for drawing it at rest.
    dgkey: [usize; 2],
    dpkey: [usize; 2],
    previous: usize,
    /// The angle of the last roll.
    angle: f32,
    /// The move count at completion; 0 until then.
    completed: i32,
    movecount: i32,
}

pub struct DrawState {
    gridscale: f32,
    /// The pixel position of the grid's origin.
    ox: i32,
    oy: i32,
}

/// Calls `callback` for every square of the grid, in a fixed order.
fn enum_grid_squares(params: &Params, mut callback: impl FnMut(&GridSquare)) {
    if params.solid().order == 4 {
        for y in 0..params.d2 {
            for x in 0..params.d1 {
                let (fx, fy) = (x as f32, y as f32);
                callback(&GridSquare {
                    x: fx,
                    y: fy,
                    npoints: 4,
                    points: [fx - 0.5, fy - 0.5, fx - 0.5, fy + 0.5, fx + 0.5, fy + 0.5, fx + 0.5, fy - 0.5],
                    // Left is corners 0,1; right 2,3; up 0,3; down 1,2.
                    // A square has no diagonals.
                    directions: [0x03, 0x0C, 0x09, 0x06, 0, 0, 0, 0],
                    flip: false,
                    tetra_class: 0,
                });
            }
        }
    } else {
        let theight = (1.7320508075688772_f64 / 2.0) as f32;
        let mut firstix = -1;

        for row in 0..params.d1.wrapping_add(params.d2) {
            let (other, rowlen) =
                if row < params.d2 { (1, row + params.d1) } else { (-1, 2 * params.d2 + params.d1 - row) };

            // `rowlen` triangles pointing down.
            for i in 0..rowlen {
                let mut ix = 2 * i - (rowlen - 1);
                let x = ix as f32 * 0.5;
                let y = theight * row as f32;

                // Left is corners 0,1; right 1,2; up 0,2. Both upward
                // diagonals go up, and the downward ones left and right.
                let (left, right, up) = (0x03, 0x06, 0x05);

                if firstix < 0 {
                    firstix = ix & 3;
                }
                ix -= firstix;

                callback(&GridSquare {
                    x,
                    y: y + theight / 3.0,
                    npoints: 3,
                    points: [x - 0.5, y, x, y + theight, x + 0.5, y, 0.0, 0.0],
                    directions: [left, right, up, 0, up, up, left, right],
                    flip: true,
                    tetra_class: ((row + (ix & 1)) & 2) ^ (ix & 3),
                });
            }

            // `rowlen + other` triangles pointing up.
            for i in 0..rowlen + other {
                let mut ix = 2 * i - (rowlen + other - 1);
                let x = ix as f32 * 0.5;
                let y = theight * row as f32;

                // Left is corners 1,2; right 0,1; down 0,2. Both downward
                // diagonals go down, and the upward ones left and right.
                let (left, right, down) = (0x06, 0x03, 0x05);

                if firstix < 0 {
                    firstix = (ix - 1) & 3;
                }
                ix -= firstix;

                callback(&GridSquare {
                    x,
                    y: y + 2.0 * theight / 3.0,
                    npoints: 3,
                    points: [x + 0.5, y + theight, x, y, x - 0.5, y + theight, 0.0, 0.0],
                    directions: [left, right, 0, down, left, right, down, down],
                    flip: false,
                    tetra_class: ((row + (ix & 1)) & 2) ^ (ix & 3),
                });
            }
        }
    }
}

/// The number of squares in the grid.
fn grid_area(d1: i32, d2: i32, order: usize) -> i32 {
    if order == 4 {
        d1 * d2
    } else {
        // A side-d1 triangle of d1^2 small triangles, a side-d2 one of
        // d2^2, and two d1 by d2 parallelograms of two triangles a cell.
        d1 * d1 + d2 * d2 + 4 * d1 * d2
    }
}

/// The face the solid rests on.
fn lowest_face(solid: &Solid) -> usize {
    let mut best = 0;
    let mut zmin = 0.0f32;
    for i in 0..solid.nfaces() {
        let mut z = 0.0f32;
        for j in 0..solid.order {
            z += solid.vertices[solid.faces[i * solid.order + j] * 3 + 2];
        }
        if i == 0 || zmin > z {
            zmin = z;
            best = i;
        }
    }
    best
}

/// Finds, for each corner of the square, the vertex of the solid sitting
/// on it. Fails unless the solid's bottom face fits the square exactly.
fn align_poly(vertices: &[f32], sq_: &GridSquare) -> Option<[usize; 4]> {
    let flip = if sq_.flip { -1.0f32 } else { 1.0 };
    let nvertices = vertices.len() / 3;

    // The lowest z coordinate in the solid.
    let mut zmin = 0.0f32;
    for i in 0..nvertices {
        if zmin > vertices[i * 3 + 2] {
            zmin = vertices[i * 3 + 2];
        }
    }

    // Each corner needs exactly one vertex with the same x and y (relative
    // to the centre of the square) at that height, near enough.
    let mut pkey = [0; 4];
    for j in 0..sq_.npoints {
        let mut matches = 0;
        let mut index = None;
        for i in 0..nvertices {
            let mut dist = 0.0f32;
            dist += sq(vertices[i * 3] * flip - sq_.points[j * 2] + sq_.x);
            dist += sq(vertices[i * 3 + 1] * flip - sq_.points[j * 2 + 1] + sq_.y);
            dist += sq(vertices[i * 3 + 2] - zmin);
            if dist < 0.1 {
                matches += 1;
                index = Some(i);
            }
        }
        if matches != 1 {
            return None;
        }
        pkey[j] = index?;
    }
    Some(pkey)
}

/// A solid that has been turned: its own vertices and normals, and the
/// rest from the solid it started as.
struct Poly {
    solid: &'static Solid,
    vertices: [f32; MAXVERTICES * 3],
    normals: [f32; MAXFACES * 3],
}

impl Poly {
    fn vertices(&self) -> &[f32] {
        &self.vertices[..self.solid.vertices.len()]
    }

    /// Turns the solid upside down about the vertical axis, as it sits on
    /// a triangle that points down.
    fn flip(&mut self, flip: bool) {
        if flip {
            for i in 0..self.solid.nvertices() {
                self.vertices[i * 3] *= -1.0;
                self.vertices[i * 3 + 1] *= -1.0;
            }
            for i in 0..self.solid.nfaces() {
                self.normals[i * 3] *= -1.0;
                self.normals[i * 3 + 1] *= -1.0;
            }
        }
    }
}

/// Rotates the solid by `angle` about the edge between vertices `key0`
/// and `key1`.
fn transform_poly(solid: &'static Solid, flip: bool, key0: usize, key1: usize, angle: f32) -> Poly {
    let mut ret = Poly { solid, vertices: [0.0; MAXVERTICES * 3], normals: [0.0; MAXFACES * 3] };
    ret.vertices[..solid.vertices.len()].copy_from_slice(solid.vertices);
    ret.normals[..solid.normals.len()].copy_from_slice(solid.normals);

    ret.flip(flip);

    // Rotate about the z axis to bring the two vertices level, then about
    // the x axis, then back again.
    let vx = ret.vertices[key1 * 3] - ret.vertices[key0 * 3];
    let vy = ret.vertices[key1 * 3 + 1] - ret.vertices[key0 * 3 + 1];
    assert!(sq(vx * vx + vy * vy - 1.0) < 0.1);

    let vmatrix = [vx, -vy, 0.0, vy, vx, 0.0, 0.0, 0.0, 1.0];

    let ax = unsafe { sys::cosf(angle) };
    let ay = unsafe { sys::sinf(angle) };
    let amatrix = [1.0, 0.0, 0.0, 0.0, ax, -ay, 0.0, ay, ax];

    let mut vmatrix2 = vmatrix;
    vmatrix2[1] = vy;
    vmatrix2[3] = -vy;

    for v in ret.vertices[..solid.vertices.len()].chunks_exact_mut(3) {
        matmul(&vmatrix, v);
        matmul(&amatrix, v);
        matmul(&vmatrix2, v);
    }
    for n in ret.normals[..solid.normals.len()].chunks_exact_mut(3) {
        matmul(&vmatrix, n);
        matmul(&amatrix, n);
        matmul(&vmatrix2, n);
    }

    ret
}

/// Where a roll in `direction` goes: the two corners of the current
/// square on the edge rolled over, and the square beyond it.
fn find_move_dest(from: &State, direction: usize) -> Option<([usize; 2], usize)> {
    let here = &from.grid[from.current];

    let mask = here.directions[direction];
    if mask == 0 {
        return None;
    }
    let mut points = [0.0f32; 4];
    let mut skey = [0; 2];
    let mut j = 0;
    for i in 0..here.npoints {
        if mask & (1 << i) != 0 {
            points[j * 2] = here.points[i * 2];
            points[j * 2 + 1] = here.points[i * 2 + 1];
            skey[j] = i;
            j += 1;
        }
    }
    assert!(j == 2);

    // The destination is the other square with those two corners.
    let dest = from.grid.iter().enumerate().position(|(i, there)| {
        if i == from.current {
            return false;
        }
        let mut matches = 0;
        for j in 0..there.npoints {
            let (px, py) = (there.points[j * 2], there.points[j * 2 + 1]);
            if sq(px - points[0]) + sq(py - points[1]) < 0.1 {
                matches += 1;
            }
            if sq(px - points[2]) + sq(py - points[3]) < 0.1 {
                matches += 1;
            }
        }
        matches == 2
    })?;

    Some((skey, dest))
}

/// The extent of a set of grid squares.
struct BBox {
    l: f32,
    r: f32,
    u: f32,
    d: f32,
}

impl BBox {
    /// A box that any real square will extend.
    fn empty(params: &Params) -> BBox {
        let far = 2.0 * params.d1.wrapping_add(params.d2) as f32;
        BBox { l: far, r: -far, u: far, d: -far }
    }

    fn add(&mut self, sq: &GridSquare) {
        for i in 0..sq.npoints {
            let (x, y) = (sq.points[i * 2], sq.points[i * 2 + 1]);
            if self.l > x {
                self.l = x;
            }
            if self.r < x {
                self.r = x;
            }
            if self.u > y {
                self.u = y;
            }
            if self.d < y {
                self.d = y;
            }
        }
    }

    fn of_grid(params: &Params) -> BBox {
        let mut bb = BBox::empty(params);
        enum_grid_squares(params, |sq| bb.add(sq));
        bb
    }

    /// The size in pixels at grid scale `gs`.
    fn size(&self, gs: f32, solid: &Solid) -> (i32, i32) {
        (
            ((self.r - self.l + 2.0 * solid.border) * gs) as i32,
            ((self.d - self.u + 2.0 * solid.border) * gs) as i32,
        )
    }
}

pub struct Cube;

impl Game for Cube {
    type Params = Params;
    type State = State;
    type Ui = ();
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Cube";
    const WINHELP_TOPIC: &'static CStr = c"games.cube";
    const HTMLHELP_TOPIC: &'static CStr = c"cube";
    const CAN_SOLVE: bool = false;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = PREFERRED_GRID_SCALE;
    const WANTS_STATUSBAR: bool = true;

    fn default_params() -> Params {
        Params { solid: CUBE_ID, d1: 4, d2: 4 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let (name, solid, d1, d2) = match i {
            0 => ("Cube", CUBE_ID, 4, 4),
            1 => ("Tetrahedron", TETRAHEDRON_ID, 1, 2),
            2 => ("Octahedron", OCTAHEDRON_ID, 2, 2),
            3 => ("Icosahedron", ICOSAHEDRON_ID, 3, 3),
            _ => return None,
        };
        Some((String::from(name), Params { solid, d1, d2 }))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;
        let solid = match p.first() {
            Some(b't') => Some(TETRAHEDRON_ID),
            Some(b'c') => Some(CUBE_ID),
            Some(b'o') => Some(OCTAHEDRON_ID),
            Some(b'i') => Some(ICOSAHEDRON_ID),
            _ => None,
        };
        if let Some(solid) = solid {
            params.solid = solid;
            p = &p[1..];
        }
        params.d1 = atoi(p);
        params.d2 = params.d1;
        p = &p[digits(p)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            params.d2 = atoi(rest);
        }
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        assert!((0..4).contains(&params.solid));
        format!("{}{}x{}", b"tcoi"[params.solid as usize] as char, params.d1, params.d2)
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Choices {
                name: c"Type of solid",
                kw: None,
                names: c":Tetrahedron:Cube:Octahedron:Icosahedron",
                kws: None,
                selected: params.solid,
            },
            ConfigItem::String { name: c"Width / top", kw: None, value: format!("{}", params.d1) },
            ConfigItem::String { name: c"Height / bottom", kw: None, value: format!("{}", params.d2) },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { solid: cfg.choice(0), d1: atoi(cfg.string(1)), d2: atoi(cfg.string(2)) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.solid < 0 || params.solid as usize >= SOLIDS.len() {
            return Some(c"Unrecognised solid type");
        }
        let solid = params.solid();
        let (d1, d2) = (params.d1, params.d2);

        if d1 < 0 || d2 < 0 {
            return Some(c"Grid dimensions may not be negative");
        }

        if solid.order == 4 {
            if d1 <= 1 || d2 <= 1 {
                return Some(c"Both grid dimensions must be greater than one");
            }
            if d2 > i32::MAX / d1 {
                return Some(c"Grid area must not be unreasonably large");
            }
        } else {
            if d1 <= 0 && d2 <= 0 {
                return Some(c"At least one grid dimension must be greater than zero");
            }
            // Whether d1^2 + d2^2 + 4 d1 d2 overflows, without overflowing:
            // first d1^2 on its own, then d2^2 against the room left above
            // d1^2. After that both are below the square root of the
            // limit, so their product is safe to compare with what is left.
            if (d1 > 0 && d1 > i32::MAX / d1)
                || (d2 > 0 && d2 > (i32::MAX - d1 * d1) / d2)
                || (d2 > 0 && d1 * d2 > (i32::MAX - d1 * d1 - d2 * d2) / d2)
            {
                return Some(c"Grid area must not be unreasonably large");
            }
        }

        let nclasses = params.nclasses();
        let mut classes = [0usize; 4];
        enum_grid_squares(params, |sq| classes[params.class_of(sq)] += 1);

        if classes[..nclasses].iter().any(|&n| n < solid.nfaces() / nclasses) {
            return Some(c"Not enough grid space to place all blue faces");
        }
        if grid_area(d1, d2, solid.order) < solid.nfaces() as i32 + 1 {
            return Some(c"Not enough space to place the solid on an empty square");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let solid = params.solid();
        let area = grid_area(params.d1, params.d2, solid.order) as usize;
        let nclasses = params.nclasses();

        // The squares of each class. A tetrahedron has a class for each
        // face and an octahedron two; the others have one.
        let mut classes: [Vec<usize>; 4] = Default::default();
        let mut squareindex = 0;
        enum_grid_squares(params, |sq| {
            classes[params.class_of(sq)].push(squareindex);
            squareindex += 1;
        });

        let facesperclass = solid.nfaces() / nclasses;
        assert!(classes[..nclasses].iter().all(|c| c.len() >= facesperclass));
        assert!(squareindex == area);

        // Choose that many blue squares in each class.
        let mut flags = vec![false; area];
        for class in &mut classes[..nclasses] {
            for _ in 0..facesperclass {
                let n = rs.upto(class.len() as _) as usize;
                let square = class.remove(n);
                assert!(!flags[square]);
                flags[square] = true;
            }
        }

        // Encode them in hex, four squares to a digit, and list the
        // squares that are not blue.
        let mut desc = String::with_capacity(area / 4 + 40);
        let mut free = Vec::new();
        let (mut j, mut k) = (0, 8);
        for (i, &blue) in flags.iter().enumerate() {
            if blue {
                j |= k;
            } else {
                free.push(i);
            }
            k >>= 1;
            if k == 0 {
                desc.push(b"0123456789ABCDEF"[j] as char);
                k = 8;
                j = 0;
            }
        }
        if k != 8 {
            desc.push(b"0123456789ABCDEF"[j] as char);
        }

        // The solid starts on one of the others.
        let start = free[rs.upto(free.len() as _) as usize];
        desc.push_str(&format!(",{start}"));

        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let area = grid_area(params.d1, params.d2, params.solid().order);
        let ndigits = ((area + 3) / 4) as usize;

        if desc.len() < ndigits || !desc[..ndigits].iter().all(|c| c.is_ascii_hexdigit()) {
            return Some(c"Not enough hex digits at start of string");
        }
        if desc.get(ndigits) != Some(&b',') {
            return Some(c"Expected ',' after hex digits");
        }
        let number = &desc[ndigits + 1..];
        if number.is_empty() || !number.iter().all(|c| c.is_ascii_digit()) {
            return Some(c"Expected decimal integer after ','");
        }
        None
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        (Vec::new(), ffi::ANDROID_ARROWS_ONLY)
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let solid = params.solid();
        let area = grid_area(params.d1, params.d2, solid.order) as usize;

        let mut grid = Vec::with_capacity(area);
        enum_grid_squares(params, |sq| grid.push(sq.clone()));
        assert!(grid.len() == area);

        // The blue squares, four to a hex digit, then where the solid is.
        let mut blue = vec![false; area];
        let mut p = 0;
        let (mut j, mut v) = (8, 0);
        for square in blue.iter_mut() {
            if j == 8 {
                let c = desc.get(p).copied().unwrap_or(0);
                p += 1;
                v = match c {
                    b'0'..=b'9' => c - b'0',
                    b'A'..=b'F' => c - b'A' + 10,
                    b'a'..=b'f' => c - b'a' + 10,
                    _ => break,
                };
            }
            if v & j != 0 {
                *square = true;
            }
            j >>= 1;
            if j == 0 {
                j = 8;
            }
        }
        if desc.get(p) == Some(&b',') {
            p += 1;
        }
        let mut current = atoi(desc.get(p..).unwrap_or(b""));
        if current < 0 || current as usize >= area {
            current = 0; // got to do something
        }
        let current = current as usize;

        // Put the solid on its square.
        let pkey = align_poly(solid.vertices, &grid[current]).expect("the solid fits its starting square");
        let key = [pkey[0], pkey[1]];

        State {
            params: params.clone(),
            solid,
            facecolours: vec![false; solid.nfaces()],
            grid: Rc::new(grid),
            blue,
            current,
            // Only used while a roll is animated, and there has been none
            // yet. (The C leaves half of this uninitialised.)
            sgkey: [0, 1],
            spkey: key,
            dgkey: [0, 1],
            dpkey: key,
            previous: current,
            angle: 0.0,
            completed: 0,
            movecount: 0,
        }
    }

    fn new_ui(_state: Option<&State>) {}

    fn changed_state(_ui: &mut (), old: Option<&State>, new: &State) -> bool {
        new.completed != 0 && old.is_some_and(|old| old.completed == 0)
    }

    fn interpret_move(
        state: &State,
        _ui: &mut (),
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let button = button & (!ffi::MOD_MASK | ffi::MOD_NUM_KEYPAD);
        let keypad = |c: u8| button == (ffi::MOD_NUM_KEYPAD | c as i32);
        let here = &state.grid[state.current];

        // Moves are made with the cursor keys or the numeric keypad, or
        // by clicking, which rolls the solid towards the pointer.
        let mut direction = if button == ffi::CURSOR_UP || keypad(b'8') {
            UP
        } else if button == ffi::CURSOR_DOWN || keypad(b'2') {
            DOWN
        } else if button == ffi::CURSOR_LEFT || keypad(b'4') {
            LEFT
        } else if button == ffi::CURSOR_RIGHT || keypad(b'6') {
            RIGHT
        } else if keypad(b'7') {
            UP_LEFT
        } else if keypad(b'1') {
            DOWN_LEFT
        } else if keypad(b'9') {
            UP_RIGHT
        } else if keypad(b'3') {
            DOWN_RIGHT
        } else if button == ffi::LEFT_BUTTON {
            let Some(ds) = ds else { return Move::Unused };

            // The bearing of the click from the centre of the square.
            let cx = (here.x * ds.gridscale) as i32 + ds.ox;
            let cy = (here.y * ds.gridscale) as i32 + ds.oy;

            if x == cx && y == cy {
                return Move::NoEffect; // clicked in the exact centre
            }

            // y grows downwards, so this is measured clockwise from the
            // x axis.
            let angle = unsafe { sys::atan2(y.wrapping_sub(cy) as f64, x.wrapping_sub(cx) as f64) };
            let abs = if angle < 0.0 { -angle } else { angle };

            if here.npoints == 4 {
                // A square: divide at the 45 degree points.
                if abs > 3.0 * PI / 4.0 {
                    LEFT
                } else if abs < PI / 4.0 {
                    RIGHT
                } else if angle > 0.0 {
                    DOWN
                } else {
                    UP
                }
            } else if here.directions[UP] == 0 {
                // A triangle pointing up: three arcs of 120 degrees.
                if angle < -PI / 2.0 || angle > 5.0 * PI / 6.0 {
                    LEFT
                } else if angle > PI / 6.0 {
                    DOWN
                } else {
                    RIGHT
                }
            } else {
                // A triangle pointing down: the same the other way up.
                assert!(here.directions[DOWN] == 0);
                if angle > PI / 2.0 || angle < -5.0 * PI / 6.0 {
                    LEFT
                } else if angle < -PI / 6.0 {
                    UP
                } else {
                    RIGHT
                }
            }
        } else {
            return Move::Unused;
        };

        let mask = here.directions[direction];
        if mask == 0 {
            return Move::NoEffect;
        }

        // A diagonal is the same as one of the orthogonal directions.
        if direction > DOWN {
            direction = (LEFT..=DOWN).find(|&i| here.directions[i] == mask).unwrap();
        }

        if find_move_dest(state, direction).is_none() {
            return Move::NoEffect;
        }

        Move::Make(String::from(match direction {
            LEFT => "L",
            RIGHT => "R",
            UP => "U",
            _ => "D",
        }))
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let direction = match mv.first()? {
            b'L' => LEFT,
            b'R' => RIGHT,
            b'U' => UP,
            b'D' => DOWN,
            _ => return None,
        };
        let solid = from.solid;
        let here = &from.grid[from.current];

        // The square to roll to, and the two corners that stay put.
        let (skey, dest) = find_move_dest(from, direction)?;
        let there = &from.grid[dest];

        let mut ret = from.clone();
        ret.current = dest;

        // The vertices of the solid on those two corners.
        let all_pkey = align_poly(solid.vertices, here).expect("the solid fits the square it is on");
        let pkey = [all_pkey[skey[0]], all_pkey[skey[1]]];

        // The angle to turn through, from the normals of the two faces
        // that share those vertices.
        let mut angle = {
            let mut f = [0; 2];
            let mut nf = 0;
            for i in 0..solid.nfaces() {
                let face = &solid.faces[i * solid.order..(i + 1) * solid.order];
                if face.iter().filter(|&&v| v == pkey[0] || v == pkey[1]).count() == 2 {
                    assert!(nf < 2);
                    f[nf] = i;
                    nf += 1;
                }
            }
            assert!(nf == 2);

            let mut dp = 0.0f32;
            for i in 0..3 {
                dp += solid.normals[f[0] * 3 + i] * solid.normals[f[1] * 3 + i];
            }
            unsafe { sys::acosf(dp) }
        };

        // Whether it is that angle or its negative is settled by trying
        // both and seeing which lands the solid squarely. For a cube both
        // do, so there the sign simply depends on the direction, as found
        // by trial and error upstream.
        if solid.order == 4 && direction == UP {
            angle = -angle;
        }
        let turned = |angle: f32| {
            let mut poly = transform_poly(solid, here.flip, pkey[0], pkey[1], angle);
            poly.flip(there.flip);
            align_poly(poly.vertices(), there).map(|_| poly)
        };
        let poly = match turned(angle) {
            Some(poly) => poly,
            None => {
                angle = -angle;
                turned(angle).expect("the solid lands on the next square")
            }
        };

        // The turned solid is the original with its faces permuted; match
        // up the normals to move the colours round.
        let mut newcolours = vec![false; solid.nfaces()];
        for (i, colour) in newcolours.iter_mut().enumerate() {
            let mut nmatch = 0;
            for j in 0..solid.nfaces() {
                let mut dist = 0.0f32;
                for k in 0..3 {
                    dist += sq(poly.normals[j * 3 + k] - solid.normals[i * 3 + k]);
                }
                if sq(dist - 0.0) < 0.1 {
                    nmatch += 1;
                    *colour = ret.facecolours[j];
                }
            }
            assert!(nmatch == 1);
        }
        ret.facecolours = newcolours;

        ret.movecount += 1;

        // Swap colours between the bottom face and the square landed on.
        // Not once the game is complete: then the all-blue solid can be
        // rolled around as a small reward.
        if ret.completed == 0 {
            let i = lowest_face(solid);
            core::mem::swap(&mut ret.facecolours[i], &mut ret.blue[dest]);

            if ret.facecolours.iter().all(|&c| c) {
                ret.completed = ret.movecount;
            }
        }

        // Key points for drawing the solid at rest, and for the roll.
        let rest = align_poly(solid.vertices, there).expect("the solid fits the square it rolled to");
        ret.dpkey = [rest[0], rest[1]];
        ret.dgkey = [0, 1];
        ret.spkey = pkey;
        ret.sgkey = skey;
        ret.previous = from.current;
        ret.angle = angle;

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&()>) -> (i32, i32) {
        BBox::of_grid(params).size(tilesize as f32, params.solid())
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, params: &Params, tilesize: i32) {
        let bb = BBox::of_grid(params);
        let border = params.solid().border;
        ds.gridscale = tilesize as f32;
        ds.ox = (-(bb.l - border) * ds.gridscale) as i32;
        ds.oy = (-(bb.u - border) * ds.gridscale) as i32;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        ret[3 * COL_BACKGROUND..3 * COL_BACKGROUND + 3].copy_from_slice(&fe.default_colour());
        ret[3 * COL_BORDER..3 * COL_BORDER + 3].copy_from_slice(&[0.0, 0.0, 0.0]);
        ret[3 * COL_BLUE..3 * COL_BLUE + 3].copy_from_slice(&[0.0, 0.0, 1.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, _state: &State) -> DrawState {
        // The scale is not decided yet.
        DrawState { gridscale: 0.0, ox: 0, oy: 0 }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        old: Option<&State>,
        state: &State,
        dir: i32,
        _ui: &(),
        anim_time: f32,
        _flash_time: f32,
    ) {
        let gs = ds.gridscale;
        let (width, height) = BBox::of_grid(&state.params).size(gs, state.solid);

        dr.rect(0, 0, width, height, COL_BACKGROUND as i32);

        // For an undo, swap the states and run the roll backwards.
        let (old, state, anim_time) = if dir < 0 {
            (Some(state), old.expect("an undo has a state to return from"), ROLLTIME - anim_time)
        } else {
            (old, state, anim_time)
        };

        // The solid is drawn part of the way through the roll that led to
        // `state`, on the grid as it was before.
        let (angle, square, pkey, gkey, state) = match old {
            None => (0.0, state.current, state.dpkey, state.dgkey, state),
            Some(old) => (state.angle * anim_time / ROLLTIME, state.previous, state.spkey, state.sgkey, old),
        };

        for (i, sq) in state.grid.iter().enumerate() {
            let mut coords = [0; 8];
            for j in 0..sq.npoints {
                coords[2 * j] = (sq.points[2 * j] * gs) as i32 + ds.ox;
                coords[2 * j + 1] = (sq.points[2 * j + 1] * gs) as i32 + ds.oy;
            }
            dr.polygon(
                &coords[..2 * sq.npoints],
                if state.blue[i] { COL_BLUE } else { COL_BACKGROUND } as i32,
                COL_BORDER as i32,
            );
        }

        let here = &state.grid[square];
        let mut poly = transform_poly(state.solid, here.flip, pkey[0], pkey[1], angle);
        let solid = poly.solid;

        // Move it so that its two key vertices are on the two key corners
        // of the square.
        let mut t = [0.0f32; 3];
        for (i, t) in t.iter_mut().enumerate() {
            let mut tc = 0.0f32;
            for j in 0..2 {
                let grid_coord = if i < 2 { here.points[gkey[j] * 2 + i] } else { 0.0 };
                tc += grid_coord - poly.vertices[pkey[j] * 3 + i];
            }
            *t = tc / 2.0;
        }
        for v in poly.vertices[..solid.vertices.len()].chunks_exact_mut(3) {
            for j in 0..3 {
                v[j] += t[j];
            }
        }

        for i in 0..solid.nfaces() {
            let mut points = [0.0f32; 8];
            let mut coords = [0; 8];

            for j in 0..solid.order {
                let f = solid.faces[i * solid.order + j];
                points[j * 2] = poly.vertices[f * 3] - poly.vertices[f * 3 + 2] * solid.shear;
                points[j * 2 + 1] = poly.vertices[f * 3 + 1] - poly.vertices[f * 3 + 2] * solid.shear;
            }
            for j in 0..solid.order {
                coords[j * 2] = unsafe { sys::floorf(points[j * 2] * gs) } as i32 + ds.ox;
                coords[j * 2 + 1] = unsafe { sys::floorf(points[j * 2 + 1] * gs) } as i32 + ds.oy;
            }

            // A face whose corners run anticlockwise is facing away. For
            // these simple shapes it is enough to see which way the
            // outline turns at its second corner.
            let (v1x, v1y) = (points[2] - points[0], points[3] - points[1]);
            let (v2x, v2y) = (points[4] - points[2], points[5] - points[3]);
            let dp = v1x * v2y - v1y * v2x;
            if dp <= 0.0 {
                continue;
            }

            dr.polygon(
                &coords[..2 * solid.order],
                if state.facecolours[i] { COL_BLUE } else { COL_BACKGROUND } as i32,
                COL_BORDER as i32,
            );
        }

        dr.update(0, 0, width, height);

        let status = if state.completed != 0 {
            format!("COMPLETED! Moves: {}", state.completed)
        } else {
            format!("Moves: {}", state.movecount)
        };
        dr.status_bar(&status);
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut ()) -> f32 {
        ROLLTIME
    }

    fn flash_length(_old: &State, _new: &State, _dir: i32, _ui: &mut ()) -> f32 {
        0.0
    }

    fn cursor_location(
        _ui: &(),
        ds: &DrawState,
        state: &State,
        params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        let mut bb = BBox::empty(params);
        bb.add(&state.grid[state.current]);
        Some((
            (bb.l * ds.gridscale) as i32 + ds.ox,
            (bb.u * ds.gridscale) as i32 + ds.oy,
            ((bb.r - bb.l) * ds.gridscale) as i32,
            ((bb.d - bb.u) * ds.gridscale) as i32,
        ))
    }

    fn status(state: &State) -> i32 {
        (state.completed != 0) as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &(), ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::phrase;
    let solid = state.solid;
    let square_grid = solid.order == 4;
    if square_grid {
        board.grid(state.params.d2, state.params.d1);
    }
    let faces = state.facecolours.len();
    let blue_faces = state.facecolours.iter().filter(|&&b| b).count();
    for (i, sq_) in state.grid.iter().enumerate() {
        let here = i == state.current;
        let text = phrase(&[
            if state.blue[i] { "blue" } else { "plain" },
            &if here {
                format!(
                    "the solid is here, {blue_faces} of its {faces} faces blue, the face underneath {}",
                    if state.facecolours[lowest_face(solid)] { "blue" } else { "plain" }
                )
            } else {
                String::new()
            },
        ]);
        let (mut x0, mut y0, mut x1, mut y1) = (i32::MAX, i32::MAX, i32::MIN, i32::MIN);
        for p in sq_.points[..sq_.npoints * 2].chunks(2) {
            let (x, y) = ((p[0] * ds.gridscale) as i32 + ds.ox, (p[1] * ds.gridscale) as i32 + ds.oy);
            (x0, y0, x1, y1) = (x0.min(x), y0.min(y), x1.max(x), y1.max(y));
        }
        let item = board.thing(i as i32, (x0, y0, x1 - x0, y1 - y0), text);
        if square_grid {
            item.place(i as i32 / state.params.d1, i as i32 % state.params.d1);
        }
        if here {
            for (direction, name, key) in [
                (UP, "Roll up", ffi::CURSOR_UP),
                (DOWN, "Roll down", ffi::CURSOR_DOWN),
                (LEFT, "Roll left", ffi::CURSOR_LEFT),
                (RIGHT, "Roll right", ffi::CURSOR_RIGHT),
            ] {
                if find_move_dest(state, direction).is_some() {
                    item.key(name, key);
                }
            }
        }
    }
}

pub static DESCRIBER: crate::describe::Describer = crate::describer!(c"Cube", State, DrawState, (), describe);

crate::export_game!(cube, Cube);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{compare, Session};
    use std::collections::{HashSet, VecDeque};

    extern "C" {
        /// The original C implementation.
        static cref_cube: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_cube) }
    }

    fn params(text: &str) -> Params {
        let mut p = Cube::default_params();
        Cube::decode_params(&mut p, text.as_bytes());
        p
    }

    fn check(text: &str) -> Option<&'static str> {
        Cube::validate_params(&params(text), true).map(|e| e.to_str().unwrap())
    }

    fn new_game(text: &str, seed: &str) -> State {
        let p = params(text);
        assert_eq!(check(text), None);
        let mut rs = RandomState::new(seed.as_bytes());
        let desc = Cube::new_desc(&p, &mut rs, false).desc;
        assert_eq!(Cube::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Cube::new_game(&p, desc.as_bytes())
    }

    fn grid(text: &str) -> Vec<GridSquare> {
        let mut squares = Vec::new();
        enum_grid_squares(&params(text), |sq| squares.push(sq.clone()));
        squares
    }

    const KEYPAD: [u8; 8] = *b"12346789";

    #[test]
    fn matches_c_on_presets() {
        for text in [None, Some("t1x2"), Some("o2x2"), Some("i3x3")] {
            for seed in 0..8 {
                compare(c(), &cube, text, &format!("seed{seed}"), seed, 200, "");
            }
        }
    }

    #[test]
    fn matches_c_on_other_grids() {
        for text in [
            "c2x4", "c7x2", "c3x3", "c9x5", "t2x1", "t2x2", "t0x4", "t3x0", "t4x1", "o1x3", "o3x1", "o0x4",
            "o4x0", "o3x3", "i2x4", "i4x2", "i0x6", "i5x0", "i4x4",
        ] {
            for seed in 0..4 {
                compare(c(), &cube, Some(text), &format!("odd{seed}"), seed, 160, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_grids() {
        for text in ["c40x30", "t12x12", "o15x9", "i14x14"] {
            compare(c(), &cube, Some(text), "big", 1, 60, "");
        }
    }

    #[test]
    fn matches_c_on_long_rolls_with_the_keypad() {
        // Every direction including the diagonals, with an undo now and
        // then, which rolls the solid backwards.
        for (text, seed) in
            [("c4x4", "a"), ("t1x2", "b"), ("t3x2", "c"), ("o2x2", "d"), ("i3x3", "e"), ("o1x4", "f")]
        {
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(text), seed);
                let mut lcg = 2024u32;
                for step in 0..400 {
                    lcg = lcg.wrapping_mul(1103515245).wrapping_add(12345);
                    let r = (lcg >> 16) as usize;
                    if step % 37 == 36 {
                        s.key(0, 0, b'u' as i32);
                    } else if r.is_multiple_of(5) {
                        let arrows = [ffi::CURSOR_UP, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_RIGHT];
                        s.key(0, 0, arrows[(r / 5) % 4]);
                    } else {
                        s.key(0, 0, ffi::MOD_NUM_KEYPAD | KEYPAD[(r / 5) % 8] as i32);
                    }
                }
                (s.status(), s.transcript())
            };
            let (c_run, r_run) = (run(c()), run(&cube));
            assert!(c_run == r_run, "{text}: transcripts differ");
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, encoded) in [
            ("c4x4", "c4x4"),
            ("t1x2", "t1x2"),
            ("o2", "o2x2"),
            ("i3x5", "i3x5"),
            ("7x3", "c7x3"),
            ("t0x4", "t0x4"),
        ] {
            assert_eq!(Cube::encode_params(&params(text), true), encoded);
            assert_eq!(Cube::encode_params(&params(text), false), encoded);
        }
        // With no letter the solid stays as it was.
        let mut p = params("i3x3");
        Cube::decode_params(&mut p, b"5x6");
        assert_eq!(Cube::encode_params(&p, true), "i5x6");
    }

    #[test]
    fn presets_are_one_of_each_solid() {
        let names: Vec<String> = (0..4).map(|i| Cube::fetch_preset(i).unwrap().0).collect();
        assert_eq!(names, ["Cube", "Tetrahedron", "Octahedron", "Icosahedron"]);
        assert_eq!(Cube::fetch_preset(0).unwrap().1, Cube::default_params());
        assert!(Cube::fetch_preset(4).is_none());
        assert!(Cube::fetch_preset(-1).is_none());
        for i in 0..4 {
            assert_eq!(Cube::validate_params(&Cube::fetch_preset(i).unwrap().1, true), None);
        }
    }

    #[test]
    fn validate_params_reports_each_kind_of_error() {
        assert_eq!(check("c4x4"), None);
        let mut bad = params("c4x4");
        bad.solid = 4;
        assert_eq!(Cube::validate_params(&bad, true).unwrap().to_str().unwrap(), "Unrecognised solid type");
        bad.solid = -1;
        assert_eq!(Cube::validate_params(&bad, true).unwrap().to_str().unwrap(), "Unrecognised solid type");
        bad = Params { solid: CUBE_ID, d1: -1, d2: 4 };
        assert_eq!(
            Cube::validate_params(&bad, true).unwrap().to_str().unwrap(),
            "Grid dimensions may not be negative"
        );

        assert_eq!(check("c1x9"), Some("Both grid dimensions must be greater than one"));
        assert_eq!(check("c9x1"), Some("Both grid dimensions must be greater than one"));
        assert_eq!(check("c50000x50000"), Some("Grid area must not be unreasonably large"));
        assert_eq!(check("c2x3"), Some("Not enough space to place the solid on an empty square"));
        assert_eq!(check("c2x4"), None);

        assert_eq!(check("t0x0"), Some("At least one grid dimension must be greater than zero"));
        assert_eq!(check("t50000x1"), Some("Grid area must not be unreasonably large"));
        assert_eq!(check("t1x50000"), Some("Grid area must not be unreasonably large"));
        assert_eq!(check("t30000x30000"), Some("Grid area must not be unreasonably large"));
        assert_eq!(check("t1x0"), Some("Not enough grid space to place all blue faces"));
        assert_eq!(check("t0x1"), Some("Not enough grid space to place all blue faces"));
        assert_eq!(check("t1x1"), Some("Not enough grid space to place all blue faces"));
        assert_eq!(check("t2x1"), None);
        assert_eq!(check("o1x1"), Some("Not enough grid space to place all blue faces"));
        assert_eq!(check("o2x1"), None);
        assert_eq!(check("i1x2"), Some("Not enough grid space to place all blue faces"));
        assert_eq!(check("i2x2"), None);
    }

    #[test]
    fn grids_have_the_area_the_formula_says() {
        for text in ["c2x2", "c5x3", "t1x2", "t0x3", "t3x0", "o2x2", "i3x3", "i4x1", "o1x5"] {
            let p = params(text);
            let squares = grid(text);
            assert_eq!(squares.len() as i32, grid_area(p.d1, p.d2, p.solid().order), "{text}");
            // No two squares share a centre.
            for (i, a) in squares.iter().enumerate() {
                for b in &squares[..i] {
                    assert!(sq(a.x - b.x) + sq(a.y - b.y) > 0.05, "{text}");
                }
            }
        }
        // A regular hexagon of side 2 has 24 triangles, half each way up.
        let squares = grid("o2x2");
        assert_eq!(squares.len(), 24);
        assert_eq!(squares.iter().filter(|s| s.flip).count(), 12);
        // A triangle of side 3 has 9, six of them pointing the same way.
        let squares = grid("t0x3");
        assert_eq!(squares.len(), 9);
        assert_eq!(squares.iter().filter(|s| s.flip).count(), 3);
    }

    #[test]
    fn neighbours_agree_about_the_edge_between_them() {
        // Rolling one way and then straight back returns to the start,
        // from every square in every direction.
        for text in ["c3x4", "t2x2", "o2x3", "i3x2"] {
            let mut state = new_game(text, "edges");
            for start in 0..state.grid.len() {
                state.current = start;
                for (there, back) in [(LEFT, RIGHT), (RIGHT, LEFT), (UP, DOWN), (DOWN, UP)] {
                    let Some((skey, dest)) = find_move_dest(&state, there) else { continue };
                    assert_ne!(dest, start);
                    assert!(skey[0] < skey[1]);
                    let mut far = state.clone();
                    far.current = dest;
                    // On triangles the way back over a sloping edge is the
                    // same sideways direction, mirrored.
                    let home = [back, there]
                        .iter()
                        .filter_map(|&d| find_move_dest(&far, d))
                        .find(|&(_, sq)| sq == start);
                    assert!(home.is_some(), "{text}: no way back from {dest} to {start}");
                }
            }
        }
    }

    #[test]
    fn tetrahedron_classes_are_the_squares_each_face_can_reach() {
        // Roll a tetrahedron everywhere, and note which face is down on
        // each square: always the same one, and the same for a class.
        let state = new_game("t3x3", "classes");
        let mut face_on = vec![None; state.grid.len()];
        let mut seen = HashSet::new();
        let mut queue = VecDeque::from([state.clone()]);
        // Track faces by marking exactly one and seeing where it goes.
        let bottom = lowest_face(state.solid);
        while let Some(s) = queue.pop_front() {
            for (marked, mv) in (0..4).flat_map(|f| ["L", "R", "U", "D"].map(|m| (f, m))) {
                let mut t = s.clone();
                t.completed = 1; // no colours change hands
                t.facecolours = vec![false; 4];
                t.facecolours[marked] = true;
                let Some(next) = Cube::execute_move(&t, mv.as_bytes()) else { continue };
                if next.facecolours[bottom] {
                    // Face `marked` (in the solid's own numbering at the
                    // start square) is now down.
                    let slot = &mut face_on[next.current];
                    let class = state.grid[next.current].tetra_class;
                    assert!(slot.is_none() || *slot == Some(class));
                    *slot = Some(class);
                }
                if seen.insert(next.current) {
                    queue.push_back(next);
                }
            }
        }
        assert_eq!(seen.len(), state.grid.len());
        // Squares next to each other never share a class.
        for start in 0..state.grid.len() {
            let mut s = state.clone();
            s.current = start;
            for d in [LEFT, RIGHT, UP, DOWN] {
                if let Some((_, dest)) = find_move_dest(&s, d) {
                    assert_ne!(state.grid[start].tetra_class, state.grid[dest].tetra_class);
                }
            }
        }
    }

    #[test]
    fn descriptions_have_a_blue_square_for_every_face() {
        for text in ["c4x4", "c2x4", "t1x2", "t2x1", "o2x2", "o2x1", "i3x3", "i2x2", "c20x20"] {
            for seed in 0..10 {
                let state = new_game(text, &format!("desc{seed}"));
                let p = &state.params;
                assert_eq!(state.blue.iter().filter(|&&b| b).count(), state.solid.nfaces(), "{text}");
                assert!(!state.blue[state.current], "{text}: starts on a blue square");
                assert!(state.facecolours.iter().all(|&f| !f));
                // Each class has its share, so that every face can be
                // coloured.
                let per_class = state.solid.nfaces() / p.nclasses();
                for class in 0..p.nclasses() {
                    let n = state
                        .grid
                        .iter()
                        .zip(&state.blue)
                        .filter(|(sq, &b)| b && p.class_of(sq) == class)
                        .count();
                    assert_eq!(n, per_class, "{text}");
                }
            }
        }
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = params("c3x3"); // nine squares: three hex digits
        let check = |desc: &str| Cube::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("FC0,8"), None);
        assert_eq!(check("fc0,8"), None);
        assert_eq!(check("FC,8"), Some("Not enough hex digits at start of string"));
        assert_eq!(check("FG0,8"), Some("Not enough hex digits at start of string"));
        assert_eq!(check("FC"), Some("Not enough hex digits at start of string"));
        assert_eq!(check("FC0"), Some("Expected ',' after hex digits"));
        assert_eq!(check("FC00,8"), Some("Expected ',' after hex digits"));
        assert_eq!(check("FC0,"), Some("Expected decimal integer after ','"));
        assert_eq!(check("FC0,x"), Some("Expected decimal integer after ','"));
        assert_eq!(check("FC0,8x"), Some("Expected decimal integer after ','"));
        assert_eq!(check("FC0,-1"), Some("Expected decimal integer after ','"));
    }

    #[test]
    fn a_description_sets_the_blue_squares_and_the_start() {
        let p = params("c3x3");
        let state = Cube::new_game(&p, b"A48,4");
        // A = 1010, 4 = 0100, 8 = 1000.
        assert_eq!(state.blue, [true, false, true, false, false, true, false, false, true]);
        assert_eq!(state.current, 4);
        assert_eq!(state.previous, 4);
        assert_eq!((state.movecount, state.completed), (0, 0));
        // A start outside the grid falls back to the first square.
        assert_eq!(Cube::new_game(&p, b"A48,9").current, 0);
        assert_eq!(Cube::new_game(&p, b"a48,0").blue, state.blue);
    }

    /// The number of blue faces and blue squares together.
    fn blues(state: &State) -> usize {
        state.facecolours.iter().chain(&state.blue).filter(|&&b| b).count()
    }

    #[test]
    fn rolling_picks_up_and_puts_down_blue() {
        let p = params("c3x3");
        // Blue at 0, 1 and 2 (the top row); the cube starts at 3, below 0.
        let state = Cube::new_game(&p, b"E00,3");
        assert!(Cube::execute_move(&state, b"L").is_none(), "there is nothing to the left");
        assert!(Cube::execute_move(&state, b"X").is_none());
        assert!(Cube::execute_move(&state, b"").is_none());

        let up = Cube::execute_move(&state, b"U").unwrap();
        assert_eq!((up.current, up.previous, up.movecount), (0, 3, 1));
        assert!(!up.blue[0], "the square gave its blue to the bottom face");
        assert_eq!(up.facecolours.iter().filter(|&&f| f).count(), 1);
        assert!(up.facecolours[lowest_face(up.solid)]);
        assert_eq!(blues(&up), 3);

        // Straight back: the blue face is now on the side, and the empty
        // bottom face meets an empty square.
        let back = Cube::execute_move(&up, b"D").unwrap();
        assert_eq!(back.current, 3);
        assert_eq!(back.blue, [false, true, true, false, false, false, false, false, false]);
        assert!(!back.facecolours[lowest_face(back.solid)]);

        // And up again: the same face comes down and puts its blue back.
        let again = Cube::execute_move(&back, b"U").unwrap();
        assert_eq!(again.blue, state.blue);
        assert!(again.facecolours.iter().all(|&f| !f));
        assert_eq!(again.movecount, 3);

        // Four rolls in a row bring the same face down again.
        let p = params("c2x5");
        let mut s = Cube::new_game(&p, b"800,0");
        // Give the cube a blue bottom face by hand.
        s.blue[0] = false;
        let bottom = lowest_face(s.solid);
        s.facecolours[bottom] = true;
        let mut trail = Vec::new();
        for _ in 0..4 {
            s = Cube::execute_move(&s, b"D").unwrap();
            trail.push(s.facecolours[bottom]);
        }
        // Other faces were down on the way, and the blue one went on to
        // the fourth square as soon as it arrived.
        assert_eq!(trail, [false, false, false, false]);
        assert_eq!(s.blue.iter().position(|&b| b), Some(8));
        assert_eq!(blues(&s), 1);
    }

    #[test]
    fn the_number_of_blues_never_changes() {
        for text in ["c4x4", "t1x2", "o2x2", "i3x3"] {
            let mut state = new_game(text, "conserved");
            let n = state.solid.nfaces();
            let mut rs = RandomState::new(b"walk");
            let mut moved = 0;
            for _ in 0..300 {
                let mv = [b"L", b"R", b"U", b"D"][rs.upto(4) as usize];
                if let Some(next) = Cube::execute_move(&state, mv) {
                    assert_eq!(next.movecount, state.movecount + 1);
                    assert_eq!(next.previous, state.current);
                    assert_eq!(blues(&next), n, "{text}");
                    state = next;
                    moved += 1;
                }
            }
            assert!(moved > 50, "{text}");
        }
    }

    /// The shortest solution, by breadth-first search.
    fn solve(start: &State) -> Option<Vec<&'static str>> {
        let key = |s: &State| (s.current, s.facecolours.clone(), s.blue.clone());
        let mut seen = HashSet::from([key(start)]);
        let mut queue = VecDeque::from([(start.clone(), Vec::new())]);
        while let Some((state, path)) = queue.pop_front() {
            for mv in ["L", "R", "U", "D"] {
                let Some(next) = Cube::execute_move(&state, mv.as_bytes()) else { continue };
                let mut path = path.clone();
                path.push(mv);
                if next.completed != 0 {
                    return Some(path);
                }
                if seen.insert(key(&next)) {
                    queue.push_back((next, path));
                }
            }
        }
        None
    }

    #[test]
    fn small_puzzles_can_be_solved_and_completion_is_remembered() {
        for (text, seeds) in [("t1x2", 6), ("t2x1", 6), ("c2x4", 2)] {
            for seed in 0..seeds {
                let start = new_game(text, &format!("solve{seed}"));
                let path = solve(&start).unwrap_or_else(|| panic!("{text} seed {seed} has no solution"));
                let mut state = start.clone();
                let mut ui = ();
                for (i, mv) in path.iter().enumerate() {
                    let next = Cube::execute_move(&state, mv.as_bytes()).unwrap();
                    let last = i + 1 == path.len();
                    assert_eq!(Cube::changed_state(&mut ui, Some(&state), &next), last);
                    assert_eq!(Cube::status(&next), last as i32);
                    state = next;
                }
                assert_eq!(state.completed, path.len() as i32);
                assert!(state.facecolours.iter().all(|&f| f));
                assert!(state.blue.iter().all(|&b| !b));

                // The finished solid rolls on without putting blue down,
                // and the move count at completion stays.
                let mut rolled = 0;
                for mv in ["L", "R", "U", "D", "L", "R", "U", "D"] {
                    if let Some(next) = Cube::execute_move(&state, mv.as_bytes()) {
                        assert!(next.facecolours.iter().all(|&f| f));
                        assert!(next.blue.iter().all(|&b| !b));
                        assert_eq!(next.completed, path.len() as i32);
                        assert!(!Cube::changed_state(&mut ui, Some(&state), &next));
                        state = next;
                        rolled += 1;
                    }
                }
                assert!(rolled > 0);
                assert_eq!(state.movecount, path.len() as i32 + rolled);
            }
        }
    }

    fn drawstate(p: &Params) -> DrawState {
        let bb = BBox::of_grid(p);
        let border = p.solid().border;
        DrawState {
            gridscale: 48.0,
            ox: (-(bb.l - border) * 48.0) as i32,
            oy: (-(bb.u - border) * 48.0) as i32,
        }
    }

    /// Clicks at an offset from the centre of the solid's square.
    fn click(state: &State, dx: i32, dy: i32) -> Move {
        let ds = drawstate(&state.params);
        let here = &state.grid[state.current];
        let (cx, cy) = ((here.x * 48.0) as i32 + ds.ox, (here.y * 48.0) as i32 + ds.oy);
        Cube::interpret_move(state, &mut (), Some(&ds), cx + dx, cy + dy, ffi::LEFT_BUTTON)
    }

    fn make(mv: &str) -> Move {
        Move::Make(mv.into())
    }

    #[test]
    fn a_click_rolls_the_cube_towards_the_pointer() {
        let p = params("c3x3");
        let state = Cube::new_game(&p, b"E00,4"); // in the middle
        assert_eq!(click(&state, 100, 10), make("R"));
        assert_eq!(click(&state, 100, -99), make("R"));
        assert_eq!(click(&state, 99, -100), make("U"));
        assert_eq!(click(&state, -10, -100), make("U"));
        assert_eq!(click(&state, -100, -10), make("L"));
        assert_eq!(click(&state, -100, 99), make("L"));
        assert_eq!(click(&state, -99, 100), make("D"));
        assert_eq!(click(&state, 5, 6), make("D"));
        assert_eq!(click(&state, 0, 0), Move::NoEffect);

        // At the edge of the grid there is nowhere to go.
        let corner = Cube::new_game(&p, b"0E0,0");
        assert_eq!(click(&corner, -50, 0), Move::NoEffect);
        assert_eq!(click(&corner, 0, -50), Move::NoEffect);
        assert_eq!(click(&corner, 50, 0), make("R"));
        assert_eq!(click(&corner, 0, 50), make("D"));

        // Other buttons and keys are not for this puzzle; with no drawing
        // yet a click cannot be placed.
        let ds = drawstate(&p);
        assert_eq!(Cube::interpret_move(&state, &mut (), Some(&ds), 10, 10, ffi::RIGHT_BUTTON), Move::Unused);
        assert_eq!(Cube::interpret_move(&state, &mut (), Some(&ds), 10, 10, b'x' as i32), Move::Unused);
        assert_eq!(Cube::interpret_move(&state, &mut (), None, 10, 10, ffi::LEFT_BUTTON), Move::Unused);
    }

    #[test]
    fn triangles_have_three_ways_to_roll() {
        let mut state = new_game("o2x2", "tri");
        let key = |state: &State, b: i32| Cube::interpret_move(state, &mut (), None, 0, 0, b);
        let pad = |c: u8| ffi::MOD_NUM_KEYPAD | c as i32;

        // A triangle with a neighbour on every side.
        let inner = |state: &State, flip: bool| {
            (0..state.grid.len())
                .find(|&i| {
                    let mut s = state.clone();
                    s.current = i;
                    s.grid[i].flip == flip
                        && [LEFT, RIGHT, UP, DOWN]
                            .iter()
                            .filter(|&&d| find_move_dest(&s, d).is_some())
                            .count()
                            == 3
                })
                .unwrap()
        };

        // Pointing down.
        state.current = inner(&state, true);
        assert_eq!(key(&state, ffi::CURSOR_DOWN), Move::NoEffect);
        assert_eq!(key(&state, pad(b'2')), Move::NoEffect);
        assert_eq!(key(&state, ffi::CURSOR_UP), make("U"));
        assert_eq!(key(&state, pad(b'8')), make("U"));
        assert_eq!(key(&state, pad(b'7')), make("U"));
        assert_eq!(key(&state, pad(b'9')), make("U"));
        assert_eq!(key(&state, pad(b'1')), make("L"));
        assert_eq!(key(&state, pad(b'4')), make("L"));
        assert_eq!(key(&state, pad(b'3')), make("R"));
        assert_eq!(key(&state, pad(b'6')), make("R"));
        // Shift and Ctrl are ignored.
        assert_eq!(key(&state, ffi::CURSOR_UP | ffi::MOD_SHFT | ffi::MOD_CTRL), make("U"));
        // Clicks: up is the wide arc above, left and right the lower sides.
        assert_eq!(click(&state, 0, -30), make("U"));
        assert_eq!(click(&state, -30, 30), make("L"));
        assert_eq!(click(&state, 30, 30), make("R"));
        assert_eq!(click(&state, 1, 30), make("R"));

        // Pointing up, it is the reverse.
        state.current = inner(&state, false);
        assert_eq!(key(&state, ffi::CURSOR_UP), Move::NoEffect);
        assert_eq!(key(&state, ffi::CURSOR_DOWN), make("D"));
        assert_eq!(key(&state, pad(b'1')), make("D"));
        assert_eq!(key(&state, pad(b'3')), make("D"));
        assert_eq!(key(&state, pad(b'7')), make("L"));
        assert_eq!(key(&state, pad(b'9')), make("R"));
        assert_eq!(click(&state, 0, 30), make("D"));
        assert_eq!(click(&state, -30, -30), make("L"));
        assert_eq!(click(&state, 30, -30), make("R"));
    }

    #[test]
    fn sizes_and_the_cursor_follow_the_grid_scale() {
        // Four squares and half a square of border each side.
        assert_eq!(Cube::compute_size(&params("c4x4"), 48, None), (5 * 48, 5 * 48));
        assert_eq!(Cube::compute_size(&params("c7x2"), 10, None), (80, 30));

        let p = params("c4x4");
        let state = Cube::new_game(&p, b"FC00,5");
        let ds = drawstate(&p);
        assert_eq!((ds.ox, ds.oy), (48, 48));
        // Square 5 is at (1, 1): its corners are half a square either side.
        assert_eq!(Cube::cursor_location(&(), &ds, &state, &p), Some((72, 72, 48, 48)));
    }

    #[test]
    fn the_solids_are_regular() {
        for solid in SOLIDS {
            // Unit edges, unit normals, and every face perpendicular to
            // its normal.
            for face in solid.faces.chunks(solid.order) {
                for (i, &a) in face.iter().enumerate() {
                    let b = face[(i + 1) % solid.order];
                    let d: f32 =
                        (0..3).map(|k| sq(solid.vertices[a * 3 + k] - solid.vertices[b * 3 + k])).sum();
                    assert!((d - 1.0).abs() < 1e-4);
                }
            }
            for (f, n) in solid.normals.chunks(3).enumerate() {
                assert!((n.iter().map(|&c| sq(c)).sum::<f32>() - 1.0).abs() < 1e-4);
                let face = &solid.faces[f * solid.order..(f + 1) * solid.order];
                for &v in &face[1..] {
                    let dot: f32 = (0..3)
                        .map(|k| n[k] * (solid.vertices[v * 3 + k] - solid.vertices[face[0] * 3 + k]))
                        .sum();
                    assert!(dot.abs() < 1e-4);
                }
            }
            assert!(solid.nvertices() <= MAXVERTICES && solid.nfaces() <= MAXFACES);
        }
    }
}
