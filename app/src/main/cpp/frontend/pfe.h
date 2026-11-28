/*
 * pfe.h: platform-neutral front end for the puzzle collection.
 *
 * This layer sits between the puzzle mid-end (midend.c) and the host
 * (the Android JNI bridge, or the host-side test harness). Instead of
 * calling back into the host for every drawing primitive, it records
 * drawing operations into a compact int32 command buffer which the host
 * replays in one go. Operations that fall entirely outside the current
 * viewport are culled, so very large puzzles that are zoomed in only pay
 * for the part of the board that is on screen.
 *
 * Copyright (c) 2026 the puzzles contributors. MIT licensed; see LICENSE.
 */
#ifndef PUZZLES_PFE_H
#define PUZZLES_PFE_H

#include <stdbool.h>
#include <stdint.h>
#include "puzzles.h"

/* Command opcodes in the draw buffer. Every command starts with its
 * opcode followed by the fields listed. Floats are stored bit-cast into
 * the int32 slot. Coordinates are in puzzle pixels (not viewport
 * relative); the host applies the viewport translation. */
enum {
    PFE_OP_RECT = 1,        /* x y w h colour */
    PFE_OP_LINE = 2,        /* colour thick(f) x1(f) y1(f) x2(f) y2(f) */
    PFE_OP_POLY = 3,        /* fill outline thick(f) npoints coords[2n] */
    PFE_OP_CIRCLE = 4,      /* fill outline thick(f) cx(f) cy(f) r(f) */
    PFE_OP_TEXT = 5,        /* x y fonttype size align colour nbytes bytes... (padded to 4) */
    PFE_OP_CLIP = 6,        /* x y w h */
    PFE_OP_UNCLIP = 7,      /* (none) */
    PFE_OP_BLIT_SAVE = 8,   /* id w h x y */
    PFE_OP_BLIT_LOAD = 9,   /* id x y */
    PFE_OP_BLIT_FREE = 10,  /* id */
};

/* Event flags reported by pfe_take_events(). */
enum {
    PFE_EV_TIMER_ON = 1,
    PFE_EV_TIMER_OFF = 2,
    PFE_EV_COMPLETED = 4,
    PFE_EV_STATE_CHANGED = 8,
    PFE_EV_STATUS_CHANGED = 16,
    PFE_EV_PURGED = 32,
    PFE_EV_INERTIA_UNSOLVED = 64,
    PFE_EV_INERTIA_SOLVED = 128,
    PFE_EV_DRAWN = 256,
};

typedef struct pfe_buf {
    int32_t *data;
    int len, cap;
} pfe_buf;

struct frontend {
    midend *me;
    const game *thegame;

    /* Puzzle size in pixels, as last computed by pfe_size(). */
    int pw, ph;

    /* Viewport in puzzle pixel coordinates. May extend beyond the
     * puzzle (e.g. negative origin when the puzzle is centred). */
    int vx, vy, vw, vh;
    bool cull;

    /* Clip state for culling. */
    bool clipped_out;

    /* Default background colour handed to games (RGB 0..1). */
    float bg[3];

    pfe_buf buf;

    int events;
    bool timer_active;
    double last_time;
    char *status;
    bool flash_allowed;
    int next_blitter_id;
    bool can_undo, can_redo;
};

/* Lifecycle */
frontend *pfe_new(void);
const char *pfe_start_from_id(frontend *fe, const char *name, const char *id,
                              const char *prefs);
const char *pfe_start_from_save(frontend *fe, const char *save, int savelen,
                                const char *prefs);
void pfe_free(frontend *fe);

/* Lookup helpers */
const game *pfe_game_by_name(const char *name);
const char *pfe_identify(const char *save, int savelen, const game **out);

/* Sizing and viewport. pfe_size() asks the mid-end for the largest tile
 * size at which the puzzle fits into maxw x maxh and returns the actual
 * puzzle size. */
void pfe_size(frontend *fe, int maxw, int maxh, int *outw, int *outh);
void pfe_preferred_size(frontend *fe, int *outw, int *outh);
void pfe_set_viewport(frontend *fe, int x, int y, int w, int h, bool cull);

/* Timer: elapsed seconds since last tick computed internally. */
void pfe_timer_tick(frontend *fe);
void pfe_reset_timer_baseline(frontend *fe);

/* Buffer access */
void pfe_buf_clear(pfe_buf *b);
int pfe_take_events(frontend *fe);

/* Serialisation into a malloc'd, NUL-terminated string. */
char *pfe_serialise(frontend *fe, int *outlen);
char *pfe_save_prefs(frontend *fe, int *outlen);
const char *pfe_load_prefs(frontend *fe, const char *prefs, int len);

extern const drawing_api pfe_drawing;
extern const drawing_api pfe_null_drawing;

/* Monotonic clock in seconds. */
double pfe_now(void);

#endif /* PUZZLES_PFE_H */
