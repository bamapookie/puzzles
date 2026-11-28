/*
 * pfe.c: platform-neutral front end for the puzzle collection.
 * See pfe.h for an overview.
 *
 * Copyright (c) 2026 the puzzles contributors. MIT licensed; see LICENSE.
 */
#include <assert.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "pfe.h"

/* ------------------------------------------------------------------ */
/* Platform routines required by the puzzle code.                      */

void fatal(const char *fmt, ...)
{
    va_list ap;
    fprintf(stderr, "fatal error: ");
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fprintf(stderr, "\n");
    abort();
}

double pfe_now(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

void get_random_seed(void **randseed, int *randseedsize)
{
    struct timespec *ts = snew(struct timespec);
    clock_gettime(CLOCK_REALTIME, ts);
    *randseed = (void *)ts;
    *randseedsize = sizeof(struct timespec);
}

void frontend_default_colour(frontend *fe, float *output)
{
    if (!fe) {
        output[0] = output[1] = output[2] = 0.8f;
        return;
    }
    output[0] = fe->bg[0];
    output[1] = fe->bg[1];
    output[2] = fe->bg[2];
}

void activate_timer(frontend *fe)
{
    if (!fe || fe->timer_active) return;
    fe->timer_active = true;
    fe->last_time = pfe_now();
    fe->events |= PFE_EV_TIMER_ON;
    fe->events &= ~PFE_EV_TIMER_OFF;
}

void deactivate_timer(frontend *fe)
{
    if (!fe || !fe->timer_active) return;
    fe->timer_active = false;
    fe->events |= PFE_EV_TIMER_OFF;
    fe->events &= ~PFE_EV_TIMER_ON;
}

void android_completed(frontend *fe)
{
    if (fe) fe->events |= PFE_EV_COMPLETED;
}

int allow_flash(frontend *fe)
{
    return fe ? fe->flash_allowed : true;
}

/* ------------------------------------------------------------------ */
/* Command buffer.                                                     */

static void buf_reserve(pfe_buf *b, int extra)
{
    if (b->len + extra > b->cap) {
        int ncap = b->cap ? b->cap : 4096;
        while (ncap < b->len + extra) ncap *= 2;
        b->data = sresize(b->data, ncap, int32_t);
        b->cap = ncap;
    }
}

static inline void put(pfe_buf *b, int32_t v)
{
    b->data[b->len++] = v;
}

static inline void putf(pfe_buf *b, float f)
{
    int32_t v;
    memcpy(&v, &f, sizeof v);
    b->data[b->len++] = v;
}

void pfe_buf_clear(pfe_buf *b)
{
    b->len = 0;
    /* Don't keep a huge buffer around forever after a one-off big redraw. */
    if (b->cap > (1 << 22)) {
        sfree(b->data);
        b->data = NULL;
        b->cap = 0;
    }
}

/* Returns true if the bbox [x0,x1]x[y0,y1] misses the viewport. */
static inline bool culled(frontend *fe, float x0, float y0, float x1, float y1)
{
    if (fe->clipped_out) return true;
    if (!fe->cull) return false;
    return x1 < fe->vx || y1 < fe->vy ||
        x0 > fe->vx + fe->vw || y0 > fe->vy + fe->vh;
}

#define FE_OF(dr) GET_HANDLE_AS_TYPE(dr, frontend)

static void pfe_draw_text(drawing *dr, int x, int y, int fonttype,
                          int fontsize, int align, int colour,
                          const char *text)
{
    frontend *fe = FE_OF(dr);
    int n = (int)strlen(text);
    /* Generous bbox: text is at most ~fontsize per glyph wide. */
    float half = (float)fontsize * (float)(n + 1);
    if (culled(fe, x - half, y - fontsize * 2.0f, x + half, y + fontsize * 2.0f))
        return;
    int words = (n + 3) / 4;
    buf_reserve(&fe->buf, 8 + words);
    put(&fe->buf, PFE_OP_TEXT);
    put(&fe->buf, x);
    put(&fe->buf, y);
    put(&fe->buf, fonttype);
    put(&fe->buf, fontsize);
    put(&fe->buf, align);
    put(&fe->buf, colour);
    put(&fe->buf, n);
    if (words > 0) fe->buf.data[fe->buf.len + words - 1] = 0;
    memcpy(&fe->buf.data[fe->buf.len], text, (size_t)n);
    fe->buf.len += words;
}

static void pfe_draw_rect(drawing *dr, int x, int y, int w, int h, int colour)
{
    frontend *fe = FE_OF(dr);
    if (culled(fe, x, y, x + w, y + h)) return;
    buf_reserve(&fe->buf, 6);
    put(&fe->buf, PFE_OP_RECT);
    put(&fe->buf, x);
    put(&fe->buf, y);
    put(&fe->buf, w);
    put(&fe->buf, h);
    put(&fe->buf, colour);
}

static void pfe_draw_thick_line(drawing *dr, float thickness, float x1,
                                float y1, float x2, float y2, int colour)
{
    frontend *fe = FE_OF(dr);
    float t = thickness + 1;
    if (culled(fe, fminf(x1, x2) - t, fminf(y1, y2) - t,
               fmaxf(x1, x2) + t, fmaxf(y1, y2) + t))
        return;
    buf_reserve(&fe->buf, 7);
    put(&fe->buf, PFE_OP_LINE);
    put(&fe->buf, colour);
    putf(&fe->buf, thickness);
    putf(&fe->buf, x1);
    putf(&fe->buf, y1);
    putf(&fe->buf, x2);
    putf(&fe->buf, y2);
}

static void pfe_draw_line(drawing *dr, int x1, int y1, int x2, int y2,
                          int colour)
{
    pfe_draw_thick_line(dr, 1.0f, (float)x1, (float)y1, (float)x2,
                        (float)y2, colour);
}

static void pfe_draw_thick_polygon(drawing *dr, float thickness,
                                   const int *coords, int npoints,
                                   int fillcolour, int outlinecolour)
{
    frontend *fe = FE_OF(dr);
    if (npoints <= 0) return;
    int minx = coords[0], maxx = coords[0], miny = coords[1], maxy = coords[1];
    for (int i = 1; i < npoints; i++) {
        int px = coords[2 * i], py = coords[2 * i + 1];
        if (px < minx) minx = px;
        if (px > maxx) maxx = px;
        if (py < miny) miny = py;
        if (py > maxy) maxy = py;
    }
    float t = thickness + 1;
    if (culled(fe, minx - t, miny - t, maxx + t, maxy + t)) return;
    buf_reserve(&fe->buf, 5 + 2 * npoints);
    put(&fe->buf, PFE_OP_POLY);
    put(&fe->buf, fillcolour);
    put(&fe->buf, outlinecolour);
    putf(&fe->buf, thickness);
    put(&fe->buf, npoints);
    memcpy(&fe->buf.data[fe->buf.len], coords,
           sizeof(int32_t) * 2 * (size_t)npoints);
    fe->buf.len += 2 * npoints;
}

static void pfe_draw_polygon(drawing *dr, const int *coords, int npoints,
                             int fillcolour, int outlinecolour)
{
    pfe_draw_thick_polygon(dr, 1.0f, coords, npoints, fillcolour,
                           outlinecolour);
}

static void pfe_draw_thick_circle(drawing *dr, float thickness, float cx,
                                  float cy, float radius, int fillcolour,
                                  int outlinecolour)
{
    frontend *fe = FE_OF(dr);
    float r = radius + thickness + 1;
    if (culled(fe, cx - r, cy - r, cx + r, cy + r)) return;
    buf_reserve(&fe->buf, 7);
    put(&fe->buf, PFE_OP_CIRCLE);
    put(&fe->buf, fillcolour);
    put(&fe->buf, outlinecolour);
    putf(&fe->buf, thickness);
    putf(&fe->buf, cx);
    putf(&fe->buf, cy);
    putf(&fe->buf, radius);
}

static void pfe_draw_circle(drawing *dr, int cx, int cy, int radius,
                            int fillcolour, int outlinecolour)
{
    pfe_draw_thick_circle(dr, 1.0f, (float)cx, (float)cy, (float)radius,
                          fillcolour, outlinecolour);
}

static void pfe_clip(drawing *dr, int x, int y, int w, int h)
{
    frontend *fe = FE_OF(dr);
    /* Clip regions don't nest in the puzzle API: a new clip replaces the
     * old one. If the clip rectangle is entirely off screen, everything
     * until the next unclip can be dropped. */
    fe->clipped_out = false;
    if (fe->cull && (x + w < fe->vx || y + h < fe->vy ||
                     x > fe->vx + fe->vw || y > fe->vy + fe->vh)) {
        fe->clipped_out = true;
        return;
    }
    buf_reserve(&fe->buf, 5);
    put(&fe->buf, PFE_OP_CLIP);
    put(&fe->buf, x);
    put(&fe->buf, y);
    put(&fe->buf, w);
    put(&fe->buf, h);
}

static void pfe_unclip(drawing *dr)
{
    frontend *fe = FE_OF(dr);
    if (fe->clipped_out) {
        fe->clipped_out = false;
        return;
    }
    buf_reserve(&fe->buf, 1);
    put(&fe->buf, PFE_OP_UNCLIP);
}

static void pfe_start_draw(drawing *dr)
{
    (void)dr;
}

static void pfe_end_draw(drawing *dr)
{
    frontend *fe = FE_OF(dr);
    fe->clipped_out = false;
    fe->events |= PFE_EV_DRAWN;
}

static void pfe_status_bar(drawing *dr, const char *text)
{
    frontend *fe = FE_OF(dr);
    if (fe->status && !strcmp(fe->status, text)) return;
    sfree(fe->status);
    fe->status = dupstr(text);
    fe->events |= PFE_EV_STATUS_CHANGED;
}

struct blitter {
    int id, w, h;
};

static blitter *pfe_blitter_new(drawing *dr, int w, int h)
{
    frontend *fe = FE_OF(dr);
    blitter *bl = snew(blitter);
    bl->id = ++fe->next_blitter_id;
    bl->w = w;
    bl->h = h;
    return bl;
}

static void pfe_blitter_free(drawing *dr, blitter *bl)
{
    frontend *fe = FE_OF(dr);
    buf_reserve(&fe->buf, 2);
    put(&fe->buf, PFE_OP_BLIT_FREE);
    put(&fe->buf, bl->id);
    sfree(bl);
}

static void pfe_blitter_save(drawing *dr, blitter *bl, int x, int y)
{
    frontend *fe = FE_OF(dr);
    buf_reserve(&fe->buf, 6);
    put(&fe->buf, PFE_OP_BLIT_SAVE);
    put(&fe->buf, bl->id);
    put(&fe->buf, bl->w);
    put(&fe->buf, bl->h);
    put(&fe->buf, x);
    put(&fe->buf, y);
}

static void pfe_blitter_load(drawing *dr, blitter *bl, int x, int y)
{
    frontend *fe = FE_OF(dr);
    buf_reserve(&fe->buf, 4);
    put(&fe->buf, PFE_OP_BLIT_LOAD);
    put(&fe->buf, bl->id);
    put(&fe->buf, x);
    put(&fe->buf, y);
}

static char *pfe_text_fallback(drawing *dr, const char *const *strings,
                               int nstrings)
{
    (void)dr;
    (void)nstrings;
    /* Android's text rendering copes with any UTF-8 the puzzles emit. */
    return dupstr(strings[0]);
}

static void pfe_changed_state(drawing *dr, int can_undo, int can_redo)
{
    frontend *fe = FE_OF(dr);
    fe->can_undo = can_undo;
    fe->can_redo = can_redo;
    fe->events |= PFE_EV_STATE_CHANGED;
}

static void pfe_purging_states(drawing *dr)
{
    frontend *fe = FE_OF(dr);
    fe->events |= PFE_EV_PURGED;
}

static void pfe_inertia_follow(drawing *dr, bool is_solved)
{
    frontend *fe = FE_OF(dr);
    fe->events &= ~(PFE_EV_INERTIA_SOLVED | PFE_EV_INERTIA_UNSOLVED);
    fe->events |= is_solved ? PFE_EV_INERTIA_SOLVED : PFE_EV_INERTIA_UNSOLVED;
}

const drawing_api pfe_drawing = {
    1,
    pfe_draw_text,
    pfe_draw_rect,
    pfe_draw_line,
    pfe_draw_polygon,
    pfe_draw_thick_polygon,
    pfe_draw_circle,
    pfe_draw_thick_circle,
    NULL, /* draw_update */
    pfe_clip,
    pfe_unclip,
    pfe_start_draw,
    pfe_end_draw,
    pfe_status_bar,
    pfe_blitter_new,
    pfe_blitter_free,
    pfe_blitter_save,
    pfe_blitter_load,
    NULL, NULL, NULL, NULL, NULL, NULL, /* {begin,end}_{doc,page,puzzle} */
    NULL, NULL,                         /* line_width, line_dotted */
    pfe_text_fallback,
    pfe_changed_state,
    pfe_purging_states,
    pfe_draw_thick_line,
    pfe_inertia_follow,
};

/* Used by the generator process and for preferences-only instances. */
const drawing_api pfe_null_drawing = {
    1, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL,
    NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL,
    NULL, NULL, NULL, NULL, NULL, NULL,
};

/* ------------------------------------------------------------------ */
/* Glue required by Chris Boyle's Android additions to the puzzles.    */

const game *game_by_name(const char *name)
{
    for (int i = 0; i < gamecount; i++)
        if (!strcmp(name, gamenames[i])) return gamelist[i];
    return NULL;
}

const game *pfe_game_by_name(const char *name)
{
    return game_by_name(name);
}

game_params *params_from_str(const game *my_game, const char *params_str,
                             const char **error)
{
    game_params *params = my_game->default_params();
    if (params_str != NULL) my_game->decode_params(params, params_str);
    const char *our_error = my_game->validate_params(params, true);
    if (our_error) {
        my_game->free_params(params);
        if (error) *error = our_error;
        return NULL;
    }
    return params;
}

/* ------------------------------------------------------------------ */
/* Lifecycle.                                                          */

frontend *pfe_new(void)
{
    frontend *fe = snew(frontend);
    memset(fe, 0, sizeof(*fe));
    fe->bg[0] = fe->bg[1] = fe->bg[2] = 0.85f;
    fe->flash_allowed = true;
    fe->vw = fe->vh = 1 << 30;
    return fe;
}

struct readctx {
    const char *p;
    int len;
};

static bool str_read(void *ctx, void *buf, int len)
{
    struct readctx *rc = (struct readctx *)ctx;
    if (len < 0) return false;
    if (len > rc->len) return false;
    memcpy(buf, rc->p, (size_t)len);
    rc->p += len;
    rc->len -= len;
    return true;
}

struct writectx {
    char *buf;
    int len, cap;
};

static void str_write(void *ctx, const void *buf, int len)
{
    struct writectx *wc = (struct writectx *)ctx;
    if (wc->len + len + 1 > wc->cap) {
        int ncap = wc->cap ? wc->cap : 1024;
        while (ncap < wc->len + len + 1) ncap *= 2;
        wc->buf = sresize(wc->buf, ncap, char);
        wc->cap = ncap;
    }
    memcpy(wc->buf + wc->len, buf, (size_t)len);
    wc->len += len;
    wc->buf[wc->len] = '\0';
}

const char *pfe_load_prefs(frontend *fe, const char *prefs, int len)
{
    if (!prefs || len <= 0) return NULL;
    struct readctx rc = {prefs, len};
    return midend_load_prefs(fe->me, str_read, &rc);
}

char *pfe_save_prefs(frontend *fe, int *outlen)
{
    struct writectx wc = {NULL, 0, 0};
    midend_save_prefs(fe->me, str_write, &wc);
    if (!wc.buf) wc.buf = dupstr("");
    if (outlen) *outlen = wc.len;
    return wc.buf;
}

char *pfe_serialise(frontend *fe, int *outlen)
{
    struct writectx wc = {NULL, 0, 0};
    midend_serialise(fe->me, str_write, &wc);
    if (!wc.buf) wc.buf = dupstr("");
    if (outlen) *outlen = wc.len;
    return wc.buf;
}

const char *pfe_identify(const char *save, int savelen, const game **out)
{
    char *name = NULL;
    struct readctx rc = {save, savelen};
    const char *err = identify_game(&name, str_read, &rc);
    *out = NULL;
    if (err) return err;
    for (int i = 0; i < gamecount; i++) {
        if (!strcmp(gamelist[i]->name, name)) {
            *out = gamelist[i];
            break;
        }
    }
    sfree(name);
    return *out ? NULL : "Saved game is for a puzzle this app doesn't have";
}

const char *pfe_start_from_id(frontend *fe, const char *name, const char *id,
                              const char *prefs)
{
    const game *g = game_by_name(name);
    if (!g) return "Unknown puzzle";
    fe->thegame = g;
    fe->me = midend_new(fe, g, &pfe_drawing, fe);
    if (prefs) pfe_load_prefs(fe, prefs, (int)strlen(prefs));
    if (id && *id) {
        const char *err = midend_game_id(fe->me, id);
        if (err) return err;
    }
    midend_new_game(fe->me);
    return NULL;
}

const char *pfe_start_from_save(frontend *fe, const char *save, int savelen,
                                const char *prefs)
{
    const game *g;
    const char *err = pfe_identify(save, savelen, &g);
    if (err) return err;
    fe->thegame = g;
    fe->me = midend_new(fe, g, &pfe_drawing, fe);
    if (prefs) pfe_load_prefs(fe, prefs, (int)strlen(prefs));
    struct readctx rc = {save, savelen};
    return midend_deserialise(fe->me, str_read, &rc);
}

void pfe_free(frontend *fe)
{
    if (!fe) return;
    if (fe->me) midend_free(fe->me);
    sfree(fe->buf.data);
    sfree(fe->status);
    sfree(fe);
}

/* ------------------------------------------------------------------ */
/* Sizing.                                                             */

void pfe_size(frontend *fe, int maxw, int maxh, int *outw, int *outh)
{
    int w = maxw, h = maxh;
    midend_size(fe->me, &w, &h, true, 1.0);
    fe->pw = w;
    fe->ph = h;
    if (outw) *outw = w;
    if (outh) *outh = h;
}

void pfe_preferred_size(frontend *fe, int *outw, int *outh)
{
    int w = INT_MAX, h = INT_MAX;
    midend_reset_tilesize(fe->me);
    midend_size(fe->me, &w, &h, false, 1.0);
    if (outw) *outw = w;
    if (outh) *outh = h;
}

void pfe_set_viewport(frontend *fe, int x, int y, int w, int h, bool cull)
{
    fe->vx = x;
    fe->vy = y;
    fe->vw = w;
    fe->vh = h;
    fe->cull = cull;
}

void pfe_timer_tick(frontend *fe)
{
    if (!fe->timer_active) return;
    double now = pfe_now();
    float elapsed = (float)(now - fe->last_time);
    fe->last_time = now;
    midend_timer(fe->me, elapsed);
}

void pfe_reset_timer_baseline(frontend *fe)
{
    fe->last_time = pfe_now();
}

int pfe_take_events(frontend *fe)
{
    int ev = fe->events;
    fe->events = 0;
    return ev;
}
