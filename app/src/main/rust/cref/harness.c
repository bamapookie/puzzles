/*
 * harness.c: plays a puzzle through the mid-end from a script of
 * pseudo-random input, and writes down everything observable about it:
 * descriptions, saved games, drawing calls, status text and so on.
 *
 * The Rust tests run the same script against the original C puzzle and
 * its Rust port and require the two transcripts to be identical.
 *
 * Copyright (c) 2026 the puzzles contributors. MIT licensed; see LICENSE.
 */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "puzzles.h"

typedef struct {
    char *data;
    size_t len, size;
} strbuf;

static void sb_add(strbuf *sb, const char *p, size_t n)
{
    if (sb->len + n + 1 > sb->size) {
        sb->size = (sb->len + n + 1) * 2;
        sb->data = realloc(sb->data, sb->size);
        if (!sb->data) abort();
    }
    memcpy(sb->data + sb->len, p, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
}

static void sb_printf(strbuf *sb, const char *fmt, ...)
{
    char small[512];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(small, sizeof small, fmt, ap);
    va_end(ap);
    if (n < (int)sizeof small) {
        sb_add(sb, small, (size_t)n);
    } else {
        char *big = malloc((size_t)n + 1);
        va_start(ap, fmt);
        vsnprintf(big, (size_t)n + 1, fmt, ap);
        va_end(ap);
        sb_add(sb, big, (size_t)n);
        free(big);
    }
}

struct frontend {
    const game *g;
    midend *me;
    strbuf out;
    bool timer;
    int w, h;
    unsigned long long rng;
    int next_blitter;
    bool cursor_visible;
    unsigned seeds;
};

struct blitter {
    int id, w, h;
};

typedef struct frontend session;

/* ---- what the puzzle code expects of a front end ---- */

void fatal(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "fatal error: ");
    vfprintf(stderr, fmt, ap);
    fprintf(stderr, "\n");
    va_end(ap);
    abort();
}

/* get_random_seed() has no way to say who is asking, so each session
 * keeps its own count and lends it out while it is running. That way two
 * sessions given the same events get the same seeds, however their calls
 * are interleaved. */
static _Thread_local unsigned seed_counter;
#define ENTER(s) (seed_counter = (s)->seeds)
#define LEAVE(s) ((s)->seeds = seed_counter)

void get_random_seed(void **randseed, int *randseedsize)
{
    unsigned *p = smalloc(sizeof *p);
    *p = seed_counter++;
    *randseed = p;
    *randseedsize = sizeof *p;
}

void frontend_default_colour(frontend *fe, float *output)
{
    (void)fe;
    output[0] = 0.9F;
    output[1] = 0.85F;
    output[2] = 0.8F;
}

void activate_timer(frontend *fe)
{
    if (!fe->timer) sb_printf(&fe->out, "timer on\n");
    fe->timer = true;
}

void deactivate_timer(frontend *fe)
{
    if (fe->timer) sb_printf(&fe->out, "timer off\n");
    fe->timer = false;
}

void android_completed(frontend *fe)
{
    sb_printf(&fe->out, "completed\n");
}

int allow_flash(frontend *fe)
{
    (void)fe;
    return 1;
}

/* ---- a drawing API that writes down what it is asked to draw ---- */

#define OUT(dr) (&((frontend *)(dr)->handle)->out)

static void h_draw_text(drawing *dr, int x, int y, int fonttype, int fontsize,
                        int align, int colour, const char *text)
{
    sb_printf(OUT(dr), "text %d %d %d %d %d %d %s\n", x, y, fonttype,
              fontsize, align, colour, text);
}
static void h_draw_rect(drawing *dr, int x, int y, int w, int h, int colour)
{
    sb_printf(OUT(dr), "rect %d %d %d %d %d\n", x, y, w, h, colour);
}
static void h_draw_line(drawing *dr, int x1, int y1, int x2, int y2, int colour)
{
    sb_printf(OUT(dr), "line %d %d %d %d %d\n", x1, y1, x2, y2, colour);
}
static void h_coords(drawing *dr, const int *coords, int npoints)
{
    for (int i = 0; i < 2 * npoints; i++)
        sb_printf(OUT(dr), " %d", coords[i]);
    sb_printf(OUT(dr), "\n");
}
static void h_draw_polygon(drawing *dr, const int *coords, int npoints,
                           int fill, int outline)
{
    sb_printf(OUT(dr), "poly %d %d", fill, outline);
    h_coords(dr, coords, npoints);
}
static void h_draw_thick_polygon(drawing *dr, float thickness,
                                 const int *coords, int npoints, int fill,
                                 int outline)
{
    sb_printf(OUT(dr), "thickpoly %.9g %d %d", thickness, fill, outline);
    h_coords(dr, coords, npoints);
}
static void h_draw_circle(drawing *dr, int cx, int cy, int radius, int fill,
                          int outline)
{
    sb_printf(OUT(dr), "circle %d %d %d %d %d\n", cx, cy, radius, fill,
              outline);
}
static void h_draw_thick_circle(drawing *dr, float thickness, float cx,
                                float cy, float radius, int fill, int outline)
{
    sb_printf(OUT(dr), "thickcircle %.9g %.9g %.9g %.9g %d %d\n", thickness,
              cx, cy, radius, fill, outline);
}
static void h_draw_thick_line(drawing *dr, float thickness, float x1, float y1,
                              float x2, float y2, int colour)
{
    sb_printf(OUT(dr), "thickline %.9g %.9g %.9g %.9g %.9g %d\n", thickness,
              x1, y1, x2, y2, colour);
}
static void h_draw_update(drawing *dr, int x, int y, int w, int h)
{
    sb_printf(OUT(dr), "update %d %d %d %d\n", x, y, w, h);
}
static void h_clip(drawing *dr, int x, int y, int w, int h)
{
    sb_printf(OUT(dr), "clip %d %d %d %d\n", x, y, w, h);
}
static void h_unclip(drawing *dr)
{
    sb_printf(OUT(dr), "unclip\n");
}
static void h_start_draw(drawing *dr)
{
    sb_printf(OUT(dr), "start_draw\n");
}
static void h_end_draw(drawing *dr)
{
    sb_printf(OUT(dr), "end_draw\n");
}
static void h_status_bar(drawing *dr, const char *text)
{
    sb_printf(OUT(dr), "status_bar %s\n", text);
}
static blitter *h_blitter_new(drawing *dr, int w, int h)
{
    frontend *fe = dr->handle;
    blitter *bl = smalloc(sizeof *bl);
    bl->id = fe->next_blitter++;
    bl->w = w;
    bl->h = h;
    sb_printf(&fe->out, "blitter_new %d %d %d\n", bl->id, w, h);
    return bl;
}
static void h_blitter_free(drawing *dr, blitter *bl)
{
    sb_printf(OUT(dr), "blitter_free %d\n", bl->id);
    sfree(bl);
}
static void h_blitter_save(drawing *dr, blitter *bl, int x, int y)
{
    sb_printf(OUT(dr), "blitter_save %d %d %d\n", bl->id, x, y);
}
static void h_blitter_load(drawing *dr, blitter *bl, int x, int y)
{
    sb_printf(OUT(dr), "blitter_load %d %d %d\n", bl->id, x, y);
}
static char *h_text_fallback(drawing *dr, const char *const *strings,
                             int nstrings)
{
    (void)dr;
    (void)nstrings;
    return dupstr(strings[0]);
}
static void h_changed_state(drawing *dr, int can_undo, int can_redo)
{
    sb_printf(OUT(dr), "changed_state %d %d\n", can_undo, can_redo);
}
static void h_purging_states(drawing *dr)
{
    sb_printf(OUT(dr), "purging_states\n");
}
static void h_inertia_follow(drawing *dr, bool is_solved)
{
    sb_printf(OUT(dr), "inertia_follow %d\n", (int)is_solved);
}

static const drawing_api harness_drawing = {
    1,
    h_draw_text,
    h_draw_rect,
    h_draw_line,
    h_draw_polygon,
    h_draw_thick_polygon,
    h_draw_circle,
    h_draw_thick_circle,
    h_draw_update,
    h_clip,
    h_unclip,
    h_start_draw,
    h_end_draw,
    h_status_bar,
    h_blitter_new,
    h_blitter_free,
    h_blitter_save,
    h_blitter_load,
    NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL,
    h_text_fallback,
    h_changed_state,
    h_purging_states,
    h_draw_thick_line,
    h_inertia_follow,
};

/* ---- the script ---- */

static unsigned rnd(session *s, unsigned limit)
{
    /* splitmix64: all that matters is that it is the same every time. */
    unsigned long long z = (s->rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    z ^= z >> 31;
    return (unsigned)((z >> 16) % limit);
}

static void save_write(void *ctx, const void *buf, int len)
{
    sb_add(ctx, buf, (size_t)len);
}

struct reader {
    const char *data;
    size_t len, pos;
};

static bool save_read(void *ctx, void *buf, int len)
{
    struct reader *r = ctx;
    if (r->len - r->pos < (size_t)len) return false;
    memcpy(buf, r->data + r->pos, (size_t)len);
    r->pos += (size_t)len;
    return true;
}

static void dump_config(session *s, const char *what, int which)
{
    char *title = NULL;
    config_item *cfg = midend_get_config(s->me, which, &title);
    if (!cfg) {
        sb_printf(&s->out, "%s: none\n", what);
        return;
    }
    sb_printf(&s->out, "%s: title=%s\n", what, title ? title : "(null)");
    for (config_item *i = cfg; i->type != C_END; i++) {
        sb_printf(&s->out, "  name=%s kw=%s ", i->name,
                  which == CFG_PREFS && i->kw ? i->kw : "-");
        switch (i->type) {
          case C_STRING:
            sb_printf(&s->out, "string=%s\n", i->u.string.sval);
            break;
          case C_CHOICES:
            sb_printf(&s->out, "choices=%s kws=%s selected=%d\n",
                      i->u.choices.choicenames,
                      which == CFG_PREFS && i->u.choices.choicekws
                          ? i->u.choices.choicekws : "-",
                      i->u.choices.selected);
            break;
          case C_BOOLEAN:
            sb_printf(&s->out, "boolean=%d\n", (int)i->u.boolean.bval);
            break;
        }
    }
    /* Setting the same values back exercises the other direction. */
    const char *err = midend_set_config(s->me, which, cfg);
    sb_printf(&s->out, "  set: %s\n", err ? err : "ok");
    free_cfg(cfg);
    sfree(title);
}

static void resize(session *s, int w, int h, bool user)
{
    s->w = w;
    s->h = h;
    midend_size(s->me, &s->w, &s->h, user, 1.0);
    sb_printf(&s->out, "size %d %d tilesize %d\n", s->w, s->h,
              midend_tilesize(s->me));
    midend_force_redraw(s->me);
}

/* Lets animations and flashes run to their end, then writes down the
 * state the game has reached. */
static void settle(session *s)
{
    midend_redraw(s->me);
    for (int i = 0; i < 40 && s->timer; i++)
        midend_timer(s->me, 0.04F);

    int x = -1, y = -1, w = -1, h = -1;
    bool has_cursor = midend_get_cursor_location(s->me, &x, &y, &w, &h);
    sb_printf(&s->out, "state: status=%d undo=%d redo=%d cursor=%d %d %d %d %d\n",
              midend_status(s->me), (int)midend_can_undo(s->me),
              (int)midend_can_redo(s->me), (int)has_cursor, x, y, w, h);
    const int labelled[] = { CURSOR_SELECT, CURSOR_SELECT2 };
    for (size_t i = 0; i < lenof(labelled); i++) {
        const char *label = midend_current_key_label(s->me, labelled[i]);
        sb_printf(&s->out, "label %d: %s\n", labelled[i], label ? label : "(null)");
    }
    if (s->g->can_format_as_text_ever && midend_can_format_as_text_now(s->me)) {
        char *text = midend_text_format(s->me);
        sb_printf(&s->out, "text:\n%s\n", text ? text : "(null)");
        sfree(text);
    }
    sb_printf(&s->out, "save:\n");
    midend_serialise(s->me, save_write, &s->out);
    sb_printf(&s->out, "\n");
}

static void dump_game(session *s)
{
    char *id = midend_get_game_id(s->me);
    char *seed = midend_get_random_seed(s->me);
    char *params = midend_get_current_params(s->me, true);
    sb_printf(&s->out, "game id: %s\nseed: %s\nparams: %s\n", id,
              seed ? seed : "(null)", params);
    sfree(id);
    sfree(seed);
    sfree(params);

    int nkeys = 0, arrows = -1;
    key_label *keys = midend_request_keys(s->me, &nkeys, &arrows);
    sb_printf(&s->out, "keys: %d arrows=%d\n", nkeys, arrows);
    for (int i = 0; i < nkeys; i++)
        sb_printf(&s->out, "  key %d %s needs_arrows=%d\n", keys[i].button,
                  keys[i].label ? keys[i].label : "(null)",
                  keys[i].needs_arrows);
    if (keys) free_keys(keys, nkeys);
}

/* The presets, with those of any submenu after its title. */
static void dump_presets(session *s, struct preset_menu *menu, int depth)
{
    for (int i = 0; i < menu->n_entries; i++) {
        struct preset_menu_entry *e = &menu->entries[i];
        char *enc = e->params ? s->g->encode_params(e->params, true) : NULL;
        sb_printf(&s->out, "preset %*s%d: %s = %s\n", depth * 2, "", e->id,
                  e->title, enc ? enc : "(submenu)");
        sfree(enc);
        if (e->submenu)
            dump_presets(s, e->submenu, depth + 1);
    }
}

session *harness_new(const game *g, const char *params, const char *seed)
{
    session *s = calloc(1, sizeof *s);
    s->g = g;
    seed_counter = 0;
    s->me = midend_new(s, g, &harness_drawing, s);

    sb_printf(&s->out, "name=%s winhelp=%s htmlhelp=%s\n", g->name,
              g->winhelp_topic, g->htmlhelp_topic);
    sb_printf(&s->out,
              "can_configure=%d can_solve=%d text=%d tilesize=%d statusbar=%d "
              "timed=%d flags=%d\n",
              (int)g->can_configure, (int)g->can_solve,
              (int)g->can_format_as_text_ever, g->preferred_tilesize,
              (int)g->wants_statusbar, (int)g->is_timed, g->flags);
    sb_printf(&s->out,
              "optional: preset_menu=%d set_public_desc=%d prefs=%d,%d "
              "encode_ui=%d,%d cursor_visibility=%d key_label=%d timing=%d\n",
              g->preset_menu != NULL, g->set_public_desc != NULL,
              g->get_prefs != NULL, g->set_prefs != NULL,
              g->encode_ui != NULL, g->decode_ui != NULL,
              g->android_cursor_visibility != NULL,
              g->current_key_label != NULL, g->timing_state != NULL);

    int id_limit = 0;
    dump_presets(s, midend_get_presets(s->me, &id_limit), 0);

    if (params) {
        game_params *p = g->default_params();
        g->decode_params(p, params);
        const char *err = g->validate_params(p, true);
        char *full = g->encode_params(p, true);
        char *brief = g->encode_params(p, false);
        sb_printf(&s->out, "params %s -> %s / %s: %s\n", params, full, brief,
                  err ? err : "ok");
        sfree(full);
        sfree(brief);
        if (err) {
            g->free_params(p);
            return s;
        }
        midend_set_params(s->me, p);
        g->free_params(p);
    }
    dump_config(s, "settings", CFG_SETTINGS);

    if (seed) {
        /* A seed needs parameters in front of it to be a game id. */
        game_params *p = midend_get_params(s->me);
        char *enc = g->encode_params(p, true);
        char *id = smalloc(strlen(enc) + strlen(seed) + 2);
        sprintf(id, "%s#%s", enc, seed);
        const char *err = midend_game_id(s->me, id);
        sb_printf(&s->out, "id %s: %s\n", id, err ? err : "ok");
        sfree(id);
        sfree(enc);
        g->free_params(p);
    }
    midend_new_game(s->me);
    dump_game(s);

    int ncolours = 0;
    float *colours = midend_colours(s->me, &ncolours);
    sb_printf(&s->out, "colours: %d\n", ncolours);
    for (int i = 0; i < ncolours; i++)
        sb_printf(&s->out, "  %.6f %.6f %.6f\n", colours[3 * i],
                  colours[3 * i + 1], colours[3 * i + 2]);
    sfree(colours);

    resize(s, INT_MAX, INT_MAX, false);
    dump_config(s, "prefs", CFG_PREFS);
    settle(s);
    LEAVE(s);
    return s;
}

static void key(session *s, int x, int y, int button)
{
    int r = midend_process_key(s->me, x, y, button);
    sb_printf(&s->out, "key %d %d %d -> %d\n", x, y, button, r);
}

/* Plays `steps` scripted events. `extra_keys` lists characters this
 * puzzle responds to, which the script mixes in. */
void harness_run(session *s, unsigned script_seed, int steps,
                 const char *extra_keys)
{
    static const int common_keys[] = {
        CURSOR_UP, CURSOR_DOWN, CURSOR_LEFT, CURSOR_RIGHT,
        CURSOR_UP, CURSOR_DOWN, CURSOR_LEFT, CURSOR_RIGHT,
        CURSOR_SELECT, CURSOR_SELECT, CURSOR_SELECT2, '\b', '1', '5', 'x',
    };
    size_t nextra = extra_keys ? strlen(extra_keys) : 0;
    s->rng = 0x5eed0000ULL + script_seed;
    ENTER(s);

    for (int step = 0; step < steps; step++) {
        unsigned what = rnd(s, 100);
        sb_printf(&s->out, "--- step %d\n", step);
        if (what < 40) {
            /* A click or a drag, starting somewhere in or near the puzzle. */
            unsigned b = rnd(s, 10);
            int button = b < 6 ? LEFT_BUTTON : b < 9 ? RIGHT_BUTTON : MIDDLE_BUTTON;
            int x = (int)rnd(s, (unsigned)s->w + 20) - 10;
            int y = (int)rnd(s, (unsigned)s->h + 20) - 10;
            key(s, x, y, button);
            for (unsigned drags = rnd(s, 4); drags > 0; drags--) {
                x += (int)rnd(s, 121) - 60;
                y += (int)rnd(s, 121) - 60;
                key(s, x, y, button + (LEFT_DRAG - LEFT_BUTTON));
            }
            key(s, x, y, button + (LEFT_RELEASE - LEFT_BUTTON));
        } else if (what < 75) {
            int button;
            if (nextra && rnd(s, 3) == 0)
                button = (unsigned char)extra_keys[rnd(s, (unsigned)nextra)];
            else
                button = common_keys[rnd(s, lenof(common_keys))];
            unsigned mod = rnd(s, 12);
            if (mod == 0) button |= MOD_SHFT;
            if (mod == 1) button |= MOD_CTRL;
            key(s, 0, 0, button);
        } else if (what < 82) {
            key(s, 0, 0, UI_UNDO);
        } else if (what < 86) {
            key(s, 0, 0, UI_REDO);
        } else if (what < 89) {
            const char *err = midend_solve(s->me);
            sb_printf(&s->out, "solve: %s\n", err ? err : "ok");
        } else if (what < 91) {
            midend_restart_game(s->me);
            sb_printf(&s->out, "restart\n");
        } else if (what < 93) {
            resize(s, 100 + (int)rnd(s, 900), 100 + (int)rnd(s, 900), true);
        } else if (what < 95) {
            midend_new_game(s->me);
            sb_printf(&s->out, "new game\n");
            dump_game(s);
            midend_force_redraw(s->me);
        } else if (what < 98) {
            /* Save and load in place: nothing observable may change. */
            strbuf save = { NULL, 0, 0 };
            midend_serialise(s->me, save_write, &save);
            struct reader r = { save.data, save.len, 0 };
            const char *err = midend_deserialise(s->me, save_read, &r);
            sb_printf(&s->out, "reload: %s\n", err ? err : "ok");
            free(save.data);
            midend_force_redraw(s->me);
        } else {
            s->cursor_visible = !s->cursor_visible;
            midend_android_cursor_visibility(s->me, s->cursor_visible);
            sb_printf(&s->out, "cursor visible %d\n", (int)s->cursor_visible);
        }
        settle(s);
    }
    LEAVE(s);
}

/* Sends one key or mouse event and records the result. */
void harness_key(session *s, int x, int y, int button)
{
    ENTER(s);
    key(s, x, y, button);
    settle(s);
    LEAVE(s);
}

/* Asks the puzzle to solve itself and records the result. */
void harness_solve(session *s)
{
    ENTER(s);
    const char *err = midend_solve(s->me);
    sb_printf(&s->out, "solve: %s\n", err ? err : "ok");
    settle(s);
    LEAVE(s);
}

/* The transcript so far; owned by the session. */
const char *harness_transcript(session *s, size_t *len)
{
    *len = s->out.len;
    return s->out.data ? s->out.data : "";
}

/* The current game as a save file; free() the result. */
char *harness_save(session *s, size_t *len)
{
    strbuf save = { NULL, 0, 0 };
    midend_serialise(s->me, save_write, &save);
    *len = save.len;
    return save.data;
}

/* Loads a save file; returns NULL or an error message. */
const char *harness_load(session *s, const char *data, size_t len)
{
    struct reader r = { data, len, 0 };
    ENTER(s);
    const char *err = midend_deserialise(s->me, save_read, &r);
    sb_printf(&s->out, "load: %s\n", err ? err : "ok");
    if (!err) {
        midend_force_redraw(s->me);
        settle(s);
    }
    LEAVE(s);
    return err;
}

int harness_status(session *s)
{
    return midend_status(s->me);
}

void harness_free(session *s)
{
    strbuf prefs = { NULL, 0, 0 };
    midend_save_prefs(s->me, save_write, &prefs);
    free(prefs.data);
    midend_free(s->me);
    free(s->out.data);
    free(s);
}
