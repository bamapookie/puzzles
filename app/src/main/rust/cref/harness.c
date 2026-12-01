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

/* The app's own front end (src/frontend.rs) is tested on the Rust
 * mid-end as well, and the mid-end has only these names to call. Each of
 * the app's front ends begins with a pointer to a marker, by which the
 * calls meant for it are told apart and passed on. On the C mid-end,
 * where these names are renamed, there is no such thing. */
#ifdef activate_timer
#define APPS(fe) false
#define pfe_frontend_default_colour(fe, output) ((void)0)
#define pfe_activate_timer(fe) ((void)0)
#define pfe_deactivate_timer(fe) ((void)0)
#define pfe_android_completed(fe) ((void)0)
#define pfe_allow_flash(fe) 1
#else
extern const char pfe_marker;
void pfe_frontend_default_colour(frontend *fe, float *output);
void pfe_activate_timer(frontend *fe);
void pfe_deactivate_timer(frontend *fe);
void pfe_android_completed(frontend *fe);
int pfe_allow_flash(frontend *fe);
#define APPS(fe) ((fe) && *(const char *const *)(fe) == &pfe_marker)
#endif

void frontend_default_colour(frontend *fe, float *output)
{
    if (APPS(fe)) {
        pfe_frontend_default_colour(fe, output);
        return;
    }
    output[0] = 0.9F;
    output[1] = 0.85F;
    output[2] = 0.8F;
}

void activate_timer(frontend *fe)
{
    if (APPS(fe)) {
        pfe_activate_timer(fe);
        return;
    }
    if (!fe->timer) sb_printf(&fe->out, "timer on\n");
    fe->timer = true;
}

void deactivate_timer(frontend *fe)
{
    if (APPS(fe)) {
        pfe_deactivate_timer(fe);
        return;
    }
    if (fe->timer) sb_printf(&fe->out, "timer off\n");
    fe->timer = false;
}

void android_completed(frontend *fe)
{
    if (APPS(fe)) {
        pfe_android_completed(fe);
        return;
    }
    sb_printf(&fe->out, "completed\n");
}

int allow_flash(frontend *fe)
{
    if (APPS(fe)) return pfe_allow_flash(fe);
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

/* ---- a script aimed at the mid-end itself ---- */

static void dump_prefs_file(session *s)
{
    strbuf prefs = { NULL, 0, 0 };
    midend_save_prefs(s->me, save_write, &prefs);
    sb_printf(&s->out, "prefs file:\n");
    sb_add(&s->out, prefs.data ? prefs.data : "", prefs.len);
    sb_printf(&s->out, "end of prefs file\n");
    free(prefs.data);
}

static void load_prefs(session *s, const char *text, size_t len)
{
    struct reader r = { text, len, 0 };
    const char *err = midend_load_prefs(s->me, save_read, &r);
    sb_printf(&s->out, "load prefs: %s\n", err ? err : "ok");
    dump_prefs_file(s);
}

/* After a game ID or new settings have been taken, the front end makes
 * the game they ask for. */
static void fresh_game(session *s)
{
    midend_new_game(s->me);
    sb_printf(&s->out, "new game, preset %d\n", midend_which_preset(s->me));
    dump_game(s);
    resize(s, INT_MAX, INT_MAX, false);
}

static void try_id(session *s, const char *id)
{
    static const char *const modes[] = { "params", "seed", "desc" };
    for (int mode = DEF_PARAMS; mode <= DEF_DESC; mode++) {
        const char *err = midend_game_id_int(s->me, id, mode, true);
        sb_printf(&s->out, "check id %s as %s: %s\n", id, modes[mode],
                  err ? err : "ok");
    }
    const char *err = midend_game_id(s->me, id);
    sb_printf(&s->out, "id %s: %s\n", id, err ? err : "ok");
    if (!err)
        fresh_game(s);
}

/* One line of a save file: where it starts, and where its value does. */
struct line {
    size_t start, value, end;          /* end is past the newline */
};

static size_t split_lines(const strbuf *save, struct line *lines, size_t max)
{
    size_t n = 0, pos = 0;
    while (pos < save->len && n < max) {
        size_t colon = pos + 8, vlen = 0, p = colon + 1;
        while (p < save->len && save->data[p] != ':')
            vlen = vlen * 10 + (size_t)(save->data[p++] - '0');
        lines[n].start = pos;
        lines[n].value = p + 1;
        lines[n].end = p + 1 + vlen + 1;
        pos = lines[n++].end;
    }
    return n;
}

static void add_line(strbuf *out, const char *key, const char *value,
                     size_t len)
{
    sb_printf(out, "%-8s:%d:", key, (int)len);
    sb_add(out, value, len);
    sb_add(out, "\n", 1);
}

/* Loads the present game back in after spoiling the save file one way
 * or another. Whatever is refused must leave the game as it was. */
static void spoiled_load(session *s)
{
    strbuf save = { NULL, 0, 0 }, bad = { NULL, 0, 0 };
    struct line lines[400];
    midend_serialise(s->me, save_write, &save);
    size_t n = split_lines(&save, lines, lenof(lines));
    size_t k = rnd(s, (unsigned)n);
    char key[9];
    memcpy(key, save.data + lines[k].start, 8);
    key[8] = '\0';
    key[strcspn(key, " ")] = '\0';
    unsigned how = rnd(s, 12);
    sb_printf(&s->out, "spoil %u line %d (%s)\n", how, (int)k, key);

    if (how == 0) {
        /* Cut short. */
        sb_add(&bad, save.data, rnd(s, (unsigned)save.len));
    } else if (how == 1) {
        /* A line gone. Without its solution a game is still a game, but
         * the puzzle must then solve it unaided, which is another test. */
        if (!strcmp(key, "AUXINFO"))
            k = 0;
        sb_add(&bad, save.data, lines[k].start);
        sb_add(&bad, save.data + lines[k].end, save.len - lines[k].end);
    } else if (how == 2) {
        /* A line twice. */
        sb_add(&bad, save.data, lines[k].end);
        sb_add(&bad, save.data + lines[k].start, save.len - lines[k].start);
    } else if (how == 3) {
        /* Windows line endings. */
        for (size_t i = 0; i < n; i++) {
            sb_add(&bad, save.data + lines[i].start,
                   lines[i].end - 1 - lines[i].start);
            sb_add(&bad, "\r\n", 2);
        }
    } else if (how == 4) {
        /* A line no version knows, which is passed over. */
        sb_add(&bad, save.data, lines[k].end);
        add_line(&bad, "FUTURE", "who knows", 9);
        sb_add(&bad, save.data + lines[k].end, save.len - lines[k].end);
    } else if (how == 5) {
        /* A line that is not in the form of one. */
        static const char *const junk[] = {
            "SHORT:3:abc\n", "NOLENGTH:abc\n", "TOOLONGKEY:3:abc\n",
            "MOVE    :99999999999:abc\n", "MOVE    :-1:abc\n",
        };
        sb_add(&bad, save.data, lines[k].end);
        const char *j = junk[rnd(s, lenof(junk))];
        sb_add(&bad, j, strlen(j));
        sb_add(&bad, save.data + lines[k].end, save.len - lines[k].end);
    } else if (how == 6) {
        /* A character that may not be in a save file; in a seed it may. */
        sb_add(&bad, save.data, lines[k].value);
        size_t len = lines[k].end - 1 - lines[k].value;
        if (len > 0) {
            sb_add(&bad, "\x01", 1);
            sb_add(&bad, save.data + lines[k].value + 1, save.len - lines[k].value - 1);
        } else {
            sb_add(&bad, save.data + lines[k].value, save.len - lines[k].value);
        }
    } else {
        /* Another value on a line where the mid-end reads it. */
        static const char *const values[] = {
            "", "0", "1", "-1", "2", "99", "zz", "0x0", "12.5", "1e3",
        };
        const char *v = values[rnd(s, lenof(values))];
        static const char *const keys[] = {
            "SAVEFILE", "VERSION", "GAME", "PARAMS", "CPARAMS", "DESC",
            "NSTATES", "STATEPOS", "TIME", "MOVE", "SEED", "PRIVDESC",
        };
        const char *target = keys[rnd(s, lenof(keys))];
        bool found = false;
        for (size_t i = 0; i < n; i++) {
            char name[9];
            memcpy(name, save.data + lines[i].start, 8);
            name[8] = '\0';
            name[strcspn(name, " ")] = '\0';
            if (!found && !strcmp(name, target)) {
                add_line(&bad, name, v, strlen(v));
                found = true;
            } else {
                sb_add(&bad, save.data + lines[i].start,
                       lines[i].end - lines[i].start);
            }
        }
        sb_printf(&s->out, "  %s = \"%s\" (%s)\n", target, v,
                  found ? "there" : "not there");
    }

    char *name = NULL;
    struct reader r1 = { bad.data ? bad.data : "", bad.len, 0 };
    const char *err = identify_game(&name, save_read, &r1);
    sb_printf(&s->out, "identify: %s / %s\n", err ? err : "ok",
              name ? name : "(null)");
    sfree(name);

    struct reader r2 = { bad.data ? bad.data : "", bad.len, 0 };
    err = midend_deserialise(s->me, save_read, &r2);
    sb_printf(&s->out, "spoiled load: %s\n", err ? err : "ok");
    if (!err)
        midend_force_redraw(s->me);
    free(save.data);
    free(bad.data);
}

static void try_prefs(session *s)
{
    strbuf prefs = { NULL, 0, 0 }, changed = { NULL, 0, 0 };
    midend_save_prefs(s->me, save_write, &prefs);
    unsigned how = rnd(s, 10);
    sb_printf(&s->out, "prefs %u\n", how);
    if (how < 4) {
        /* Another value for one of the lines. */
        static const char *const values[] = {
            "true", "false", "", "maybe", "true\n false", "TRUE",
        };
        size_t nlines = 0;
        for (size_t i = 0; i < prefs.len; i++)
            nlines += prefs.data[i] == '\n';
        size_t pick = nlines ? rnd(s, (unsigned)nlines) : 0, line = 0;
        const char *v = values[rnd(s, lenof(values))];
        for (size_t i = 0; i < prefs.len; i++) {
            if (line == pick && prefs.data[i] == '=') {
                sb_add(&changed, "=", 1);
                sb_add(&changed, v, strlen(v));
                while (i + 1 < prefs.len && prefs.data[i + 1] != '\n')
                    i++;
            } else {
                sb_add(&changed, prefs.data + i, 1);
            }
            if (prefs.data[i] == '\n')
                line++;
        }
    } else if (how == 4) {
        /* Comments, empty lines and a preference from the future. */
        sb_printf(&changed, "# a comment\n\nnot-yet-invented=7\n");
        sb_add(&changed, prefs.data, prefs.len);
        sb_printf(&changed, "# and one with no end");
    } else if (how == 5) {
        /* The last new line missing. */
        sb_add(&changed, prefs.data, prefs.len ? prefs.len - 1 : 0);
    } else if (how == 6) {
        sb_add(&changed, prefs.data, prefs.len);
        sb_printf(&changed, "one-key-shortcuts");
    } else if (how == 7) {
        sb_printf(&changed, "one-key-shortcuts\n");
        sb_add(&changed, prefs.data, prefs.len);
    } else if (how == 8) {
        sb_printf(&changed, "one-key-shortcuts=false\n");
    } else {
        sb_printf(&changed, "one-key-shortcuts=true\none-key-shortcuts=false\n"
                            "one-key-shortcuts=true");
    }
    load_prefs(s, changed.data ? changed.data : "", changed.len);
    free(prefs.data);
    free(changed.data);
}

/* Plays `steps` scripted events of the kinds that are the mid-end's own
 * business: its keys, game IDs, presets, preferences, sizes, and save
 * files that are not what they should be. */
void harness_midend(session *s, unsigned script_seed, int steps)
{
    static const int keys[] = {
        'n', 'N', 'u', 'U', 'r', 'R', 'q', 'Q', '*', '#',
        0x0E, 0x1A, 0x1F, 0x12, 0x19, 0x13, 0x11,
        MOD_CTRL | 'z', MOD_CTRL | MOD_SHFT | 'z', MOD_CTRL | 'y',
        MOD_CTRL | 'r', MOD_CTRL | 'n', MOD_SHFT | 'u', MOD_CTRL | '1',
        MOD_CTRL | 'Z', MOD_SHFT | MOD_CTRL | 'Z', MOD_CTRL | 's',
        '\r', '\n', ' ', 0x7F, '\t', MOD_CTRL | '\t', MOD_SHFT | '\t',
        UI_NEWGAME, UI_QUIT, UI_SOLVE, UI_UNDO, UI_REDO,
        UI_UNDO, UI_UNDO, UI_REDO, 'u', 'u', 'r',
        MOD_NUM_KEYPAD | '5', MOD_NUM_KEYPAD | 'x', '5',
        MOD_CTRL | CURSOR_UP, MOD_SHFT | CURSOR_LEFT, MOD_NUM_KEYPAD | CURSOR_DOWN,
        CURSOR_SELECT, CURSOR_SELECT2, CURSOR_RIGHT, CURSOR_DOWN,
    };
    s->rng = 0x3e0d0000ULL + script_seed;
    ENTER(s);

    for (int step = 0; step < steps; step++) {
        unsigned what = rnd(s, 100);
        sb_printf(&s->out, "--- midend step %d\n", step);
        if (what < 30) {
            key(s, 0, 0, keys[rnd(s, lenof(keys))]);
        } else if (what < 45) {
            /* Mouse buttons in no sensible order. */
            for (unsigned i = 2 + rnd(s, 5); i > 0; i--) {
                int x = (int)rnd(s, (unsigned)s->w + 20) - 10;
                int y = (int)rnd(s, (unsigned)s->h + 20) - 10;
                key(s, x, y, LEFT_BUTTON + (int)rnd(s, 9));
            }
        } else if (what < 55) {
            /* Game IDs, good and bad. */
            unsigned which = rnd(s, 12);
            char *id = NULL;
            if (which == 0) {
                id = midend_get_game_id(s->me);
            } else if (which == 1) {
                id = midend_get_random_seed(s->me);
                if (!id) id = dupstr("#fallback");
            } else if (which == 2) {
                id = midend_get_current_params(s->me, rnd(s, 2));
            } else if (which == 3) {
                /* The description alone, and the same with the wrong
                 * parameters in front. */
                char *full = midend_get_game_id(s->me);
                id = dupstr(strchr(full, ':'));
                sfree(full);
            } else if (which == 4) {
                char *full = midend_get_game_id(s->me);
                char *params = midend_get_current_params(s->me, false);
                id = smalloc(strlen(full) + strlen(params) + 8);
                sprintf(id, "%s#%u", params, rnd(s, 1000));
                sfree(full);
                sfree(params);
            } else {
                static const char *const ids[] = {
                    "", ":", "#", "zz#1", "0x0:zz", "#seed", ":desc",
                    "a:b#c", "a#b:c", "#12345", "zz",
                };
                id = dupstr(ids[rnd(s, lenof(ids))]);
            }
            try_id(s, id);
            sfree(id);
        } else if (what < 60) {
            /* The seed and the game ID as the configuration boxes give
             * and take them. */
            int which = rnd(s, 2) ? CFG_SEED : CFG_DESC;
            char *title = NULL;
            config_item *cfg = midend_get_config(s->me, which, &title);
            if (cfg) {
                unsigned change = rnd(s, 4);
                char *v = cfg[0].u.string.sval;
                sb_printf(&s->out, "box %d: %s = %s\n", which, title, v);
                if (change == 1 && strpbrk(v, ":#")) {
                    /* What follows the parameters, by itself. */
                    char *rest = dupstr(strpbrk(v, ":#") + 1);
                    sfree(v);
                    cfg[0].u.string.sval = rest;
                } else if (change == 2) {
                    sfree(v);
                    cfg[0].u.string.sval = dupstr(which == CFG_SEED ? "4321" : "!!");
                }
                const char *err = midend_set_config(s->me, which, cfg);
                sb_printf(&s->out, "set box %s: %s\n", cfg[0].u.string.sval,
                          err ? err : "ok");
                free_cfg(cfg);
                sfree(title);
                if (!err)
                    fresh_game(s);
            } else {
                sb_printf(&s->out, "box %d: none\n", which);
            }
        } else if (what < 65) {
            /* One of the first few presets. */
            int limit = -1;
            struct preset_menu *menu = midend_get_presets(s->me, &limit);
            int pick = (int)rnd(s, menu->n_entries < 3 ? (unsigned)menu->n_entries : 3);
            struct preset_menu_entry *e = &menu->entries[pick];
            const char *enc = midend_android_preset_menu_get_encoded_params(s->me, e->id);
            sb_printf(&s->out, "preset %d of %d (limit %d): %s, found %d\n",
                      e->id, menu->n_entries, limit, enc ? enc : "(submenu)",
                      preset_menu_lookup_by_id(menu, e->id) == e->params);
            if (e->params) {
                midend_set_params(s->me, e->params);
                fresh_game(s);
            }
        } else if (what < 70) {
            /* The settings box, to a parameter string and back in. */
            char *title = NULL, *enc = NULL;
            config_item *cfg = midend_get_config(s->me, CFG_SETTINGS, &title);
            const char *err = midend_config_to_encoded_params(s->me, cfg, &enc);
            sb_printf(&s->out, "settings as params: %s / %s\n",
                      err ? err : "ok", enc ? enc : "(null)");
            if (enc && rnd(s, 2)) {
                try_id(s, enc);
            }
            sfree(enc);
            free_cfg(cfg);
            sfree(title);
            int nkeys = 0, arrows = -1;
            game_params *p = midend_get_params(s->me);
            key_label *keys = midend_request_keys_by_game(&nkeys, s->g, p, &arrows, rnd(s, 2));
            sb_printf(&s->out, "keys by game: %d arrows=%d\n", nkeys, arrows);
            if (keys) free_keys(keys, nkeys);
            s->g->free_params(p);
        } else if (what < 78) {
            try_prefs(s);
        } else if (what < 90) {
            spoiled_load(s);
        } else if (what < 95) {
            /* Sizes at other pixel ratios: whole ones only. The C mid-end
             * keeps the ratio a size was chosen at in an int, so any
             * other is cut down, and one below 1 becomes a division by
             * zero. */
            static const double ratios[] = { 1.0, 2.0, 3.0, 1.0, 4.0 };
            double dpr = ratios[rnd(s, lenof(ratios))];
            bool user = rnd(s, 3) == 0;
            if (rnd(s, 4) == 0) {
                midend_reset_tilesize(s->me);
                sb_printf(&s->out, "tilesize reset\n");
            }
            s->w = 200 + (int)rnd(s, 1800);
            s->h = 200 + (int)rnd(s, 1800);
            sb_printf(&s->out, "fit %d %d user=%d dpr=%g: ", s->w, s->h, (int)user, dpr);
            midend_size(s->me, &s->w, &s->h, user, dpr);
            sb_printf(&s->out, "size %d %d tilesize %d\n", s->w, s->h,
                      midend_tilesize(s->me));
            midend_force_redraw(s->me);
        } else if (what < 97) {
            midend_freeze_timer(s->me, 0.5F);
            sb_printf(&s->out, "frozen\n");
            s->timer = false;
            midend_stop_anim(s->me);
        } else {
            midend_purge_states(s->me);
            sb_printf(&s->out, "purged\n");
        }
        settle(s);
    }
    LEAVE(s);
}

/* Fits the game into a space at a device pixel ratio, and says what
 * tile size and size that gives. */
int harness_fit(session *s, int *w, int *h, bool user, double dpr)
{
    ENTER(s);
    midend_size(s->me, w, h, user, dpr);
    s->w = *w;
    s->h = *h;
    sb_printf(&s->out, "fit user=%d dpr=%g: size %d %d tilesize %d\n",
              (int)user, dpr, *w, *h, midend_tilesize(s->me));
    midend_force_redraw(s->me);
    LEAVE(s);
    return midend_tilesize(s->me);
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
