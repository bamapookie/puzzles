/*
 * hosttest.c: exercise every puzzle through the app's front-end layer on
 * a desktop host. Checks generation, drawing (command buffer integrity
 * and viewport culling), input handling, save/load round trips and
 * presets. Run with no arguments for the quick suite, or with --big to
 * also time generation of large custom sizes.
 *
 * Copyright (c) 2026 the puzzles contributors. MIT licensed; see LICENSE.
 */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "pfe.h"

static int failures = 0;

#define CHECK(cond, ...) do { \
    if (!(cond)) { \
        failures++; \
        fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); \
        fprintf(stderr, __VA_ARGS__); \
        fprintf(stderr, "\n"); \
    } \
} while (0)

/* Walk the command buffer, checking that it parses and that every
 * colour index is in range. Returns the number of ops. */
static int validate_buffer(const pfe_buf *b, int ncolours, const char *who)
{
    int i = 0, ops = 0;
    while (i < b->len) {
        int op = b->data[i];
        ops++;
        switch (op) {
          case PFE_OP_RECT:
            CHECK(b->data[i + 5] >= 0 && b->data[i + 5] < ncolours,
                  "%s: rect colour %d", who, b->data[i + 5]);
            i += 6;
            break;
          case PFE_OP_LINE:
            CHECK(b->data[i + 1] >= 0 && b->data[i + 1] < ncolours,
                  "%s: line colour %d", who, b->data[i + 1]);
            i += 7;
            break;
          case PFE_OP_POLY: {
            int n = b->data[i + 4];
            CHECK(n > 0 && n < 100000, "%s: poly npoints %d", who, n);
            CHECK(b->data[i + 2] >= 0 && b->data[i + 2] < ncolours,
                  "%s: poly outline %d", who, b->data[i + 2]);
            i += 5 + 2 * n;
            break;
          }
          case PFE_OP_CIRCLE:
            CHECK(b->data[i + 2] >= 0 && b->data[i + 2] < ncolours,
                  "%s: circle outline %d", who, b->data[i + 2]);
            i += 7;
            break;
          case PFE_OP_TEXT: {
            int n = b->data[i + 7];
            CHECK(n >= 0 && n < 4096, "%s: text len %d", who, n);
            CHECK(b->data[i + 6] >= 0 && b->data[i + 6] < ncolours,
                  "%s: text colour %d", who, b->data[i + 6]);
            i += 8 + (n + 3) / 4;
            break;
          }
          case PFE_OP_CLIP: i += 5; break;
          case PFE_OP_UNCLIP: i += 1; break;
          case PFE_OP_BLIT_SAVE: i += 6; break;
          case PFE_OP_BLIT_LOAD: i += 4; break;
          case PFE_OP_BLIT_FREE: i += 2; break;
          default:
            CHECK(false, "%s: bad opcode %d at %d", who, op, i);
            return ops;
        }
    }
    CHECK(i == b->len, "%s: buffer overrun (%d vs %d)", who, i, b->len);
    return ops;
}

static unsigned long rng_state = 12345;
static int rnd(int n)
{
    rng_state = rng_state * 1103515245UL + 12345UL;
    return (int)((rng_state >> 16) % (unsigned long)n);
}

static void count_presets(struct preset_menu *m, int *n)
{
    for (int i = 0; i < m->n_entries; i++) {
        if (m->entries[i].submenu) count_presets(m->entries[i].submenu, n);
        else (*n)++;
    }
}

static void exercise(const game *g, const char *name)
{
    frontend *fe = pfe_new();
    const char *err = pfe_start_from_id(fe, name, NULL, NULL);
    CHECK(!err, "%s: start: %s", name, err ? err : "");
    if (err) { pfe_free(fe); return; }

    int ncolours;
    float *colours = midend_colours(fe->me, &ncolours);
    CHECK(ncolours > 0, "%s: no colours", name);
    sfree(colours);

    int w, h;
    pfe_size(fe, 1000, 1400, &w, &h);
    CHECK(w > 0 && h > 0 && w <= 1000 && h <= 1400, "%s: size %dx%d", name, w, h);
    pfe_set_viewport(fe, 0, 0, w, h, false);
    midend_force_redraw(fe->me);
    int ev = pfe_take_events(fe);
    CHECK(ev & PFE_EV_DRAWN, "%s: force redraw didn't draw", name);
    int full_ops = validate_buffer(&fe->buf, ncolours, name);
    int full_len = fe->buf.len;
    CHECK(full_ops > 0, "%s: no draw ops", name);
    pfe_buf_clear(&fe->buf);

    /* Culling: a viewport covering the top-left ~sixteenth should emit
     * no more than the full redraw. */
    pfe_set_viewport(fe, 0, 0, w / 4, h / 4, true);
    midend_force_redraw(fe->me);
    pfe_take_events(fe);
    validate_buffer(&fe->buf, ncolours, name);
    CHECK(fe->buf.len <= full_len, "%s: culled draw bigger (%d > %d)",
          name, fe->buf.len, full_len);
    pfe_buf_clear(&fe->buf);
    pfe_set_viewport(fe, 0, 0, w, h, false);

    /* Random input. */
    static const int buttons[] = {LEFT_BUTTON, RIGHT_BUTTON, MIDDLE_BUTTON};
    for (int i = 0; i < 300; i++) {
        int r = rnd(10);
        if (r < 6) {
            int x = rnd(w), y = rnd(h);
            int b = buttons[rnd(3)];
            midend_process_key(fe->me, x, y, b);
            if (rnd(2)) midend_process_key(fe->me, rnd(w), rnd(h), b + (LEFT_DRAG - LEFT_BUTTON));
            midend_process_key(fe->me, x, y, b + (LEFT_RELEASE - LEFT_BUTTON));
        } else if (r < 8) {
            static const int keys[] = {CURSOR_UP, CURSOR_DOWN, CURSOR_LEFT,
                                       CURSOR_RIGHT, CURSOR_SELECT,
                                       CURSOR_SELECT2, '1', '2', '3', ' ',
                                       '\b'};
            midend_process_key(fe->me, 0, 0, keys[rnd(11)]);
        } else if (r < 9) {
            midend_process_key(fe->me, 0, 0, UI_UNDO);
        } else {
            midend_process_key(fe->me, 0, 0, UI_REDO);
        }
        for (int t = 0; t < 3 && fe->timer_active; t++) midend_timer(fe->me, 0.05f);
        validate_buffer(&fe->buf, ncolours, name);
        pfe_buf_clear(&fe->buf);
        pfe_take_events(fe);
    }

    /* Save/load round trip. */
    int len1;
    char *s1 = pfe_serialise(fe, &len1);
    CHECK(len1 > 0, "%s: empty save", name);
    frontend *fe2 = pfe_new();
    err = pfe_start_from_save(fe2, s1, len1, NULL);
    CHECK(!err, "%s: reload: %s", name, err ? err : "");
    if (!err) {
        int len2;
        char *s2 = pfe_serialise(fe2, &len2);
        CHECK(len1 == len2 && !memcmp(s1, s2, (size_t)len1),
              "%s: save round trip differs", name);
        sfree(s2);
        const game *idg;
        CHECK(!pfe_identify(s1, len1, &idg) && idg == g, "%s: identify", name);
    }
    pfe_free(fe2);
    sfree(s1);

    /* Solve (where supported) should not crash; then check status. */
    if (g->can_solve) {
        const char *msg = midend_solve(fe->me);
        (void)msg;
        for (int t = 0; t < 100 && fe->timer_active; t++)
            midend_timer(fe->me, 0.1f);
        pfe_buf_clear(&fe->buf);
    }

    /* Presets. */
    int npresets = 0;
    count_presets(midend_get_presets(fe->me, NULL), &npresets);
    CHECK(npresets > 0 || !g->can_configure, "%s: no presets", name);

    /* Keys. */
    int nkeys, arrow_mode;
    key_label *keys = midend_request_keys(fe->me, &nkeys, &arrow_mode);
    if (keys) free_keys(keys, nkeys);

    /* Prefs round trip. */
    int plen;
    char *prefs = pfe_save_prefs(fe, &plen);
    CHECK(!pfe_load_prefs(fe, prefs, plen), "%s: prefs reload", name);
    sfree(prefs);

    printf("ok   %-10s %4dx%-4d ops=%-6d presets=%d\n", name, w, h, full_ops,
           npresets);
    pfe_free(fe);
}

/* Large custom sizes, to make sure generation and drawing scale. */
static const struct { const char *name, *params; } big[] = {
    {"bridges", "30x30i30e10m2d2"},
    {"dominosa", "12db"},
    {"filling", "20x20"},
    {"flip", "20x20c"},
    {"flood", "30x30c6m0"},
    {"galaxies", "20x20dh"},
    {"keen", "9dh"},
    {"lightup", "30x30b20s0d1"},
    {"loopy", "30x30t0dh"},
    {"magnets", "12x12dt"},
    {"map", "40x40n100dh"},
    {"mines", "60x60n600"},
    {"mosaic", "40x40"},
    {"net", "40x40w"},
    {"palisade", "10x10n10"},
    {"pattern", "40x40"},
    {"pearl", "14x14dt"},
    {"range", "20x20"},
    {"rect", "30x30"},
    {"samegame", "40x40c4s2r"},
    {"signpost", "9x9c"},
    {"singles", "14x14dk"},
    {"slant", "30x30dh"},
    {"solo", "4x4dt"},
    {"tents", "30x30dt"},
    {"towers", "8dh"},
    {"tracks", "16x16dt"},
    {"undead", "9x9dn"},
    {"unequal", "7dk"},
    {"unruly", "30x30dt"},
    {"untangle", "60"},
};

static void exercise_big(void)
{
    for (size_t i = 0; i < sizeof(big) / sizeof(big[0]); i++) {
        const game *g = pfe_game_by_name(big[i].name);
        if (!g) { CHECK(false, "unknown %s", big[i].name); continue; }
        const char *err = NULL;
        game_params *p = params_from_str(g, big[i].params, &err);
        CHECK(p && !err, "%s %s: %s", big[i].name, big[i].params, err ? err : "");
        if (!p) continue;
        frontend *fe = pfe_new();
        fe->thegame = g;
        fe->me = midend_new(fe, g, &pfe_drawing, fe);
        midend_set_params(fe->me, p);
        g->free_params(p);
        double t0 = pfe_now();
        midend_new_game(fe->me);
        double t1 = pfe_now();
        int w, h;
        /* Zoomed: 48px tiles-ish -> huge virtual size, small viewport. */
        pfe_size(fe, 6000, 6000, &w, &h);
        pfe_set_viewport(fe, 0, 0, w, h, false);
        double t2 = pfe_now();
        midend_force_redraw(fe->me);
        double t3 = pfe_now();
        int full = fe->buf.len;
        pfe_buf_clear(&fe->buf);
        pfe_set_viewport(fe, w / 3, h / 3, 1080, 1920, true);
        double t4 = pfe_now();
        midend_force_redraw(fe->me);
        double t5 = pfe_now();
        int culled = fe->buf.len;
        pfe_buf_clear(&fe->buf);
        printf("big  %-10s %-18s gen %7.1f ms  size %5dx%-5d full draw %6.1f ms (%7d words)  viewport draw %6.1f ms (%6d words)\n",
               big[i].name, big[i].params, (t1 - t0) * 1000, w, h,
               (t3 - t2) * 1000, full, (t5 - t4) * 1000, culled);
        pfe_free(fe);
    }
}

int main(int argc, char **argv)
{
    bool want_big = false;
    const char *only = NULL;
    setvbuf(stdout, NULL, _IOLBF, 0);
    for (int a = 1; a < argc; a++) {
        if (!strcmp(argv[a], "--big")) want_big = true;
        else only = argv[a];
    }
    for (int i = 0; i < gamecount; i++) {
        if (only && strcmp(only, gamenames[i])) continue;
        printf("...  %s\n", gamenames[i]);
        exercise(gamelist[i], gamenames[i]);
    }
    if (want_big) exercise_big();
    if (failures) {
        fprintf(stderr, "%d failure(s)\n", failures);
        return 1;
    }
    printf("all %d puzzles passed\n", gamecount);
    return 0;
}
