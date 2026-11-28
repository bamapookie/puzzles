/*
 * gen_main.c: generate a new game in a separate process.
 *
 * Generating very large or very hard puzzles can take a long time, and
 * the generators can't be interrupted, so the app runs them in a child
 * process which it can kill if the user cancels.
 *
 * Usage: puzzlesgen <name> [<params> | --seed <seed> | --desc <desc>]
 * Writes a complete saved game (which includes the solution aux info)
 * to standard output.
 *
 * Copyright (c) 2026 the puzzles contributors. MIT licensed; see LICENSE.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "pfe.h"

#define USAGE "Usage: puzzlesgen <name> [<params> | --seed <seed> | --desc <desc>]\n"

static void write_out(void *ctx, const void *buf, int len)
{
    (void)ctx;
    const char *p = (const char *)buf;
    while (len > 0) {
        ssize_t n = write(1, p, (size_t)len);
        if (n <= 0) exit(2);
        p += n;
        len -= (int)n;
    }
}

int main(int argc, const char *argv[])
{
    if (argc < 2 || argc > 4) {
        fputs(USAGE, stderr);
        return 1;
    }
    int defmode = DEF_PARAMS;
    if (argc == 4) {
        if (!strcmp(argv[2], "--seed")) {
            defmode = DEF_SEED;
        } else if (!strcmp(argv[2], "--desc")) {
            defmode = DEF_DESC;
        } else {
            fputs(USAGE, stderr);
            return 1;
        }
    }

    const game *g = pfe_game_by_name(argv[1]);
    if (!g) {
        fprintf(stderr, "Puzzle name not recognised\n");
        return 1;
    }

    frontend *fe = pfe_new();
    fe->thegame = g;
    fe->me = midend_new(fe, g, &pfe_null_drawing, fe);

    const char *error = NULL;
    if (defmode == DEF_PARAMS) {
        game_params *params = params_from_str(
            g, (argc >= 3 && argv[2][0]) ? argv[2] : NULL, &error);
        if (!error) {
            midend_set_params(fe->me, params);
            g->free_params(params);
        }
    } else {
        char *tmp = dupstr(argv[3]);
        error = midend_game_id_int(fe->me, tmp, defmode, false);
        sfree(tmp);
    }
    if (error) {
        fprintf(stderr, "%s\n", error);
        return 1;
    }
    midend_new_game(fe->me);
    /* A full save rather than just a description: the aux info holds
     * the solution, which makes Solve instant later. */
    midend_serialise(fe->me, write_out, NULL);
    return 0;
}
