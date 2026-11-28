/*
 * jni_bridge.c: JNI entry points for dev.binaryinfinity.puzzles.engine.NativeBridge.
 *
 * The bridge is deliberately "flat": the Kotlin side holds an opaque
 * handle and calls static functions. Nothing here calls back into the
 * JVM; drawing is collected in a command buffer (see pfe.h) and fetched
 * with takeDraw(), and state changes are reported through takeEvents().
 *
 * Structured results (presets, configuration dialogs, keys) are passed as
 * strings using the ASCII unit separator (0x1f) between fields and the
 * record separator (0x1e) between records.
 *
 * Copyright (c) 2026 the puzzles contributors. MIT licensed; see LICENSE.
 */
#include <jni.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "pfe.h"

#define US "\x1f"
#define RS "\x1e"

#define FE(h) ((frontend *)(intptr_t)(h))

static jclass IllegalArgumentException;

static void throw_iae(JNIEnv *env, const char *msg)
{
    (*env)->ThrowNew(env, IllegalArgumentException, msg ? msg : "error");
}

/* Growable string builder. */
typedef struct sb {
    char *s;
    size_t len, cap;
} sb;

static void sb_add(sb *b, const char *t)
{
    if (!t) t = "";
    size_t n = strlen(t);
    if (b->len + n + 1 > b->cap) {
        size_t ncap = b->cap ? b->cap : 256;
        while (ncap < b->len + n + 1) ncap *= 2;
        b->s = sresize(b->s, ncap, char);
        b->cap = ncap;
    }
    memcpy(b->s + b->len, t, n + 1);
    b->len += n;
}

static void sb_addi(sb *b, int v)
{
    char tmp[32];
    snprintf(tmp, sizeof tmp, "%d", v);
    sb_add(b, tmp);
}

static jstring sb_finish(JNIEnv *env, sb *b)
{
    jstring ret = (*env)->NewStringUTF(env, b->s ? b->s : "");
    sfree(b->s);
    return ret;
}

/* Copies a Java string into a malloc'd C string (NULL for null). */
static char *jdup(JNIEnv *env, jstring js)
{
    if (!js) return NULL;
    const char *c = (*env)->GetStringUTFChars(env, js, NULL);
    char *ret = dupstr(c);
    (*env)->ReleaseStringUTFChars(env, js, c);
    return ret;
}

static const char *internal_name(const game *g)
{
    for (int i = 0; i < gamecount; i++)
        if (gamelist[i] == g) return gamenames[i];
    return "";
}

/* ------------------------------------------------------------------ */

static jlong n_create(JNIEnv *env, jclass cls, jstring jname, jstring jid,
                      jstring jprefs)
{
    char *name = jdup(env, jname), *id = jdup(env, jid),
         *prefs = jdup(env, jprefs);
    frontend *fe = pfe_new();
    const char *err = pfe_start_from_id(fe, name, id, prefs);
    sfree(name);
    sfree(id);
    sfree(prefs);
    if (err) {
        throw_iae(env, err);
        pfe_free(fe);
        return 0;
    }
    return (jlong)(intptr_t)fe;
}

static jlong n_load(JNIEnv *env, jclass cls, jstring jsave, jstring jprefs)
{
    char *save = jdup(env, jsave), *prefs = jdup(env, jprefs);
    frontend *fe = pfe_new();
    const char *err = pfe_start_from_save(fe, save, (int)strlen(save), prefs);
    sfree(save);
    sfree(prefs);
    if (err) {
        throw_iae(env, err);
        pfe_free(fe);
        return 0;
    }
    return (jlong)(intptr_t)fe;
}

static jstring n_identify(JNIEnv *env, jclass cls, jstring jsave)
{
    char *save = jdup(env, jsave);
    const game *g;
    const char *err = pfe_identify(save, (int)strlen(save), &g);
    sfree(save);
    if (err) {
        throw_iae(env, err);
        return NULL;
    }
    return (*env)->NewStringUTF(env, internal_name(g));
}

static void n_destroy(JNIEnv *env, jclass cls, jlong h)
{
    pfe_free(FE(h));
}

static jstring n_name(JNIEnv *env, jclass cls, jlong h)
{
    return (*env)->NewStringUTF(env, internal_name(FE(h)->thegame));
}

static void n_setBackground(JNIEnv *env, jclass cls, jlong h, jint rgb)
{
    frontend *fe = FE(h);
    fe->bg[0] = (float)((rgb >> 16) & 0xff) / 255.0f;
    fe->bg[1] = (float)((rgb >> 8) & 0xff) / 255.0f;
    fe->bg[2] = (float)(rgb & 0xff) / 255.0f;
}

static void n_setFlashAllowed(JNIEnv *env, jclass cls, jlong h, jboolean b)
{
    FE(h)->flash_allowed = b;
}

static jfloatArray n_colours(JNIEnv *env, jclass cls, jlong h)
{
    int n;
    float *colours = midend_colours(FE(h)->me, &n);
    jfloatArray ret = (*env)->NewFloatArray(env, n * 3);
    if (ret) (*env)->SetFloatArrayRegion(env, ret, 0, n * 3, colours);
    sfree(colours);
    return ret;
}

static jintArray n_size(JNIEnv *env, jclass cls, jlong h, jint maxw,
                        jint maxh)
{
    frontend *fe = FE(h);
    jint out[3];
    int w, hh;
    pfe_size(fe, maxw, maxh, &w, &hh);
    out[0] = w;
    out[1] = hh;
    out[2] = midend_tilesize(fe->me);
    jintArray ret = (*env)->NewIntArray(env, 3);
    if (ret) (*env)->SetIntArrayRegion(env, ret, 0, 3, out);
    return ret;
}

static void n_setViewport(JNIEnv *env, jclass cls, jlong h, jint x, jint y,
                          jint w, jint hh, jboolean cull)
{
    pfe_set_viewport(FE(h), x, y, w, hh, cull);
}

static jint n_key(JNIEnv *env, jclass cls, jlong h, jint x, jint y,
                  jint button)
{
    return midend_process_key(FE(h)->me, x, y, button);
}

static void n_redraw(JNIEnv *env, jclass cls, jlong h, jboolean force)
{
    if (force)
        midend_force_redraw(FE(h)->me);
    else
        midend_redraw(FE(h)->me);
}

static void n_timerTick(JNIEnv *env, jclass cls, jlong h)
{
    pfe_timer_tick(FE(h));
}

static void n_resetTimerBaseline(JNIEnv *env, jclass cls, jlong h)
{
    pfe_reset_timer_baseline(FE(h));
}

static jintArray n_takeDraw(JNIEnv *env, jclass cls, jlong h)
{
    frontend *fe = FE(h);
    if (fe->buf.len == 0) return NULL;
    jintArray ret = (*env)->NewIntArray(env, fe->buf.len);
    if (ret)
        (*env)->SetIntArrayRegion(env, ret, 0, fe->buf.len,
                                  (const jint *)fe->buf.data);
    pfe_buf_clear(&fe->buf);
    return ret;
}

static jint n_takeEvents(JNIEnv *env, jclass cls, jlong h)
{
    return pfe_take_events(FE(h));
}

static jstring n_status(JNIEnv *env, jclass cls, jlong h)
{
    frontend *fe = FE(h);
    return (*env)->NewStringUTF(env, fe->status ? fe->status : "");
}

/* Bit flags describing what the current game supports. */
static jint n_flags(JNIEnv *env, jclass cls, jlong h)
{
    frontend *fe = FE(h);
    return (midend_can_undo(fe->me) ? 1 : 0) |
        (midend_can_redo(fe->me) ? 2 : 0) |
        (fe->thegame->can_configure ? 4 : 0) |
        (fe->thegame->can_solve ? 8 : 0) |
        (midend_wants_statusbar(fe->me) ? 16 : 0) |
        (fe->thegame->can_format_as_text_ever ? 32 : 0) |
        (fe->timer_active ? 64 : 0);
}

static jint n_completed(JNIEnv *env, jclass cls, jlong h)
{
    return midend_status(FE(h)->me);
}

static jstring n_solve(JNIEnv *env, jclass cls, jlong h)
{
    const char *msg = midend_solve(FE(h)->me);
    return msg ? (*env)->NewStringUTF(env, msg) : NULL;
}

static void n_restart(JNIEnv *env, jclass cls, jlong h)
{
    midend_restart_game(FE(h)->me);
}

static jstring n_serialise(JNIEnv *env, jclass cls, jlong h)
{
    char *s = pfe_serialise(FE(h), NULL);
    jstring ret = (*env)->NewStringUTF(env, s);
    sfree(s);
    return ret;
}

static jstring n_savePrefs(JNIEnv *env, jclass cls, jlong h)
{
    char *s = pfe_save_prefs(FE(h), NULL);
    jstring ret = (*env)->NewStringUTF(env, s);
    sfree(s);
    return ret;
}

static void add_presets(frontend *fe, sb *b, struct preset_menu *menu,
                        int depth)
{
    for (int i = 0; i < menu->n_entries; i++) {
        struct preset_menu_entry *e = &menu->entries[i];
        sb_addi(b, depth);
        sb_add(b, US);
        sb_add(b, e->title);
        sb_add(b, US);
        if (e->submenu) {
            sb_add(b, RS);
            add_presets(fe, b, e->submenu, depth + 1);
        } else {
            sb_add(b, midend_android_preset_menu_get_encoded_params(fe->me,
                                                                    e->id));
            sb_add(b, RS);
        }
    }
}

/* Records of: depth, title, encoded params (empty for a submenu). */
static jstring n_presets(JNIEnv *env, jclass cls, jlong h)
{
    frontend *fe = FE(h);
    sb b = {NULL, 0, 0};
    add_presets(fe, &b, midend_get_presets(fe->me, NULL), 0);
    return sb_finish(env, &b);
}

static jstring n_params(JNIEnv *env, jclass cls, jlong h, jboolean full)
{
    char *p = midend_get_current_params(FE(h)->me, full);
    jstring ret = (*env)->NewStringUTF(env, p);
    sfree(p);
    return ret;
}

static jstring n_gameId(JNIEnv *env, jclass cls, jlong h)
{
    char *p = midend_get_game_id(FE(h)->me);
    jstring ret = p ? (*env)->NewStringUTF(env, p) : NULL;
    sfree(p);
    return ret;
}

static jstring n_seed(JNIEnv *env, jclass cls, jlong h)
{
    char *p = midend_get_random_seed(FE(h)->me);
    jstring ret = p ? (*env)->NewStringUTF(env, p) : NULL;
    sfree(p);
    return ret;
}

/* First record is the dialog title; then records of:
 * type (s/c/b), name, keyword, value, choices.
 * For choices, `value` is the selected index and `choices` is the raw
 * delimiter-prefixed list from the game. */
static jstring n_getConfig(JNIEnv *env, jclass cls, jlong h, jint which)
{
    frontend *fe = FE(h);
    char *title = NULL;
    config_item *cfg = midend_get_config(fe->me, which, &title);
    sb b = {NULL, 0, 0};
    sb_add(&b, title);
    sb_add(&b, RS);
    sfree(title);
    for (config_item *i = cfg; i->type != C_END; i++) {
        /* Only preferences have keywords. The puzzles leave the field
         * uninitialised in every other kind of dialog. */
        const char *kw = (which == CFG_PREFS) ? i->kw : "";
        switch (i->type) {
          case C_STRING:
            sb_add(&b, "s" US);
            sb_add(&b, i->name);
            sb_add(&b, US);
            sb_add(&b, kw);
            sb_add(&b, US);
            sb_add(&b, i->u.string.sval);
            sb_add(&b, US);
            break;
          case C_CHOICES:
            sb_add(&b, "c" US);
            sb_add(&b, i->name);
            sb_add(&b, US);
            sb_add(&b, kw);
            sb_add(&b, US);
            sb_addi(&b, i->u.choices.selected);
            sb_add(&b, US);
            sb_add(&b, i->u.choices.choicenames);
            break;
          case C_BOOLEAN:
            sb_add(&b, "b" US);
            sb_add(&b, i->name);
            sb_add(&b, US);
            sb_add(&b, kw);
            sb_add(&b, US);
            sb_add(&b, i->u.boolean.bval ? "1" : "0");
            sb_add(&b, US);
            break;
        }
        sb_add(&b, RS);
    }
    free_cfg(cfg);
    return sb_finish(env, &b);
}

/* Applies `values` (one per config item, in order) to configuration
 * `which`. Throws IllegalArgumentException with the game's message if
 * the values are rejected. Returns:
 *  - CFG_SETTINGS: the encoded parameters, to pass to the generator
 *  - CFG_SEED / CFG_DESC: the complete game ID, to pass to the generator
 *  - CFG_PREFS: null (preferences are applied to this game directly)
 */
static jstring n_setConfig(JNIEnv *env, jclass cls, jlong h, jint which,
                           jobjectArray values)
{
    frontend *fe = FE(h);
    char *title = NULL;
    config_item *cfg = midend_get_config(fe->me, which, &title);
    sfree(title);
    int n = (*env)->GetArrayLength(env, values), idx = 0;
    for (config_item *i = cfg; i->type != C_END && idx < n; i++, idx++) {
        jstring jv = (jstring)(*env)->GetObjectArrayElement(env, values, idx);
        char *v = jdup(env, jv);
        if (jv) (*env)->DeleteLocalRef(env, jv);
        if (!v) continue;
        switch (i->type) {
          case C_STRING:
            sfree(i->u.string.sval);
            i->u.string.sval = v;
            v = NULL;
            break;
          case C_CHOICES:
            i->u.choices.selected = atoi(v);
            break;
          case C_BOOLEAN:
            i->u.boolean.bval = (v[0] == '1');
            break;
        }
        sfree(v);
    }

    jstring ret = NULL;
    const char *err = NULL;
    if (which == CFG_SETTINGS) {
        char *encoded = NULL;
        err = midend_config_to_encoded_params(fe->me, cfg, &encoded);
        if (!err) ret = (*env)->NewStringUTF(env, encoded);
        sfree(encoded);
    } else if (which == CFG_SEED || which == CFG_DESC) {
        /* Build a fully specified ID (with parameters) so that the
         * generator process uses the right parameters. */
        char sep = (which == CFG_SEED) ? '#' : ':';
        const char *entered = cfg[0].u.string.sval ? cfg[0].u.string.sval : "";
        char *full;
        if (!strchr(entered, sep)) {
            char *params = midend_get_current_params(fe->me, which == CFG_SEED);
            full = snewn(strlen(params) + strlen(entered) + 2, char);
            sprintf(full, "%s%c%s", params, sep, entered);
            sfree(params);
        } else {
            full = dupstr(entered);
        }
        char *mangled = dupstr(full);
        err = midend_game_id_int(fe->me, mangled,
                                 which == CFG_SEED ? DEF_SEED : DEF_DESC, true);
        sfree(mangled);
        if (!err) ret = (*env)->NewStringUTF(env, full);
        sfree(full);
    } else {
        err = midend_set_config(fe->me, which, cfg);
    }
    free_cfg(cfg);
    if (err) throw_iae(env, err);
    return ret;
}

/* First record is the arrow mode (0 none, 1 arrows only, 2 arrows + select,
 * 3 arrows + both selects, 4 with diagonals); then records of:
 * button code, label, needs-arrows flag. */
static jstring n_keys(JNIEnv *env, jclass cls, jlong h)
{
    frontend *fe = FE(h);
    int nkeys = 0, arrow_mode = 0;
    key_label *keys = midend_request_keys(fe->me, &nkeys, &arrow_mode);
    sb b = {NULL, 0, 0};
    sb_addi(&b, arrow_mode);
    sb_add(&b, RS);
    for (int i = 0; i < nkeys; i++) {
        sb_addi(&b, keys[i].button);
        sb_add(&b, US);
        sb_add(&b, keys[i].label);
        sb_add(&b, US);
        sb_add(&b, keys[i].needs_arrows ? "1" : "0");
        sb_add(&b, RS);
    }
    if (keys) free_keys(keys, nkeys);
    return sb_finish(env, &b);
}

static jstring n_keyLabel(JNIEnv *env, jclass cls, jlong h, jint button)
{
    if (button != CURSOR_SELECT && button != CURSOR_SELECT2) return NULL;
    const char *l = midend_current_key_label(FE(h)->me, button);
    return (*env)->NewStringUTF(env, l ? l : "");
}

static jintArray n_cursor(JNIEnv *env, jclass cls, jlong h)
{
    int out[4];
    if (!midend_get_cursor_location(FE(h)->me, &out[0], &out[1], &out[2],
                                    &out[3]))
        return NULL;
    jintArray ret = (*env)->NewIntArray(env, 4);
    if (ret) (*env)->SetIntArrayRegion(env, ret, 0, 4, (const jint *)out);
    return ret;
}

static void n_setCursorVisible(JNIEnv *env, jclass cls, jlong h, jboolean v)
{
    midend_android_cursor_visibility(FE(h)->me, v);
}

static jstring n_text(JNIEnv *env, jclass cls, jlong h)
{
    frontend *fe = FE(h);
    if (!midend_can_format_as_text_now(fe->me)) return NULL;
    char *t = midend_text_format(fe->me);
    jstring ret = t ? (*env)->NewStringUTF(env, t) : NULL;
    sfree(t);
    return ret;
}

/* Validates encoded parameters for a named game without starting it.
 * Returns the canonical full encoding; throws on invalid parameters. */
static jstring n_validate(JNIEnv *env, jclass cls, jstring jname,
                          jstring jparams)
{
    char *name = jdup(env, jname), *params = jdup(env, jparams);
    const game *g = pfe_game_by_name(name);
    jstring ret = NULL;
    if (!g) {
        throw_iae(env, "Unknown puzzle");
    } else {
        const char *err = NULL;
        game_params *p = params_from_str(g, params && *params ? params : NULL,
                                         &err);
        if (!p) {
            throw_iae(env, err);
        } else {
            char *enc = g->encode_params(p, true);
            ret = (*env)->NewStringUTF(env, enc);
            sfree(enc);
            g->free_params(p);
        }
    }
    sfree(name);
    sfree(params);
    return ret;
}

static const JNINativeMethod methods[] = {
    {"create", "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;)J", (void *)n_create},
    {"load", "(Ljava/lang/String;Ljava/lang/String;)J", (void *)n_load},
    {"identify", "(Ljava/lang/String;)Ljava/lang/String;", (void *)n_identify},
    {"destroy", "(J)V", (void *)n_destroy},
    {"name", "(J)Ljava/lang/String;", (void *)n_name},
    {"setBackground", "(JI)V", (void *)n_setBackground},
    {"setFlashAllowed", "(JZ)V", (void *)n_setFlashAllowed},
    {"colours", "(J)[F", (void *)n_colours},
    {"size", "(JII)[I", (void *)n_size},
    {"setViewport", "(JIIIIZ)V", (void *)n_setViewport},
    {"key", "(JIII)I", (void *)n_key},
    {"redraw", "(JZ)V", (void *)n_redraw},
    {"timerTick", "(J)V", (void *)n_timerTick},
    {"resetTimerBaseline", "(J)V", (void *)n_resetTimerBaseline},
    {"takeDraw", "(J)[I", (void *)n_takeDraw},
    {"takeEvents", "(J)I", (void *)n_takeEvents},
    {"status", "(J)Ljava/lang/String;", (void *)n_status},
    {"flags", "(J)I", (void *)n_flags},
    {"completed", "(J)I", (void *)n_completed},
    {"solve", "(J)Ljava/lang/String;", (void *)n_solve},
    {"restart", "(J)V", (void *)n_restart},
    {"serialise", "(J)Ljava/lang/String;", (void *)n_serialise},
    {"savePrefs", "(J)Ljava/lang/String;", (void *)n_savePrefs},
    {"presets", "(J)Ljava/lang/String;", (void *)n_presets},
    {"params", "(JZ)Ljava/lang/String;", (void *)n_params},
    {"gameId", "(J)Ljava/lang/String;", (void *)n_gameId},
    {"seed", "(J)Ljava/lang/String;", (void *)n_seed},
    {"getConfig", "(JI)Ljava/lang/String;", (void *)n_getConfig},
    {"setConfig", "(JI[Ljava/lang/String;)Ljava/lang/String;", (void *)n_setConfig},
    {"keys", "(J)Ljava/lang/String;", (void *)n_keys},
    {"keyLabel", "(JI)Ljava/lang/String;", (void *)n_keyLabel},
    {"cursor", "(J)[I", (void *)n_cursor},
    {"setCursorVisible", "(JZ)V", (void *)n_setCursorVisible},
    {"text", "(J)Ljava/lang/String;", (void *)n_text},
    {"validate", "(Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;", (void *)n_validate},
};

JNIEXPORT jint JNICALL JNI_OnLoad(JavaVM *vm, void *reserved)
{
    JNIEnv *env;
    if ((*vm)->GetEnv(vm, (void **)&env, JNI_VERSION_1_6) != JNI_OK)
        return JNI_ERR;
    jclass iae = (*env)->FindClass(env, "java/lang/IllegalArgumentException");
    if (!iae) return JNI_ERR;
    IllegalArgumentException = (jclass)(*env)->NewGlobalRef(env, iae);
    jclass bridge = (*env)->FindClass(
        env, "dev/binaryinfinity/puzzles/engine/NativeBridge");
    if (!bridge) return JNI_ERR;
    if ((*env)->RegisterNatives(env, bridge, methods,
                                sizeof(methods) / sizeof(methods[0])) != 0)
        return JNI_ERR;
    return JNI_VERSION_1_6;
}
