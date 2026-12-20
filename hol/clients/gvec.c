#include "gvec.h"

#ifndef PEL_HIGH
#define PEL_HIGH 0
#endif

enum { N = 16, FIRST = PEL_HIGH ? 14 : 1, NEXT = PEL_HIGH ? 10 : 3, MOVED = PEL_HIGH ? 6 : 7 };

static int narrow(void) {
    uint64_t tags[N] = {0};
    uint64_t a[4] = {0}, b[4] = {0}, stale[4];
    uint8_t data[N] = {0};
    if (gvec_start(a, 4, tags, N, 2) != FIRST || gvec_start(b, 4, tags, N, 4) != NEXT) return 1;
    if (!gvec_push8(b, 4, tags, N, data, N, 77)) return 2;
    if (gvec_push8(a, 4, tags, N, data, N, 0) != FIRST || gvec_push8(a, 4, tags, N, data, N, 255) != FIRST) return 3;
    for (size_t i = 0; i < 4; ++i) stale[i] = a[i];
    if (gvec_insert8(a, 4, tags, N, data, N, 1, 42) != MOVED) return 4;
    if (a[0] != MOVED || a[1] != 4 || a[2] != 3 || a[3] != 3) return 5;
    if (gvec_get8(a, 4, tags, N, data, N, 1, 256) != 42 || data[MOVED] || data[MOVED + 2] != 255) return 6;
    if (gvec_get8(stale, 4, tags, N, data, N, 1, 256) != 256 || gvec_remove8(stale, 4, tags, N, data, N, 0)) return 7;
    if (gvec_insert8(stale, 4, tags, N, data, N, 0, 8) || gvec_drop(stale, 4, tags, N)) return 8;
    if (gvec_resize8(a, 4, tags, N, data, N, 10) || gvec_insert8(a, 4, tags, N, data, N, SIZE_MAX, 9)) return 9;
    if (gvec_remove8(a, 4, tags, N, data, N, 0) != 1 || data[MOVED] != 42 || data[MOVED + 1] != 255) return 10;
    if (gvec_resize8(a, 4, tags, N, data, N, 2) != FIRST || data[FIRST] != 42 || data[FIRST + 1] != 255) return 11;
    if (gvec_pop8(stale, 4, tags, N, data, N, 256) != 256 || gvec_push8(stale, 4, tags, N, data, N, 1)) return 12;
    if (gvec_pop8(a, 4, tags, N, data, N, 256) != 255 || gvec_pop8(a, 4, tags, N, data, N, 256) != 42) return 13;
    if (gvec_pop8(a, 4, tags, N, data, N, 256) != 256 || gvec_get8(b, 4, tags, N, data, N, 0, 256) != 77) return 14;
    if (!gvec_drop(b, 4, tags, N) || !gvec_drop(a, 4, tags, N)) return 15;
    for (size_t i = 1; i < N; ++i) if (tags[i]) return 16;
    return 0;
}

static int wide(void) {
    enum { ONE = PEL_HIGH ? 6 : 1, TWO = PEL_HIGH ? 5 : 1, THREE = PEL_HIGH ? 4 : 1 };
    uint64_t tags[7] = {SIZE_MAX - 3}, v[4] = {0};
    uint64_t data[7] = {0};
    if (gvec_start(v, 4, tags, 7, 1) != ONE || gvec_push64(v, 4, tags, 7, data, 7, SIZE_MAX) != ONE) return 17;
    if (gvec_insert64(v, 4, tags, 7, data, 7, 0, 17) != TWO || v[1] != 2 || v[3] != 2) return 18;
    if (gvec_resize64(v, 4, tags, 7, data, 7, 3) != THREE || tags[0] != SIZE_MAX) return 19;
    if (gvec_push64(v, 4, tags, 7, data, 7, 19) != THREE || v[3] != 3) return 20;
    if (gvec_insert64(v, 4, tags, 7, data, 7, 1, 11) || gvec_push64(v, 4, tags, 7, data, 7, 21)) return 21;
    if (v[3] != 3 || gvec_get64(v, 4, tags, 7, data, 7, 1, 0) != SIZE_MAX) return 22;
    if (!gvec_remove64(v, 4, tags, 7, data, 7, 0) || v[3] != 2 || data[THREE] != SIZE_MAX || data[THREE + 1] != 19) return 23;
    if (gvec_pop64(v, 4, tags, 7, data, 7, 0) != 19 || gvec_pop64(v, 4, tags, 7, data, 7, 0) != SIZE_MAX) return 24;
    if (!gvec_drop(v, 4, tags, 7) || gvec_start(v, 4, tags, 7, 1)) return 25;
    return 0;
}

static int pel_main(void) {
    int code = narrow();
    return code ? code : wide();
}

#include "pel_main.h"
