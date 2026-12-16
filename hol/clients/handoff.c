#include "handoff.h"

#define GUARD 8
#define ROOM 40

enum operation { PUSH_ALL, APPEND, START };
enum whole { COPY, FILL, TAGGED, TWICE, RESERVED };

static uint64_t value(size_t j, size_t seed) {
    return ((uint64_t)j * 5 + seed + 1) * UINT64_C(0x9e3779b97f4a7c15);
}

static void setup(uint64_t *w, uint8_t *b, uint64_t *m, uint64_t *s, uint8_t *in, size_t seed) {
    for (size_t j = 0; j < ROOM; ++j) {
        w[j] = m[j] = value(j, seed);
        b[j] = (uint8_t)w[j];
        s[j] = value(j, seed + 1000);
        in[j] = (uint8_t)s[j];
    }
}

static int same(const uint64_t *w, const uint8_t *b, const uint64_t *m, size_t from, size_t to) {
    for (size_t j = from; j < to; ++j)
        if (w[j] != m[j] || b[j] != (uint8_t)m[j]) return 0;
    return 1;
}

static int kept(const uint64_t *s, const uint8_t *in, size_t seed) {
    for (size_t j = 0; j < ROOM; ++j)
        if (s[j] != value(j, seed + 1000) || in[j] != (uint8_t)s[j]) return 0;
    return 1;
}

static int owner(int mode, size_t cap, size_t len, size_t n) {
    uint64_t w[ROOM], m[ROOM], s[ROOM];
    uint8_t b[ROOM], in[ROOM];
    size_t seed = cap * 131 + len * 17 + n * 3 + (size_t)mode;
    setup(w, b, m, s, in, seed);
    size_t expected = len;
    if (n <= cap - len) {
        for (size_t i = 0; i < n; ++i) m[GUARD + len + i] = s[1 + i];
        expected = len + n;
    }
    size_t r8, r64;
    if (mode == PUSH_ALL) {
        r8 = handoff_push_all8(b + GUARD, cap, len, in + 1, n);
        r64 = handoff_push_all64(w + GUARD, cap, len, s + 1, n);
    } else if (mode == APPEND) {
        r8 = handoff_append8(b + GUARD, cap, len, in + 1, n);
        r64 = handoff_append64(w + GUARD, cap, len, s + 1, n);
    } else {
        r8 = handoff_start8(b + GUARD, cap, in + 1, n);
        r64 = handoff_start64(w + GUARD, cap, s + 1, n);
    }
    if (r8 != expected || r64 != expected) return 1;
    if (!same(w, b, m, 0, GUARD + expected) || !same(w, b, m, GUARD + cap, ROOM)) return 2;
    if (!kept(s, in, seed)) return 3;
    return 0;
}

static int whole(int mode, size_t size, size_t n, size_t extra) {
    uint64_t w[ROOM], m[ROOM], s[ROOM];
    uint8_t b[ROOM], in[ROOM], c[ROOM];
    size_t seed = size * 211 + n * 7 + extra * 29 + (size_t)mode;
    setup(w, b, m, s, in, seed);
    size_t expected = n, r8 = 0, r64 = 0;
    if (mode == COPY) {
        for (size_t i = 0; i < n; ++i) m[GUARD + i] = s[1 + i];
        r8 = handoff_copy8(b + GUARD, size, in + 1, n);
        r64 = handoff_copy64(w + GUARD, size, s + 1, n);
    } else if (mode == FILL) {
        for (size_t i = 0; i < n; ++i) m[GUARD + i] = s[1];
        r8 = handoff_fill8(b + GUARD, size, in + 1, 1, n);
        r64 = handoff_fill64(w + GUARD, size, s + 1, 1, n);
    } else if (mode == TAGGED) {
        uint64_t tag = s[0];
        size_t mark = extra == 2 ? SIZE_MAX : extra;
        size_t at = mark != 0;
        if (at) m[GUARD] = tag;
        for (size_t i = 0; i < n; ++i) m[GUARD + at + i] = s[1 + i];
        m[GUARD + at + n] = tag;
        expected = n + 1 + at;
        r8 = handoff_tagged8(b + GUARD, size, in + 1, n, (uint8_t)tag, mark);
        r64 = handoff_tagged64(w + GUARD, size, s + 1, n, tag, mark);
    } else if (mode == TWICE) {
        for (size_t i = 0; i < n; ++i) m[GUARD + i] = m[GUARD + n + i] = s[1 + i];
        expected = 2 * n;
        for (size_t j = 0; j < ROOM; ++j) c[j] = b[j];
        r8 = handoff_twice8(b + GUARD, size, in + 1, n);
        r64 = handoff_twice64(w + GUARD, size, s + 1, n);
        if (handoff_chain8(c + GUARD, size, in + 1, n) != expected) return 4;
        for (size_t j = 0; j < ROOM; ++j)
            if (c[j] != (uint8_t)m[j]) return 5;
    } else {
        if (n <= size) {
            for (size_t i = 0; i < n; ++i) m[GUARD + i] = s[1 + i];
        } else {
            expected = 0;
        }
        r8 = handoff_reserved8(b + GUARD, size, in + 1, n);
        r64 = handoff_reserved64(w + GUARD, size, s + 1, n);
    }
    if (r8 != expected || r64 != expected) return 1;
    if (!same(w, b, m, 0, ROOM)) return 2;
    if (!kept(s, in, seed)) return 3;
    return 0;
}

static int pel_main(void) {
    for (size_t cap = 0; cap <= 8; ++cap)
        for (size_t n = 0; n <= 9; ++n) {
            for (size_t len = 0; len <= cap; ++len)
                for (int mode = PUSH_ALL; mode <= APPEND; ++mode)
                    if (owner(mode, cap, len, n)) return 1;
            if (owner(START, cap, 0, n)) return 2;
        }
    for (size_t size = 0; size <= 12; ++size)
        for (size_t n = 0; n <= size + 1; ++n) {
            if (n <= size && whole(COPY, size, n, 0)) return 3;
            if (n <= size && whole(FILL, size, n, 0)) return 4;
            for (size_t mark = 0; mark <= 2; ++mark)
                if (n + 2 <= size && whole(TAGGED, size, n, mark)) return 5;
            if (2 * n <= size && whole(TWICE, size, n, 0)) return 6;
            if (whole(RESERVED, size, n, 0)) return 7;
        }
    return 0;
}

#include "pel_main.h"
