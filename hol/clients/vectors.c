#include "vectors.h"

enum { PAD = 2, SPACE = 9, SIZE = SPACE + PAD * 2 };

typedef struct {
    uint8_t bytes[SIZE];
    uint64_t words[SIZE];
    uint64_t want[SIZE];
    size_t base;
    size_t len;
    size_t cap;
    size_t used;
} State;

static void init(State *s, size_t base, size_t len, size_t cap, size_t used, size_t bits) {
    for (size_t j = 0; j < SIZE; ++j) {
        uint64_t x = UINT64_C(0xe000002000000011) + UINT64_C(0x100000009) * j;
        if (j >= PAD + base && j < PAD + base + len)
            x = (bits >> (j - PAD - base)) & 1 ? UINT64_MAX : 0;
        s->want[j] = s->words[j] = x;
        s->bytes[j] = (uint8_t)x;
    }
    s->base = base;
    s->len = len;
    s->cap = cap;
    s->used = used;
}

static int matches(const State *s) {
    for (size_t j = 0; j < SIZE; ++j)
        if (s->words[j] != s->want[j] || s->bytes[j] != (uint8_t)s->want[j]) return 0;
    return 1;
}

static int reserve(State *s, size_t m) {
    size_t p = s->base, n = s->len, k = s->cap, used = s->used;
    Pel_vectors_Record_PelArenaU8 a = {{s->bytes + PAD, used, SPACE}};
    Pel_vectors_Record_PelArenaU64 z = {{s->words + PAD, used, SPACE}};
    size_t got = vectors_reserve8(&a, p, n, k, m);
    size_t other = vectors_reserve64(&z, p, n, k, m);
    size_t dest = p + k == used ? p : used;
    if (m > k && m <= SPACE - dest) {
        if (dest != p)
            for (size_t j = 0; j < n; ++j) s->want[PAD + dest + j] = s->want[PAD + p + j];
        s->base = dest;
        s->cap = m;
        s->used = dest + m;
    }
    return got == s->cap && other == s->cap && a.field_storage.data == s->bytes + PAD &&
           z.field_storage.data == s->words + PAD && a.field_storage.cap == SPACE && z.field_storage.cap == SPACE &&
           a.field_storage.len == s->used && z.field_storage.len == s->used && matches(s);
}

static int operation(State *s, size_t op, size_t i, uint64_t x, size_t count) {
    size_t base = PAD + s->base, n = s->len, k = s->cap;
    uint64_t *w = s->want + base;
    Pel_vectors_Record_ByteVec a = {{s->bytes + base, n, k}};
    Pel_vectors_Record_WordVec z = {{s->words + base, n, k}};
    uint64_t expect = UINT64_C(0x700000025000003b);
    uint64_t out64[3] = {17, expect, 91};
    uint8_t out8[3] = {17, (uint8_t)expect, 91};
    size_t got, other;
    switch (op) {
    case 0:
        got = vectors_push8(&a, (uint8_t)x);
        other = vectors_push64(&z, x);
        if (n < k) w[n++] = x;
        break;
    case 1:
        got = vectors_pop8(&a, out8 + 1, 1);
        other = vectors_pop64(&z, out64 + 1, 1);
        if (n) expect = w[--n];
        break;
    case 2:
        got = vectors_insert8(&a, i, (uint8_t)x);
        other = vectors_insert64(&z, i, x);
        if (i <= n && n < k) {
            for (size_t j = n; j > i; --j) w[j] = w[j - 1];
            w[i] = x;
            ++n;
        }
        break;
    case 3:
        got = vectors_remove8(&a, i, out8 + 1, 1);
        other = vectors_remove64(&z, i, out64 + 1, 1);
        if (i < n) {
            expect = w[i];
            for (size_t j = i + 1; j < n; ++j) w[j - 1] = w[j];
            --n;
        }
        break;
    case 4:
        got = vectors_get8(&a, i, out8 + 1, 1);
        other = vectors_get64(&z, i, out64 + 1, 1);
        if (i < n) expect = w[i];
        break;
    case 5:
        got = vectors_set8(&a, i, (uint8_t)x);
        other = vectors_set64(&z, i, x);
        if (i < n) w[i] = x;
        break;
    case 6:
        got = vectors_truncate8(&a, i);
        other = vectors_truncate64(&z, i);
        if (i <= n) n = i;
        break;
    case 7:
        got = vectors_clear8(&a);
        other = vectors_clear64(&z);
        n = 0;
        break;
    case 8: {
        uint64_t src64[3] = {x, ~x, 0};
        uint8_t src8[3] = {(uint8_t)x, (uint8_t)~x, 0};
        got = vectors_extend8(&a, src8, count);
        other = vectors_extend64(&z, src64, count);
        if (count <= k - n)
            for (size_t j = 0; j < count; ++j) w[n++] = src64[j];
        if (src64[0] != x || src64[1] != ~x || src64[2] ||
            src8[0] != (uint8_t)x || src8[1] != (uint8_t)~x || src8[2]) return 0;
        break;
    }
    case 9:
        return reserve(s, i);
    default:
        return 0;
    }
    s->len = n;
    return got == n && other == n && a.field_items.len == n && z.field_items.len == n &&
           a.field_items.cap == k && z.field_items.cap == k && a.field_items.data == s->bytes + base &&
           z.field_items.data == s->words + base && out8[1] == (uint8_t)expect && out64[1] == expect &&
           out8[0] == 17 && out64[0] == 17 && out8[2] == 91 && out64[2] == 91 && matches(s);
}

static size_t random_word(uint64_t *seed) {
    uint64_t v = *seed;
    v ^= v << 13;
    v ^= v >> 7;
    v ^= v << 17;
    *seed = v;
    return v;
}

static int paths(void) {
    uint64_t seed = UINT64_C(0x39cc7246b178e20b);
    size_t seen[10] = {0};
    for (size_t i = 0; i < 16384; ++i) {
        State s;
        size_t used = random_word(&seed) % (SPACE + 1);
        size_t base = random_word(&seed) % (used + 1);
        size_t k = random_word(&seed) % (used - base + 1);
        size_t n = random_word(&seed) % (k + 1);
        init(&s, base, n, k, used, random_word(&seed));
        for (size_t j = 0; j < 48; ++j) {
            size_t op = random_word(&seed) % 10;
            size_t index = random_word(&seed) % (SPACE + 1);
            switch (random_word(&seed) % 8) {
            case 0: index = SIZE_MAX; break;
            case 1: index = s.len; break;
            case 2: index = s.cap + 1; break;
            case 3: index = 0; break;
            case 4: index = s.len ? s.len - 1 : 0; break;
            }
            size_t count = random_word(&seed) % 4;
            ++seen[op];
            if (!operation(&s, op, index, random_word(&seed), count)) return 4;
        }
    }
    for (size_t op = 0; op < 10; ++op) if (!seen[op]) return 5;
    return 0;
}

static int pel_main(void) {
    State s;
    for (size_t k = 0; k <= 4; ++k) {
        for (size_t n = 0; n <= k; ++n) {
            for (size_t bits = 0; bits < ((size_t)1 << n); ++bits) {
                for (size_t op = 0; op < 10; ++op) {
                    for (size_t i = 0; i < 8; ++i) {
                        init(&s, 1, n, k, k + 1, bits);
                        if (!operation(&s, op, i == 7 ? SIZE_MAX : i, UINT64_MAX - i, i % 4)) return 1;
                    }
                }
                for (size_t gap = 0; gap <= 1; ++gap) {
                    for (size_t path = 0; path < 1000; ++path) {
                        init(&s, 1, n, k, k + 1 + gap, bits);
                        size_t code = path;
                        for (size_t j = 0; j < 3; ++j) {
                            size_t op = code % 10;
                            size_t i = op == 9 ? s.cap + 1 : (s.len + j) / 2;
                            if (!operation(&s, op, i, UINT64_MAX - 17 * j, 1 + j % 2)) return 2;
                            code /= 10;
                        }
                    }
                }
            }
        }
    }
    for (size_t used = 0; used <= SPACE; ++used)
        for (size_t base = 0; base <= used; ++base)
            for (size_t k = 0; k <= used - base; ++k)
                for (size_t n = 0; n <= k; ++n)
                    for (size_t m = 0; m <= SPACE + 2; ++m) {
                        init(&s, base, n, k, used, 5);
                        if (!reserve(&s, m == SPACE + 2 ? SIZE_MAX : m)) return 3;
                    }
    return paths();
}

#include "pel_main.h"
