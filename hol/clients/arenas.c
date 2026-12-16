#include "arenas.h"

enum { PAD = 3, ROOM = 6, SIZE = ROOM + 2 * PAD };

typedef struct {
    uint8_t bytes[SIZE];
    uint64_t words[SIZE];
    uint64_t expected[SIZE];
    size_t used;
    size_t cap;
} State;

static void init(State *s, size_t cap, size_t used) {
    for (size_t i = 0; i < SIZE; ++i) {
        s->expected[i] = UINT64_C(0x98765432106145c3) + i * UINT64_C(0x10000000301);
        s->bytes[i] = (uint8_t)s->expected[i];
        s->words[i] = s->expected[i];
    }
    s->cap = cap;
    s->used = used;
}

static int step(State *s, size_t op, size_t n, size_t k, size_t m) {
    size_t cap = s->cap, start = s->used, room = cap - start;
    Pel_arenas_Record_PelArenaU8 b = {{s->bytes + PAD, start, cap}};
    Pel_arenas_Record_PelArenaU64 w = {{s->words + PAD, start, cap}};
    size_t a, z, want;
    if (arenas_space(&b) != room || b.field_storage.len != start) return 1;
    if (op == 0 || op == 1) {
        a = op ? arenas_roundtrip(&b, n, k) : arenas_take(&b, n, k);
        z = op ? arenas_roundtrip_words(&w, n, k) : arenas_take_words(&w, n, k);
        want = 0;
        if (n <= k && k <= room) {
            if (!op) s->used += k;
            want = n + 1;
        }
    } else if (op == 2) {
        a = arenas_grow(&b, n, k, m);
        z = arenas_grow_words(&w, n, k, m);
        want = 0;
        if (n <= k && k <= room) {
            want = m > k && m <= room ? m : k;
            s->used += want;
        }
    } else if (op == 3 && n < room) {
        a = arenas_relocate(&b, n, m);
        z = arenas_relocate_words(&w, n, m);
        want = n;
        s->used += n + 1;
        if (n < m && m <= cap - s->used) {
            for (size_t j = 0; j < n; ++j)
                s->expected[PAD + s->used + j] = s->expected[PAD + start + j];
            want = m;
            s->used += m;
        }
    } else if (op == 4) {
        a = z = arenas_release_pair(&b, k);
        want = k < room ? k + 1 : 0;
    } else {
        a = z = arenas_rollback(&b, k);
        want = k <= room ? start + k : 0;
    }
    if (a != want || z != want) return 2;
    if (b.field_storage.len != s->used || w.field_storage.len != s->used) return 3;
    if (b.field_storage.cap != cap || w.field_storage.cap != cap) return 4;
    if (b.field_storage.data != s->bytes + PAD || w.field_storage.data != s->words + PAD) return 5;
    for (size_t i = 0; i < SIZE; ++i)
        if (s->bytes[i] != (uint8_t)s->expected[i] || s->words[i] != s->expected[i]) return 6;
    return 0;
}

static size_t request(size_t index) {
    return index < 8 ? index : SIZE_MAX - (index - 8);
}

static int pel_main(void) {
    State s;
    for (size_t cap = 0; cap <= ROOM; ++cap) {
        for (size_t used = 0; used <= cap; ++used) {
            for (size_t i = 0; i < 10; ++i) {
                for (size_t j = 0; j < 10; ++j) {
                    for (size_t t = 0; t < 10; ++t) {
                        for (size_t op = 0; op < 6; ++op) {
                            init(&s, cap, used);
                            int rc = step(&s, op, request(i), request(j), request(t));
                            if (rc) return rc;
                        }
                    }
                }
            }
            for (size_t path = 0; path < 1296; ++path) {
                init(&s, cap, used);
                size_t code = path;
                for (size_t j = 0; j < 4; ++j) {
                    size_t free = s.cap - s.used;
                    size_t op = code % 6;
                    size_t k = (j + cap + path / 6) % 4;
                    size_t n = op == 3 ? free / 3 : (j % 2);
                    int rc = step(&s, op, n, k, n + 1);
                    if (rc) return rc + 6;
                    code /= 6;
                }
            }
            init(&s, cap, used);
            Pel_arenas_Record_PelArenaU64 w = {{s.words + PAD, used, cap}};
            if (arenas_append_word(&w, SIZE_MAX) != (used < cap)) return 13;
            if (w.field_storage.len != used + (used < cap) || w.field_storage.cap != cap ||
                w.field_storage.data != s.words + PAD) return 14;
            if (used < cap) s.expected[PAD + used] = UINT64_MAX;
            for (size_t i = 0; i < SIZE; ++i)
                if (s.words[i] != s.expected[i]) return 15;
        }
    }
    return 0;
}

#include "pel_main.h"
