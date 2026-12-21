#include "pairlib.h"

_Static_assert(sizeof(struct pairlib_result) == 16, "pair size");
_Static_assert(offsetof(struct pairlib_result, tag) == 8, "second register");

static int check(struct pairlib_result r, uintptr_t tag, uintptr_t payload) {
    return r.tag == tag && r.payload == payload;
}

static int pel_main(void) {
    const uintptr_t limit = UINT32_MAX;
    const uint64_t data[] = {UINT64_MAX, 0, 0x0abcdef012345678, 17};
    const uint8_t keys[] = {3, 0, 2, 1, 4, 255};
    const uintptr_t edge[] = {0, 1, 2, 3, 4, 6, limit-1, limit, limit+1, UINTPTR_MAX-1, UINTPTR_MAX};
    const size_t n = sizeof(edge) / sizeof(*edge);
    volatile uintptr_t guard[16];
    for (size_t i = 0; i < 16; ++i) guard[i] = i ^ UINTPTR_MAX;
    for (size_t i = 0; i < n; ++i) {
        uintptr_t a = edge[i];
        for (size_t j = 0; j < n; ++j) {
            uintptr_t b = edge[j];
            int tag = a > limit ? 1 : b > limit ? 2 : a + b > limit ? 3 : 0;
            if (!check(pairlib_extent(a, b), tag != 0, tag ? (uintptr_t)tag : a + b)) return 1;
            for (size_t k = 0; k < n; ++k) {
                uintptr_t e = edge[k];
                int overflow = a > UINTPTR_MAX - b;
                if (!check(pairlib_checked_add(a,b,e), overflow, overflow ? e : a+b)) return 2;
                size_t len = b % 5;
                if (!check(pairlib_word_at(a, data, len, e), a >= len, a >= len ? e : data[a])) return 3;
                int bad = a >= sizeof(keys) || keys[a] >= len;
                if (!check(pairlib_lookup(keys, sizeof(keys), data, len, a, e), bad, bad ? e : data[keys[a]])) return 4;
                uintptr_t v = e;
                if (a <= 2) {
                    v = 0;
                    for (size_t p = 0; p < 4; ++p) v = (v << 8) | keys[a+p];
                }
                if (!check(pairlib_read_be32(keys, sizeof(keys), a, e), a > 2, v)) return 5;
                if (pairlib_read_or(keys, sizeof(keys), a, e) != v) return 7;
            }
        }
    }
    for (size_t i = 0; i < 16; ++i) if (guard[i] != (i ^ UINTPTR_MAX)) return 6;
    return 0;
}

#include "pel_main.h"
