#include "lendlib.h"

_Static_assert(sizeof(struct lendlib_slice_u8) == 16, "byte slice size");
_Static_assert(sizeof(struct lendlib_slice_u64) == 16, "word slice size");
_Static_assert(offsetof(struct lendlib_slice_u8, len) == 8, "byte slice length");
_Static_assert(offsetof(struct lendlib_slice_u64, len) == 8, "word slice length");

enum { SIZE = 6 };

static int bytes(struct lendlib_slice_u8 r, const uint8_t *data, size_t start, size_t len) {
    return r.data == data + start && r.len == len;
}

static int words(struct lendlib_slice_u64 r, const uint64_t *data, size_t start, size_t len) {
    return r.data == data + start && r.len == len;
}

static int fresh(struct lendlib_slice_mut_u8 r, uint8_t *data, size_t start, size_t len) {
    return r.data == data + start && r.len == len;
}

static int writable(void) {
    uint8_t bytes[SIZE + 2];
    uint64_t wide[SIZE + 2];
    uint64_t keys[SIZE];
    for (size_t n = 0; n <= SIZE; ++n) {
        for (size_t start = 0; start <= n; ++start) {
            for (size_t count = 0; count <= SIZE + 1; ++count) {
                size_t want = count == SIZE + 1 ? UINTPTR_MAX : count;
                size_t len = want < n - start ? want : n - start;
                for (size_t i = 0; i < SIZE + 2; ++i) bytes[i] = (uint8_t)(i + 3);
                struct lendlib_slice_mut_u8 part = lendlib_span(start, bytes + 1, n, want);
                if (!fresh(part, bytes + 1, start, len)) return 10;
                for (size_t i = 0; i < SIZE + 2; ++i) if (bytes[i] != (uint8_t)(i + 3)) return 11;
                for (size_t i = 0; i < part.len; ++i) part.data[i] = 200;
                for (size_t i = 0; i < SIZE + 2; ++i) {
                    int inside = i >= start + 1 && i < start + 1 + len;
                    if (bytes[i] != (inside ? 200 : (uint8_t)(i + 3))) return 12;
                }
                if (count > SIZE) continue;
                for (size_t i = 0; i < SIZE + 2; ++i) bytes[i] = (uint8_t)(i + 3);
                part = lendlib_stamp(keys, count, bytes + 1, n, start, 255);
                if (!fresh(part, bytes + 1, start, len)) return 13;
                for (size_t i = 0; i < SIZE + 2; ++i) {
                    int inside = i >= start + 1 && i < start + 1 + len;
                    if (bytes[i] != (inside ? 255 : (uint8_t)(i + 3))) return 14;
                }
            }
        }
        for (size_t used = 0; used <= SIZE + 2; ++used) {
            size_t at = used == SIZE + 2 ? UINTPTR_MAX : used;
            size_t start = at < n ? at : n;
            for (size_t i = 0; i < SIZE + 2; ++i) wide[i] = UINT64_MAX - i;
            struct lendlib_slice_mut_u64 rest = lendlib_room(wide + 1, n, at);
            if (rest.data != wide + 1 + start || rest.len != n - start) return 15;
            for (size_t i = 0; i < rest.len; ++i) rest.data[i] = i;
            for (size_t i = 0; i < SIZE + 2; ++i) {
                int inside = i >= start + 1 && i < n + 1;
                if (wide[i] != (inside ? i - start - 1 : UINT64_MAX - i)) return 16;
            }
        }
    }
    return 0;
}

static int pel_main(void) {
    int changed = writable();
    if (changed) return changed;
    const size_t keys[] = {0, 1, 2, 255, 256, UINT64_MAX};
    const uint64_t values[] = {0, 1, UINT64_MAX};
    volatile uint8_t small[SIZE + 2];
    volatile uint64_t large[SIZE + 2];
    const uint8_t *b = (const uint8_t *)small + 1;
    const uint64_t *w = (const uint64_t *)large + 1;
    for (unsigned code = 0; code < 729; ++code) {
        unsigned left = code;
        small[0] = small[SIZE + 1] = 1;
        large[0] = large[SIZE + 1] = 1;
        for (size_t i = 0; i < SIZE; ++i, left /= 3) {
            small[i + 1] = (uint8_t)values[left % 3];
            large[i + 1] = values[left % 3];
        }
        for (size_t n = 0; n <= SIZE; ++n) {
            for (size_t k = 0; k < sizeof(keys) / sizeof(*keys); ++k) {
                size_t p = 0, q = 0;
                while (p < n && small[p + 1] != keys[k]) ++p;
                while (q < n && large[q + 1] != keys[k]) ++q;
                if (!bytes(lendlib_split(b, n, keys[k]), b, 0, p)) return 1;
                if (!words(lendlib_prefix(w, n, keys[k]), w, 0, q)) return 2;
                for (size_t start = 0; start <= n; ++start) {
                    size_t end = start;
                    while (end < n && small[end + 1] != keys[k]) ++end;
                    if (!bytes(lendlib_field(start, b, n, keys[k]), b, start, end - start)) return 3;
                    end = start;
                    while (end < n && large[end + 1] != keys[k]) ++end;
                    if (!words(lendlib_seek(w, n, start, keys[k]), w, end, n - end)) return 9;
                }
            }
            for (size_t i = 0; i <= SIZE + 2; ++i) {
                size_t at = i == SIZE + 2 ? UINTPTR_MAX : i;
                size_t start = at < n ? at : n;
                if (!bytes(lendlib_tail(b, n, at), b, start, n - start)) return 4;
                if (!words(lendlib_words(w, n, at), w, start, n - start)) return 5;
                if (at > n) continue;
                for (size_t cap = 0; cap <= SIZE; ++cap) {
                    size_t len = cap < n - at ? cap : n - at;
                    if (!bytes(lendlib_clip(w, cap, b, n, at), b, at, len)) return 6;
                }
            }
        }
        left = code;
        for (size_t i = 0; i < SIZE; ++i, left /= 3)
            if (small[i + 1] != (uint8_t)values[left % 3] || large[i + 1] != values[left % 3]) return 7;
        if (small[0] != 1 || small[SIZE + 1] != 1 || large[0] != 1 || large[SIZE + 1] != 1) return 8;
    }
    return 0;
}

#include "pel_main.h"
