#include "alloc.h"
#include <string.h>

static size_t units(size_t n) {
    return n / 64 + (n % 64 != 0);
}

static size_t choose(const uint64_t *tags, size_t m, size_t lo, size_t hi, size_t n) {
    if (!n || n >= m || tags[0] == UINT64_MAX) return 0;
    size_t start = 1;
    for (size_t i = 1; i < m; ++i) {
        if (tags[i] && (i < lo || i >= hi)) start = i + 1;
        if (i + 1 - start == n) return start;
    }
    return 0;
}

static int valid(const uint64_t *tags, size_t m, size_t p, size_t old, uint64_t id) {
    if (!p || !old || p >= m || old > m - p || !id || id > tags[0]) return 0;
    if ((p > 1 && tags[p - 1] == id) || (p + old < m && tags[p + old] == id)) return 0;
    for (size_t j = 0; j < old; ++j) if (tags[p + j] != id) return 0;
    return 1;
}

static void issue(uint64_t *tags, size_t p, size_t n) {
    uint64_t fresh = ++tags[0];
    for (size_t j = 0; j < n; ++j) tags[p + j] = fresh;
}

size_t extents_allocate8(uint64_t *tags, size_t m, size_t bytes) {
    size_t n = units(bytes);
    size_t q = choose(tags, m, 0, 0, n);
    if (q) issue(tags, q, n);
    return q;
}

size_t extents_release8(uint64_t *tags, size_t m, size_t p, size_t bytes, size_t id) {
    size_t n = units(bytes);
    if (!valid(tags, m, p, n, id)) return 0;
    memset(tags + p, 0, sizeof(uint64_t) * n);
    return 1;
}

size_t extents_resize8(uint64_t *restrict tags, size_t m, uint8_t *restrict data, size_t capacity,
                       size_t p, size_t bytes, size_t id, size_t requested) {
    (void)capacity;
    size_t old = units(bytes), n = units(requested);
    if (!valid(tags, m, p, old, id)) return 0;
    size_t q = choose(tags, m, p, p + old, n);
    if (!q) return 0;
    memset(tags + p, 0, sizeof(uint64_t) * old);
    issue(tags, q, n);
    if (q != p) memmove(data + (q - 1) * 64, data + (p - 1) * 64, bytes < requested ? bytes : requested);
    return q;
}
