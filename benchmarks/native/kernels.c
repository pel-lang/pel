#include "bench.h"
#include <string.h>

size_t bench_madd(size_t a, size_t b, size_t c) {
    return a * b + c;
}

size_t bench_smax(size_t a, size_t b) {
    return (int64_t)a >= (int64_t)b ? a : b;
}

static inline size_t together(size_t a, size_t b) {
    return a + b;
}

static inline size_t triple(size_t a, size_t b, size_t c) {
    return together(together(a, b), c);
}

size_t bench_sum_six(size_t a, size_t b, size_t c, size_t d, size_t e, size_t f) {
    return triple(a, b, c) + triple(d, e, f);
}

size_t bench_read32(const uint8_t *p, size_t n, size_t i, size_t fallback) {
    if (i > n || n - i < 4) return fallback;
    uint32_t value;
    memcpy(&value, p + i, sizeof(value));
    return __builtin_bswap32(value);
}

size_t bench_find_byte(const uint8_t *p, size_t n, size_t key) {
    if (key > UINT8_MAX) return n;
#ifdef PEL_EXPLICIT_LOOPS
    for (size_t i = 0; i < n; ++i)
        if (p[i] == key) return i;
    return n;
#else
    const uint8_t *match = memchr(p, (int)key, n);
    return match ? (size_t)(match - p) : n;
#endif
}

size_t bench_common_prefix(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    size_t size = n < m ? n : m;
    size_t i = 0;
    while (i < size && a[i] == b[i]) ++i;
    return i;
}

size_t bench_sum_bytes(const uint8_t *p, size_t n) {
    size_t result = 0;
    for (size_t i = 0; i < n; ++i) result += p[i];
    return result;
}

size_t bench_copy(const uint8_t *restrict p, size_t n, uint8_t *restrict dst, size_t capacity) {
    (void)capacity;
#ifdef PEL_EXPLICIT_LOOPS
    for (size_t i = 0; i < n; ++i) dst[i] = p[i];
#else
    memcpy(dst, p, n);
#endif
    return n;
}

size_t bench_upper(const uint8_t *restrict p, size_t n, uint8_t *restrict dst, size_t capacity) {
    (void)capacity;
    for (size_t i = 0; i < n; ++i) {
        uint8_t c = p[i];
        dst[i] = c >= 'a' && c <= 'z' ? c - 32 : c;
    }
    return n;
}

size_t bench_fill(uint64_t *p, size_t n, size_t value) {
    for (size_t i = 0; i < n; ++i) p[i] = value;
    return n;
}

size_t bench_reverse(uint64_t *p, size_t n) {
    for (size_t i = 0; i < n / 2; ++i) {
        uint64_t v = p[i];
        p[i] = p[n - i - 1];
        p[n - i - 1] = v;
    }
    return n;
}
