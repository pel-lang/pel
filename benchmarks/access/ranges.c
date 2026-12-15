#include "ranges.h"
#include <string.h>

size_t ranges_from8(const uint8_t *src, size_t n, size_t start, uint8_t *dst, size_t m, size_t at, size_t count) {
    (void)n;
    (void)m;
    memcpy(dst + at, src + start, count * sizeof(*dst));
    return count;
}

size_t ranges_within8(uint8_t *s, size_t n, size_t src, size_t dst, size_t count) {
    (void)n;
    memmove(s + dst, s + src, count * sizeof(*s));
    return count;
}

size_t ranges_fill8(uint8_t *s, size_t n, size_t start, size_t count, size_t value) {
    (void)n;
    memset(s + start, (int)value, count);
    return count;
}

size_t ranges_from64(const uint64_t *src, size_t n, size_t start, uint64_t *dst, size_t m, size_t at, size_t count) {
    (void)n;
    (void)m;
    memcpy(dst + at, src + start, count * sizeof(*dst));
    return count;
}

size_t ranges_within64(uint64_t *s, size_t n, size_t src, size_t dst, size_t count) {
    (void)n;
    memmove(s + dst, s + src, count * sizeof(*s));
    return count;
}

size_t ranges_fill64(uint64_t *s, size_t n, size_t start, size_t count, size_t value) {
    (void)n;
    for (size_t j = 0; j < count; ++j) s[start + j] = value;
    return count;
}
