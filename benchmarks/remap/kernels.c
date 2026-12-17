#include "remap.h"

size_t remap_upper(const uint8_t *restrict src, size_t n, uint8_t *restrict dst, size_t size) {
    (void)size;
    size_t i = 0;
    for (; i < n; ++i) {
        const uint8_t x = src[i];
        dst[i] = x >= 97 && x <= 122 ? x - 32 : x;
    }
    return n;
}

size_t remap_scale(const uint8_t *restrict src, size_t n, uint8_t *restrict dst, size_t size) {
    (void)size;
    size_t i = 0;
    for (; i < n; ++i) {
        const uint8_t x = src[i];
        dst[i] = x >= 5 && x <= 62 ? x + 40 : x;
    }
    return n;
}

size_t remap_mark(const uint8_t *restrict src, size_t n, uint8_t *restrict dst, size_t size) {
    (void)size;
    size_t i = 0;
    for (; i < n; ++i) {
        const uint8_t x = src[i];
        dst[i] = x == 0 ? 255 : x;
    }
    return n;
}

size_t remap_clip(const uint8_t *restrict src, size_t n, uint8_t *restrict dst, size_t size, size_t ceiling) {
    (void)size;
    const uint8_t cap = (uint8_t)ceiling;
    size_t i = 0;
    for (; i < n; ++i) {
        const uint8_t x = src[i];
        dst[i] = x > cap ? cap : x;
    }
    return n;
}
