#include "remap.h"
#include <arm_neon.h>

size_t remap_upper(const uint8_t *restrict src, size_t n, uint8_t *restrict dst, size_t size) {
    (void)size;
    size_t i = 0;
    for (; n - i >= 16; i += 16) {
        const uint8x16_t x = vld1q_u8(src + i);
        const uint8x16_t range = vsubq_u8(x, vdupq_n_u8(97));
        const uint8x16_t mask = vcleq_u8(range, vdupq_n_u8(25));
        vst1q_u8(dst + i, vaddq_u8(x, vandq_u8(mask, vdupq_n_u8(224))));
    }
    for (; i < n; ++i) {
        const uint8_t x = src[i];
        dst[i] = x >= 97 && x <= 122 ? x - 32 : x;
    }
    return n;
}

size_t remap_scale(const uint8_t *restrict src, size_t n, uint8_t *restrict dst, size_t size) {
    (void)size;
    size_t i = 0;
    for (; n - i >= 16; i += 16) {
        const uint8x16_t x = vld1q_u8(src + i);
        const uint8x16_t range = vsubq_u8(x, vdupq_n_u8(5));
        const uint8x16_t mask = vcleq_u8(range, vdupq_n_u8(57));
        vst1q_u8(dst + i, vaddq_u8(x, vandq_u8(mask, vdupq_n_u8(40))));
    }
    for (; i < n; ++i) {
        const uint8_t x = src[i];
        dst[i] = x >= 5 && x <= 62 ? x + 40 : x;
    }
    return n;
}

size_t remap_mark(const uint8_t *restrict src, size_t n, uint8_t *restrict dst, size_t size) {
    (void)size;
    size_t i = 0;
    for (; n - i >= 16; i += 16) {
        const uint8x16_t x = vld1q_u8(src + i);
        vst1q_u8(dst + i, vorrq_u8(x, vceqq_u8(x, vdupq_n_u8(0))));
    }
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
    for (; n - i >= 16; i += 16) {
        const uint8x16_t x = vld1q_u8(src + i);
        vst1q_u8(dst + i, vminq_u8(x, vdupq_n_u8(cap)));
    }
    for (; i < n; ++i) {
        const uint8_t x = src[i];
        dst[i] = x > cap ? cap : x;
    }
    return n;
}
