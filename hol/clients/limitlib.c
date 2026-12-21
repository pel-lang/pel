#include "limitlib.h"

typedef size_t (*extent_fn)(uint64_t *, size_t, size_t, size_t);

static int check(extent_fn call, size_t high, size_t a, size_t b) {
    uint64_t out[] = {SIZE_MAX, 0xdeda74a5, SIZE_MAX};
    size_t expected = a > high ? 1 : b > high ? 2 : b > high - a ? 3 : 0;
    if (call(out + 1, 1, a, b) != expected) return 1;
    if (out[0] != SIZE_MAX || out[2] != SIZE_MAX) return 2;
    if (out[1] != (expected ? 0xdeda74a5 : a + b)) return 3;
    return 0;
}

static int pel_main(void) {
    const extent_fn calls[] = {limitlib_extent8, limitlib_extent16, limitlib_extent32, limitlib_extent64};
    const size_t max[] = {UINT8_MAX, UINT16_MAX, UINT32_MAX, UINT64_MAX};
    for (size_t k = 0; k < 4; ++k) {
        size_t h = max[k];
        size_t x[] = {0, 1, 2, 3, h/2, h/2+1, h-1, h, h+1, SIZE_MAX-1, SIZE_MAX};
        for (size_t i = 0; i < 11; ++i) {
            for (size_t j = 0; j < 11; ++j) {
                if (check(calls[k], h, x[i], x[j])) return 1;
            }
        }
    }
    uint8_t bytes[4] = {255, 255, 255, 255};
    for (size_t i = 0; i <= 256; ++i) {
        for (size_t j = 0; j <= 256; ++j) {
            if (check(calls[0], 255, i, j)) return 2;
            bytes[1] = (uint8_t)i;
            bytes[2] = (uint8_t)j;
            size_t expected = bytes[1]*256u + bytes[2];
            uint64_t out = 0;
            if (limitlib_fetch16(&out, 1, bytes, 4, 1, expected) != 1 || out != expected) return 3;
            if (limitlib_fetch16(&out, 1, bytes, 2, 1, expected) || out != expected) return 4;
            expected = (0xff0000ffu | (expected << 8));
            if (limitlib_fetch32(&out, 1, bytes, 4, 0, expected) != 1 || out != expected) return 5;
            if (limitlib_fetch32(&out, 1, bytes, 4, SIZE_MAX, expected) || out != expected) return 6;
        }
    }
    return 0;
}

#include "pel_main.h"
