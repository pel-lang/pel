#include "netword.h"

static uint64_t state = UINT64_C(0xc781fc1d71554aef);

static uint64_t next(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static int check(size_t n, size_t at, size_t value, size_t width) {
    uint8_t buffer[36], expected[36];
    for (size_t j = 0; j < 36; j++) expected[j] = buffer[j] = (uint8_t)(j * 37 + value);
    uint8_t *data = buffer + 2;
    size_t fallback = next();
    int valid = at <= n && width <= n - at;
    size_t prior = 0;
    if (valid) {
        for (size_t i = 0; i < width; i++) prior = (prior << 8) | data[at + i];
    }
    size_t (*read)(const uint8_t *, size_t, size_t, size_t) = width == 2 ? netword_read16 : netword_read32;
    size_t (*put)(uint8_t *, size_t, size_t, size_t) = width == 2 ? netword_put16 : netword_put32;
    if (read(data, n, at, fallback) != (valid ? prior : fallback)) return 1;
    int fits = valid && value < ((size_t)1 << (8 * width));
    if (fits) {
        for (size_t i = 0; i < width; i++) expected[2 + at + i] = (uint8_t)(value >> (8 * (width - 1 - i)));
    }
    if (put(data, n, at, value) != (fits ? at + width : 0)) return 2;
    for (size_t j = 0; j < 36; j++) if (expected[j] != buffer[j]) return 3;
    if (read(data, n, at, fallback) != (fits ? value : valid ? prior : fallback)) return 4;
    if (netword_swap(value) != ((value & 255) << 8 | ((value >> 8) & 255))) return 5;
    for (size_t i = 0; i < 4; i++) {
        if (netword_octet(value, i) != ((value >> ((3 - i) * 8)) & 255)) return 6;
    }
    if (netword_octet(value, SIZE_MAX) != 256 || netword_octet(value, 4) != 256) return 7;
    if (netword_pack16(value, fallback) != ((value & 65535) << 16 | (fallback & 65535))) return 8;
    if (netword_patch32(fallback, value) != ((fallback >> 32) << 32 | (uint32_t)value)) return 9;
    return 0;
}

static int pel_main(void) {
    const size_t edges[] = {0, 1, 255, 256, 65535, 65536, UINT32_MAX, (size_t)UINT32_MAX + 1, SIZE_MAX};
    for (size_t n = 0; n <= 32; n++) {
        for (size_t i = 0; i < 35; i++) {
            size_t at = i == 34 ? SIZE_MAX : i;
            for (size_t k = 0; k < 9; k++) {
                int status = check(n, at, edges[k], 2);
                if (!status) status = check(n, at, edges[k], 4);
                if (status) return status;
            }
        }
    }
    for (size_t i = 0; i < 65536; i++) {
        int status = check(32, i % 31, i, 2);
        if (!status) status = check(32, i % 29, (uint32_t)next(), 4);
        if (status) return status;
    }
    return 0;
}

#include "pel_main.h"
