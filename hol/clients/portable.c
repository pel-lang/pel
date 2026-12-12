#include "portable.h"

static uint8_t bytes[258];
static uint64_t words[258];
static uint64_t state = UINT64_C(0x44a731fffffe83fe);

static uint64_t next(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static int store(size_t length, size_t at, size_t value, size_t width) {
    uint8_t actual[20], expected[20];
    for (size_t j = 0; j < 20; j++) actual[j] = expected[j] = (uint8_t)(value + 97 * j);
    int fits = at <= length && width <= length - at && value < ((size_t)1 << (8 * width));
    if (fits) {
        for (size_t j = 0; j < width; j++) expected[2 + at + j] = (uint8_t)(value >> (8 * (width - 1 - j)));
    }
    size_t (*put)(uint8_t *, size_t, size_t, size_t) = width == 2 ? portable_put16 : portable_put32;
    size_t (*read)(const uint8_t *, size_t, size_t, size_t) = width == 2 ? portable_read16 : portable_read32;
    if (put(actual + 2, length, at, value) != (fits ? at + width : 0)) return 13;
    for (size_t j = 0; j < 20; j++) if (actual[j] != expected[j]) return 14;
    if (fits && read(actual + 2, length, at, SIZE_MAX) != value) return 15;
    return 0;
}

static int check(size_t a, size_t b, size_t x, size_t y) {
    if (portable_max(a, b) != (a < b ? b : a)) return 2;
    if (portable_select(a, b, x, y) != (a == b ? x : y)) return 3;
    size_t hi = a < b && x < y ? UINT64_MAX : 0x101;
    if (portable_window(a, b, x, y, UINT64_MAX, 0x101) != hi) return 4;
    if (a <= SIZE_MAX - b && portable_add(a, b) != a + b) return 5;
    size_t n = a > b ? a - b : 0;
    if (portable_room(a, b, x) != (n < x ? n : x)) return 6;
    size_t length = y % 258, i = (x & 1) ? b % 259 : b;
    size_t word = i < length ? words[i + 1] : a;
    size_t byte = i < length ? bytes[i + 1] : a;
    if (portable_get(words + 1, length, i, a) != word) return 7;
    if (portable_byte(i, bytes + 1, length, a) != byte) return 8;
    size_t room = i < length ? length - i : 0;
    size_t hi16 = room < 2 ? b : (size_t)bytes[i + 1] << 8 | bytes[i + 2];
    size_t hi32 = room < 4 ? b : hi16 << 16 | (size_t)bytes[i + 3] << 8 | bytes[i + 4];
    if (portable_read16(bytes + 1, length, i, b) != hi16) return 9;
    if (portable_read32(bytes + 1, length, i, b) != hi32) return 10;
    if (portable_merge(a, b, x) != ((a & ~b) | (x & b))) return 11;
    if (portable_first(y) != (y >> 56)) return 12;
    if (portable_pack16(a, b) != ((size_t)(uint16_t)a << 16 | (uint16_t)b)) return 18;
    if (portable_patch32(a, b) != ((a >> 32) << 32 | (uint32_t)b)) return 19;
    size_t pos = (b & 1) ? i : x % 18;
    uint8_t out[20];
    for (size_t j = 0; j < 20; j++) out[j] = (uint8_t)(j + 5 * b);
    size_t nout = a % 17;
    int copy = pos < nout && i < length;
    size_t old = copy ? out[2 + pos] : 256;
    if (portable_replace(bytes + 1, length, i, out + 2, nout, pos) != old) return 16;
    for (size_t j = 0; j < 20; j++) {
        if (out[j] != (copy && j == pos + 2 ? byte : (uint8_t)(j + 5 * b))) return 17;
    }
    int status = store(y % 17, pos, (b & 2) ? a : (uint16_t)a, 2);
    if (status) return status;
    return store(y % 17, pos, (b & 2) ? a : (uint32_t)a, 4);
}

static int pel_main(void) {
    if (portable_width() != sizeof(size_t)) return 1;
    for (size_t i = 0; i < 258; i++) {
        words[i] = next();
        bytes[i] = (uint8_t)i;
    }
    const size_t cases[] = {0, 1, 255, 256, 257, 0xffffffff, (size_t)1 << 63, SIZE_MAX - 1, SIZE_MAX};
    for (size_t i = 0; i < 9; i++) {
        for (size_t j = 0; j < 9; j++) {
            for (size_t k = 0; k < 9; k++) {
                int status = check(cases[i], cases[j], cases[k], cases[8 - i]);
                if (status) return status;
            }
        }
    }
    for (size_t i = 0; i < 131072; i++) {
        size_t a = next();
        size_t b = next();
        size_t x = next();
        size_t y = next();
        int status = check(a, i % 32 ? b : a, x, y);
        if (status) return status;
    }
    for (size_t value = 0; value < 65536; value++) {
        int status = store(16, value % 15, value, 2);
        if (status) return status;
    }
    return 0;
}

#include "pel_main.h"
