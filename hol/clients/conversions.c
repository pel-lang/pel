#include "conversions.h"

static int32_t extend(size_t x, unsigned bits) {
    int64_t size = INT64_C(1) << bits;
    int64_t low = (int64_t)(x & (size_t)(size - 1));
    return (int32_t)(low < size / 2 ? low : low - size);
}

static int check(size_t x) {
    int32_t b = extend(x, 8);
    int32_t h = extend(x, 16);
    int32_t word = extend(x, 32);
    if (conversions_extend8(x) != b) return 1;
    if (conversions_extend16(x) != h) return 2;
    if (conversions_bits8(x) != (uint32_t)b) return 3;
    if (conversions_bits16(x) != (uint32_t)h) return 4;
    if (conversions_low8(word) != (uint8_t)x) return 5;
    if (conversions_low16(word) != (uint16_t)x) return 6;
    if (conversions_plus8(x) != b + 1) return 7;
    if (conversions_minus16(x) != h - 7) return 8;
    if (conversions_next8(x) != extend(x + 1, 8)) return 9;
    if (conversions_prev16(x) != extend(x - 1, 16)) return 10;
    if (conversions_checked8(b) != b) return 11;
    if (conversions_checked16(h) != h) return 12;
    if (b < INT8_MAX && conversions_bump8(b) != b + 1) return 13;
    if (h < INT16_MAX && conversions_bump16(h) != h + 1) return 14;
    return 0;
}

static int pel_main(void) {
    const size_t high[] = {0, UINT64_C(0x827ba50480000000), UINT64_C(0x800000007fff0000), UINT64_C(0xffffffffffff0000)};
    for (size_t j = 0; j < sizeof high / sizeof high[0]; j++) {
        for (size_t x = 0; x < 65536; x++) {
            int status = check(x | high[j]);
            if (status) return status;
        }
    }
    return 0;
}

#include "pel_main.h"
