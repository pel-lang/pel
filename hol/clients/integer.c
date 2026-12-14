#include "integer.h"

static int pel_main(void) {
    const size_t sign = UINT64_C(1) << 63;
    const size_t edges[] = {0, 1, 2, 255, 256, 65535, 65536, UINT32_MAX, (size_t)UINT32_MAX + 1,
                            sign - 2, sign - 1, sign, sign + 1, SIZE_MAX - 1, SIZE_MAX};
    if (integer_high() != (UINT64_C(1) << 48)) return 1;
    const size_t n = sizeof edges / sizeof *edges;
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            for (size_t k = 0; k < n; k++) {
                size_t x = edges[i], y = edges[j], a = edges[k], b = ~a;
                if (integer_minimum(x, y) != (x < y ? x : y)) return 2;
                if (integer_same(x, y, a, b) != (x == y ? a : b)) return 3;
                if (integer_priority(a, x, y, b) != (y < x ? b : a)) return 4;
                if (integer_signed_pick(a, x, b, y) != ((x ^ sign) < (y ^ sign) ? a : b)) return 5;
                x &= UINT32_MAX;
                y &= UINT32_MAX;
                a &= UINT32_MAX;
                if (integer_stride(a, x, y) != y * x + a) return 6;
                if (integer_product(x, y) != x * y) return 7;
                if (integer_join(x, y) != ((y << 32) | x)) return 8;
                x &= UINT16_MAX;
                y &= UINT16_MAX;
                if (integer_accum(x, y) != x * (y + 1)) return 9;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
