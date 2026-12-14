#include "compose.h"

static int pel_main(void) {
    const size_t sign = UINT64_C(1) << 63;
    const size_t edges[] = {0, 1, 2, 3, 7, 8, 255, 65535, 65536, UINT32_MAX, sign - 1, sign,
                            sign + 1, SIZE_MAX - 1, SIZE_MAX};
    const size_t n = sizeof edges / sizeof *edges;
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            size_t a = edges[i], b = edges[j];
            size_t x = a < b ? a : b, y = a < b ? b : a;
            if (compose_longest(a, b) != y) return 1;
            for (size_t k = 0; k < n; k++) {
                size_t c = edges[k], count = y - x;
                size_t used = c < count ? c : count;
                if (compose_remaining(x, y, used) != count - used) return 2;
                size_t offset = c < SIZE_MAX - y ? c : SIZE_MAX - y;
                if (compose_difference(x, y, offset) != count + offset) return 3;
                size_t u = a & UINT32_MAX, v = b & UINT32_MAX, scale = c & UINT32_MAX;
                if (compose_row_at(scale, u, v) != scale + u * v) return 4;
                scale >>= 1;
                size_t area = (u + v) * scale;
                if (compose_pair_scale(u, v, scale) != area) return 5;
                size_t base = k & 1 ? SIZE_MAX - area : 0;
                if (compose_blend(u, v, scale, base) != area + base) return 6;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
