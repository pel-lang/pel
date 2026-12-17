#include "decisions.h"

static int pel_main(void) {
    for (size_t i = 0; i < 131072; i++) {
        size_t w = i * UINT64_C(11400714819323198485);
        size_t d = (w >> 7) + 1;
        size_t x = i % 4 == 0 ? d : i % 4 == 1 ? d - 1 : i % 4 == 2 ? w : SIZE_MAX;
        size_t v = i & 511, b = (i >> 9) & 255;
        size_t limit = w % 257, base = 256 + b, at = b % 250;
        if (decisions_index(v, limit) != (v < limit ? v : 0)) return 1;
        if (decisions_index_edge(v, 257) != (v <= 256 ? v & 255 : 0)) return 2;
        if (decisions_within(x, d) != (x >= d)) return 3;
        if (decisions_within_edge(x, d) != (x >= d)) return 4;
        if (decisions_sorted(x, d - 1, d) != (x >= d)) return 5;
        if (decisions_clamped(v, b) != (v < b ? v : b)) return 6;
        if (decisions_equal(v, b) != (v == b ? b : 0)) return 7;
        if (decisions_lower(v, base) != (v > base ? v - base : 0)) return 8;
        if (decisions_after(v, at) != (v <= at ? v + 6 : v >> 8)) return 9;
        if (decisions_nonzero(x, d) != x / d) return 10;
        if (decisions_bucket(b, base) != b) return 11;
        if (decisions_bump(v, limit) != v + (v < limit)) return 12;
        if (decisions_different(v, b) != (v != b)) return 13;
        if (decisions_region(1099511627520 + b) != UINT32_MAX) return 14;
        if (decisions_region_edge(1099511627520 + i % 257) != (size_t)UINT32_MAX + (i % 257 == 256)) return 15;
        if (decisions_fixed(UINT64_C(18446744073634512888)) != ~(size_t)(1145 << 16)) return 16;
    }
    if (decisions_bump(SIZE_MAX, 256) != SIZE_MAX) return 17;
    if (decisions_sorted(SIZE_MAX - 1, SIZE_MAX - 1, SIZE_MAX) != 0) return 18;
    return 0;
}

#include "pel_main.h"
