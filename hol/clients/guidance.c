#include "guidance.h"

static int pel_main(void) {
    for (size_t i = 0; i < 131072; i++) {
        size_t x = i * 11400714819323198485ull;
        size_t y = (x >> 11) ^ i;
        size_t mid = i & 1 ? SIZE_MAX - 1 : x >> 3;
        size_t lo = i & 2 ? mid : mid >> 1;
        size_t d = i & 4 ? SIZE_MAX : mid + 1;
        size_t pick = i & 8 ? x | 1 : 0;
        if (guidance_split(x & 255) != (x & 255)) return 1;
        if (guidance_quotient(x % 1024, 1024 + (y >> 1)) != 0) return 2;
        if (guidance_bucket(512 + (x & 255)) != 2) return 3;
        if (guidance_ordered(lo, mid, d) != lo / d) return 4;
        if (guidance_stride(i % 204, y & 31) != 5 * (i % 204) + 7 + (y & 31)) return 5;
        if (guidance_offset(4 + x % 64, y % 4096) != y % 4096 + x % 64) return 6;
        if (guidance_select(x % 32, y % 32, pick) != (pick ? x : y) % 32) return 7;
        if (guidance_edge(i % 257) != i % 257 % 256) return 8;
        if (guidance_narrow(x) != x % 256) return 9;
    }
    return 0;
}

#include "pel_main.h"
