#include "returns.h"

static int pel_main(void) {
    for (size_t i = 0; i < 131072; i++) {
        size_t x = i < 65536 ? i : SIZE_MAX - (i - 65536);
        size_t y = (x ^ 40503) * 11400714819323198485ull;
        if (returns_reduce(x) != (x & 255)) return 1;
        if (returns_narrow(y) != (y & 255)) return 2;
        if (returns_bucket(x) != 0) return 3;
        if (returns_pair(x, y) != (x & 255) + (y & 255)) return 4;
    }
    return 0;
}

#include "pel_main.h"
