#include <stddef.h>
#include <stdint.h>

extern size_t pel_sum_first(size_t, size_t);
extern size_t pel_sum_second(size_t, size_t);

static int pel_main(void) {
    for (size_t i = 0; i < 131072; i++) {
        size_t a = i * 11400714819323198485ull;
        size_t b = SIZE_MAX - (i << 2);
        size_t sum = a % 256 + b % 256;
        if (pel_sum_first(a, b) != sum) return 1;
        if (pel_sum_second(a, b) != sum) return 2;
    }
    return 0;
}

#include "pel_main.h"
