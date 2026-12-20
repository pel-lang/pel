#include "propagate.h"

static int pel_main(void) {
    uint8_t bytes[35], stash[4];
    uint64_t words[35];
    for (size_t cap = 0; cap <= 32; ++cap) {
        for (size_t n = 0; n <= cap; ++n) {
            size_t shift = n & 1;
            for (size_t i = 0; i < 35; ++i) {
                bytes[i] = 11;
                words[i] = 29;
            }
            size_t partial = n % 2 ? SIZE_MAX : 0;
            size_t expected = n == cap ? 0 : n + 1 == cap ? partial : n + 2;
            if (propagate_pair8(bytes + shift, cap, n, 1, 255, partial) != expected) return 1;
            if (propagate_pair64(words + shift, cap, n, SIZE_MAX, 1, partial) != expected) return 2;
            for (size_t i = 0; i < 35; ++i) {
                int x = i == shift + n && n < cap;
                int y = i == shift + n + 1 && n + 1 < cap;
                if (bytes[i] != (x ? 1 : y ? 255 : 11)) return 3;
                if (words[i] != (x ? SIZE_MAX : y ? 1 : 29)) return 4;
            }
            for (size_t j = 0; j <= cap + 1; ++j) {
                size_t at = j > cap ? SIZE_MAX : j;
                for (size_t size = 0; size <= 2; ++size) {
                    for (size_t i = 0; i < 35; ++i) bytes[i] = 91;
                    for (size_t i = 0; i < 4; ++i) stash[i] = 54;
                    int write = size && at < n;
                    size_t result = !size ? SIZE_MAX : write ? n : at;
                    if (propagate_consume(bytes + shift, cap, n, stash + 1, size, at) != result) return 5;
                    for (size_t i = 0; i < 4; ++i)
                        if (stash[i] != (write && i == 1 ? 0 : 54)) return 6;
                    for (size_t i = 0; i < 35; ++i)
                        if (bytes[i] != (write && i == shift + at ? 54 : 91)) return 7;
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
