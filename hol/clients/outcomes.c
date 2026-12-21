#include "outcomes.h"

static int pel_main(void) {
    uint8_t data[35];
    uint64_t words[35];
    for (size_t cap = 0; cap <= 32; ++cap) {
        for (size_t n = 0; n <= cap; ++n) {
            for (size_t j = 0; j <= cap + 2; ++j) {
                size_t at = j == cap + 2 ? SIZE_MAX : j;
                size_t offset = n & 1;
                for (size_t i = 0; i < 35; ++i) {
                    data[i] = (uint8_t)(31 * i + 7);
                    words[i] = SIZE_MAX - 421 * i;
                }
                if (outcomes_change8(data + offset, n, at, 93) != (at < n ? n : at)) return 1;
                for (size_t i = 0; i < 35; ++i) {
                    uint8_t prev = (uint8_t)(31 * i + 7);
                    if (data[i] != (at < n && i == offset + at ? 93 : prev)) return 2;
                    data[i] = prev;
                }
                size_t want = at < n ? n : n < cap ? n + 1 : at;
                if (outcomes_save8(data + offset, cap, n, at, 255) != want) return 3;
                for (size_t i = 0; i < 35; ++i) {
                    size_t where = at < n ? at : n;
                    uint8_t prev = (uint8_t)(31 * i + 7);
                    if (data[i] != (where < cap && i == offset + where ? 255 : prev)) return 4;
                }
                for (size_t k = 0; k < 3; ++k) {
                    size_t reason = k == 0 ? 0 : k == 1 ? SIZE_MAX : at;
                    size_t item = SIZE_MAX - at;
                    if (outcomes_offer64(words + offset, cap, n, item, reason) != (n < cap ? n + 1 : reason)) return 5;
                    for (size_t i = 0; i < 35; ++i) {
                        size_t prev = SIZE_MAX - 421 * i;
                        if (words[i] != (n < cap && i == offset + n ? item : prev)) return 6;
                        words[i] = prev;
                    }
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
