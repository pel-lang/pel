#include "dispatch.h"

static int pel_main(void) {
    const size_t tags[] = {0, 1, 2, 3, SIZE_MAX, SIZE_MAX / 2 + 1, 0xdeadbeeffedcba98};
    for (size_t i = 0; i < sizeof(tags) / sizeof(tags[0]); ++i) {
        size_t tag = tags[i];
        for (size_t a = 0; a < 5; ++a) {
            for (size_t b = 0; b <= 31; ++b) {
                for (size_t g = 0; g <= 31; ++g) {
                    size_t left = a + b + 11, right = 1 + 4 + 7 + g;
                    int yes = a == 0 ? left < right : a == 1 ? left > right : left == right;
                    if (dispatch_classify(a, b, 11, 1, 4, 7, g, tag) != (yes ? tag : 0)) return 1;
                }
            }
        }
        for (size_t cap = 0; cap <= 31; ++cap) {
            for (size_t n = 0; n <= cap; ++n) {
                for (size_t j = 0; j <= cap + 2; ++j) {
                    size_t at = j > cap + 1 ? SIZE_MAX : j;
                    size_t pos = at < n ? at : n;
                    uint8_t data[33];
                    for (size_t k = 0; k < 33; ++k) data[k] = (uint8_t)(5 * k);
                    size_t want = at < n ? n : n < cap ? n + 1 : tag;
                    if (dispatch_save8(data + 1, cap, n, at, 255, tag) != want) return 2;
                    for (size_t k = 0; k < 33; ++k) {
                        if (data[k] != (pos < cap && k == pos + 1 ? 255 : 5 * k)) return 3;
                    }
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
