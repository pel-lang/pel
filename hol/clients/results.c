#include "results.h"

static int pel_main(void) {
    size_t positions[] = {0, 1, 2, 3, 4, SIZE_MAX};
    size_t errors[] = {0, 1, UINT64_C(0x8000000000000011), SIZE_MAX};
    for (size_t len = 0; len <= 4; ++len) {
        for (size_t i = 0; i < 6; ++i) {
            for (size_t j = 0; j < 6; ++j) {
                for (size_t k = 0; k < 4; ++k) {
                    uint8_t a[] = {91, 0, 1, 255, 15, 31};
                    uint64_t b[] = {71, 0, 1, UINT64_MAX, 23, 47};
                    const uint8_t saved_a[] = {91, 0, 1, 255, 15, 31};
                    const uint64_t saved_b[] = {71, 0, 1, UINT64_MAX, 23, 47};
                    size_t x = positions[i], y = positions[j], h = errors[k], t = errors[3-k];
                    uint64_t pair[] = {21, 22, 23};
                    uint64_t *out = pair+1;
                    if (results_fetch8(a+1, len, x, h, out, 1) != (x < len) ||
                        *out != (x < len ? a[1+x] : h)) return 1;
                    *out = 7;
                    if (results_fetch64(b+1, len, x, t, out, 1) != (x < len) ||
                        *out != (x < len ? b[1+x] : t)) return 2;
                    for (unsigned mask = 0; mask < 16; ++mask) {
                        uint64_t epoch = k == 3 ? UINT64_MAX : 9;
                        uint64_t tags[5] = {epoch, mask&1, mask&2, mask&4, mask&8};
                        int available = epoch != UINT64_MAX && mask != 15;
                        size_t ok = available && x < len;
                        *out = 11;
                        if (results_lease8(tags, 5, a+1, len, x, h, out, 1) != ok ||
                            *out != (!available ? UINT64_MAX : ok ? a[1+x] : h) ||
                            tags[0] != epoch + available) return 3;
                        *out = 12;
                        if (results_lease64(tags, 5, b+1, len, x, t, out, 1) != ok ||
                            *out != (!available ? UINT64_MAX : ok ? b[1+x] : t) ||
                            tags[0] != epoch + 2*available) return 4;
                        for (unsigned m = 0; m < 4; ++m)
                            if (tags[1+m] != (mask & (1u << m))) return 5;
                    }
                    size_t ok = x < len && y < len;
                    *out = 17;
                    if (results_replace8(a+1, len, x, y, h, t, out, 1) != ok ||
                        *out != (x >= len ? h : y >= len ? t : saved_a[1+y])) return 6;
                    *out = 18;
                    if (results_replace64(b+1, len, x, y, h, t, out, 1) != ok ||
                        *out != (x >= len ? h : y >= len ? t : saved_b[1+y])) return 7;
                    if (pair[0] != 21 || pair[2] != 23) return 8;
                    for (size_t m = 0; m < 6; ++m) {
                        size_t from = ok && m == y+1 ? x+1 : m;
                        if (a[m] != saved_a[from] || b[m] != saved_b[from]) return 9;
                    }
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
