#include "stackargs.h"

static int pel_main(void) {
    uint8_t a[16], b[16], d[16];
    uint64_t x[16], y[16], z[16];
    for (size_t i = 0; i < 16; ++i) {
        a[i] = (uint8_t)(i*123+31);
        b[i] = (uint8_t)(255-i*7);
        x[i] = UINT64_MAX-i;
        y[i] = (uint64_t)i << 48;
    }
    for (size_t start = 0; start <= 4; ++start) {
        uint64_t weight = 0, sum = 0, flags = 0;
        for (size_t j = 0; j < 12; ++j) {
            uint64_t v = a[start+j];
            weight += (j+1)*v;
            sum += v;
            if (j < 7) flags += (j+1)*v;
        }
        if (stackargs_weigh(a+start, 16-start) != weight ||
            stackargs_roundtrip(a+start, 16-start) != 13*sum) return 1;
        if (stackargs_flags(a+start, 16-start, UINT16_MAX, UINT32_MAX) !=
            flags + 8*UINT16_MAX + UINT64_C(9)*UINT32_MAX) return 2;
    }
    for (size_t i = 0; i < 16; ++i) {
        for (size_t j = 0; j < 16; ++j) {
            for (size_t cap = 2; cap <= 14; ++cap) {
                for (size_t k = 0; k < 16; ++k) {
                    d[k] = (uint8_t)(k+15);
                    z[k] = k+25;
                }
                if (stackargs_place8(d+1, cap, a, 16, b, 16, i, j) != cap-1 ||
                    stackargs_place64(z+1, cap, x, 16, y, 16, i, j) != cap-1) return 3;
                for (size_t k = 0; k < 16; ++k) {
                    if (d[k] != (k == 1 ? a[i] : k == cap ? b[j] : k+15)) return 4;
                    if (z[k] != (k == 1 ? x[i] : k == cap ? y[j] : k+25)) return 5;
                }
                for (size_t used = cap-2; used <= cap; ++used) {
                    size_t p = i == 15 ? SIZE_MAX : i, q = j == 15 ? SIZE_MAX : j;
                    size_t err = p >= cap ? 1 : used == cap ? 2 : q >= cap ? 3 : used+1 == cap ? 4 : 0;
                    size_t n = err == 0 ? 2 : err >= 3;
                    uint64_t sd[] = {7, used, 9}, sz[] = {11, used, 13};
                    for (size_t k = 0; k < 16; ++k) {
                        d[k] = 52;
                        z[k] = 62;
                    }
                    if (stackargs_choose8(d+1, cap, sd+1, 1, a, cap, p, q) != err ||
                        stackargs_choose64(z+1, cap, sz+1, 1, x, cap, p, q) != err) return 6;
                    if (sd[1] != used+n || sz[1] != used+n || sd[0] != 7 || sd[2] != 9 ||
                        sz[0] != 11 || sz[2] != 13) return 7;
                    for (size_t k = 0; k < 16; ++k) {
                        int set = used < k && k <= used+n;
                        size_t at = k == used+1 ? p : q;
                        if (d[k] != (set ? a[at] : 52) || z[k] != (set ? x[at] : 62)) return 8;
                    }
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
