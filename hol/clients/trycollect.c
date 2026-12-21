#include "trycollect.h"

static int compare(size_t cap, size_t used, size_t len, size_t arg, int pair) {
    uint8_t data8[11], src8[11];
    uint64_t data64[11], src64[11], n8[3] = {21, used, 23}, n64[3] = {31, used, 33};
    for (size_t i = 0; i < 11; ++i) {
        src8[i] = (uint8_t)(i * 71 + 185);
        src64[i] = UINT64_MAX - 3*i;
        data8[i] = (uint8_t)i;
        data64[i] = 91+i;
    }
    size_t count = pair ? 2 : arg;
    size_t first = pair ? arg : 0;
    size_t done = 0, code = 0;
    while (done < count) {
        if (first >= len || done >= len-first) {
            code = pair ? 2*done+1 : 1;
            break;
        }
        if (used + done == cap) {
            code = pair ? 2*done+2 : 2;
            break;
        }
        done++;
    }
    size_t a = (pair ? trycollect_two8 : trycollect_extend8)(data8+1, cap, n8+1, 1, src8+1, len, arg);
    size_t b = (pair ? trycollect_two64 : trycollect_extend64)(data64+1, cap, n64+1, 1, src64+1, len, arg);
    if (a != code || b != code) return 1;
    if (n8[1] != used+done || n64[1] != used+done) return 2;
    if (n8[0] != 21 || n8[2] != 23 || n64[0] != 31 || n64[2] != 33) return 3;
    for (size_t i = 0; i < 11; ++i) {
        int write = used < i && i <= used+done;
        if (data8[i] != (write ? src8[i-used+first] : i)) return 4;
        if (data64[i] != (write ? src64[i-used+first] : 91+i)) return 5;
        if (src8[i] != (uint8_t)(i*71+185) || src64[i] != UINT64_MAX-3*i) return 6;
    }
    return 0;
}

static int pel_main(void) {
    for (size_t cap = 0; cap <= 9; ++cap)
        for (size_t used = 0; used <= cap; ++used)
            for (size_t len = 0; len <= 9; ++len)
                for (size_t i = 0; i <= 11; ++i)
                    for (int pair = 0; pair <= 1; ++pair) {
                        int rc = compare(cap, used, len, i == 11 ? SIZE_MAX : i, pair);
                        if (rc) return rc;
                    }
    return 0;
}

#include "pel_main.h"
