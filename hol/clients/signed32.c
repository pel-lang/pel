#include "signed32.h"

static int64_t decode(size_t x) {
    int64_t bits = (uint32_t)x;
    return bits <= INT32_MAX ? bits : bits - INT64_C(4294967296);
}

static size_t encode(int64_t x) {
    return x < INT32_MIN || x > INT32_MAX ? UINT64_C(4294967296) : (uint32_t)x;
}

static int check(size_t x, size_t y) {
    int64_t a = decode(x), b = decode(y);
    if (signed32_signum(x) != encode((a > 0) - (a < 0))) return 1;
    if (signed32_magnitude(x) != (size_t)(a < 0 ? -a : a)) return 2;
    if (signed32_compare(x, y) != (size_t)(1 + (a > b) - (a < b))) return 3;
    if (signed32_checked_add(x, y) != encode(a + b)) return 4;
    if (signed32_checked_sub(x, y) != encode(a - b)) return 5;
    if (signed32_sign_i32((int32_t)a) != (a > 0) - (a < 0)) return 6;
    if (signed32_minimum((int32_t)a, (int32_t)b) != (a < b ? a : b)) return 7;
    if (signed32_choose(x, (int32_t)b, y) != (b < 0 ? x : y)) return 8;
    if (signed32_saturating_neg((int32_t)a) != (a == INT32_MIN ? INT32_MAX : -a)) return 9;
    if (signed32_saturating_inc((int32_t)a) != (a == INT32_MAX ? INT32_MAX : a + 1)) return 10;
    const uint64_t words[2] = {x, y};
    size_t i = x & 3;
    if (signed32_get_i32(words, 2, i, -19) != (i == 0 ? a : i == 1 ? b : -19)) return 11;
    uint8_t bytes[4] = {3, 7, 11, 13};
    if (signed32_store_sign((int32_t)a, bytes + 1, i) != a) return 12;
    if (bytes[0] != 3 || bytes[1] != (i ? (a < 0) : 7) || bytes[2] != 11 || bytes[3] != 13) return 13;
    return 0;
}

static int pel_main(void) {
    const size_t edges[] = {
        0, 1, 2, 32767, 65535, INT32_MAX - 1, INT32_MAX, UINT32_C(0x80000000),
        UINT32_C(0x80000001), UINT32_MAX - 1, UINT32_MAX, UINT64_C(4294967296),
        UINT64_C(0x17fffffff), UINT64_C(0x180000000), UINT64_C(0x8000000000000001), SIZE_MAX
    };
    for (size_t j = 0; j < sizeof(edges) / sizeof(*edges); j++) {
        for (size_t k = 0; k < sizeof(edges) / sizeof(*edges); k++) {
            int status = check(edges[j], edges[k]);
            if (status) return status;
        }
        for (int32_t v = -32768; v <= 32767; v++) {
            int status = check((uint32_t)v, edges[j]);
            if (status) return status;
        }
    }
    return 0;
}

#include "pel_main.h"
