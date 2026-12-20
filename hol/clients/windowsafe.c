#include "windowsafe.h"

static int check(size_t len, size_t cap, size_t lo, size_t hi, size_t at) {
    uint8_t src8[9], dst8[9];
    uint64_t src64[9], dst64[9];
    for (size_t i = 0; i < 9; ++i) {
        src8[i] = (uint8_t)(215 + i);
        src64[i] = UINT64_MAX - i;
    }
    int active = lo <= hi && hi <= len;
    size_t n = active ? hi - lo : 0;
    size_t code = active ? n : SIZE_MAX;
    if (windowsafe_width8(src8 + 1, len, lo, hi, SIZE_MAX) != code) return 1;
    if (windowsafe_width64(src64 + 1, len, lo, hi, SIZE_MAX) != code) return 2;
    for (int op = 0; op < 3; ++op) {
        for (size_t i = 0; i < 9; ++i) {
            dst8[i] = (uint8_t)i;
            dst64[i] = 73 + i;
        }
        size_t start = at, count = 0;
        if (op == 0) {
            start = lo;
            code = lo <= hi && hi <= cap;
            count = code ? hi - lo : 0;
            if (windowsafe_write8(dst8 + 1, cap, lo, hi, 243) != code) return 3;
            if (windowsafe_write64(dst64 + 1, cap, lo, hi, UINT64_MAX) != code) return 4;
        } else if (op == 1) {
            code = !active ? 1 : (at > cap || n > cap - at) ? 2 : 0;
            count = code ? 0 : n;
            if (windowsafe_copy8(src8 + 1, len, lo, hi, dst8 + 1, cap, at) != code) return 5;
            if (windowsafe_copy64(src64 + 1, len, lo, hi, dst64 + 1, cap, at) != code) return 6;
        } else {
            start = at <= cap ? at : cap;
            uint64_t a[3] = {41, start, 43}, b[3] = {61, start, 63};
            count = n <= cap - start ? n : cap - start;
            code = !active ? 1 : count < n ? 2 : 0;
            if (windowsafe_append8(dst8 + 1, cap, a + 1, 1, src8 + 1, len, lo, hi) != code) return 7;
            if (windowsafe_append64(dst64 + 1, cap, b + 1, 1, src64 + 1, len, lo, hi) != code) return 8;
            if (a[0] != 41 || b[0] != 61 || a[2] != 43 || b[2] != 63) return 9;
            if (a[1] != start + count || b[1] != start + count) return 10;
        }
        for (size_t i = 0; i < 9; ++i) {
            if (src8[i] != 215 + i || src64[i] != UINT64_MAX - i) return 11;
            if (i > start && i - start <= count) {
                if (dst8[i] != (op ? src8[lo + (i - start)] : 243)) return 12;
                if (dst64[i] != (op ? src64[lo + (i - start)] : UINT64_MAX)) return 13;
            } else if (dst8[i] != i || dst64[i] != 73 + i) return 14;
        }
    }
    return 0;
}

static int pel_main(void) {
    const size_t offsets[10] = {0, 1, 2, 3, 4, 5, 6, 7, 8, SIZE_MAX};
    for (size_t len = 0; len <= 7; ++len)
        for (size_t cap = 0; cap <= 7; ++cap)
            for (size_t i = 0; i < 10; ++i)
                for (size_t j = 0; j < 10; ++j)
                    for (size_t k = 0; k < 10; ++k) {
                        int rc = check(len, cap, offsets[i], offsets[j], offsets[k]);
                        if (rc) return rc;
                    }
    return 0;
}

#include "pel_main.h"
