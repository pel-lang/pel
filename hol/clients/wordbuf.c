#include "wordbuf.h"

enum { SPACE = 288 };

static uint64_t word(size_t i) {
    return UINT64_C(0xa4c6ce9213f1b767) * i;
}

static int check(uint64_t *actual, uint64_t *expected, const uint64_t *prior) {
    for (size_t i = 0; i < SPACE; i++) {
        if (actual[i] != expected[i]) return 0;
        actual[i] = expected[i] = prior[i];
    }
    return 1;
}

static int pel_main(void) {
    uint64_t input[SPACE], prior[SPACE], actual[SPACE], expected[SPACE];
    uint8_t bytes[SPACE];
    for (size_t i = 0; i < SPACE; i++) {
        input[i] = word(i);
        bytes[i] = (uint8_t)(i * 137 + 33);
        actual[i] = expected[i] = prior[i] = ~word(751 + i);
    }
    for (size_t n = 0; n <= 256; n++) {
        for (size_t m = 0; m <= 256; m++) {
            size_t lo = 1 + (n + 17 * m) % 16;
            size_t base = (7 * n + 11 * m) % 17;
            uint64_t *out = actual + lo;
            uint64_t *ref = expected + lo;
            const uint64_t *src = input + base;
            size_t take = n < m ? n : m;
            size_t i = m == 256 ? SIZE_MAX : m;
            size_t j = m % 5 == 0 ? i : (m * 121 + n) % (n + 1);
            size_t value = m == 255 ? SIZE_MAX : word(n * 257 + m);
            size_t stop = n % 5 == 0 ? SIZE_MAX : src[(m * 41 + n) % (take + 1)];
            size_t pos = 0;
            uint64_t old = i < n ? ref[i] : value;
            if (i < n) ref[i] = value;
            if (wordbuf_exchange(out, n, i, value) != old || !check(actual, expected, prior)) return 1;
            if (i < n && j < n) {
                ref[i] = prior[lo + j];
                ref[j] = prior[lo + i];
            }
            if (wordbuf_swap(out, n, i, j) != (size_t)(i < n && j < n) || !check(actual, expected, prior)) return 2;
            for (size_t k = 0; k < n; k++) ref[k] = value;
            if (wordbuf_fill(out, n, value) != n || !check(actual, expected, prior)) return 3;
            for (size_t k = 0; k < take; k++) ref[k] = src[k];
            if (wordbuf_copy_prefix(src, m, out, n) != take || !check(actual, expected, prior)) return 4;
            for (size_t k = 0; k < n - take; k++) ref[k] = prior[lo + take + k];
            if (wordbuf_drop_prefix(out, n, i) != n - take || !check(actual, expected, prior)) return 5;
            for (size_t k = 0; k < take; k++) ref[k] = bytes[base + k];
            if (wordbuf_widen(bytes + base, take, out, n) != take || !check(actual, expected, prior)) return 6;
            while (pos < take && src[pos] != stop) {
                ref[pos] = src[pos];
                pos++;
            }
            if (wordbuf_copy_until(src, take, out, n, stop) != pos || !check(actual, expected, prior)) return 7;
            for (size_t k = 0; k < n; k++) ref[k] = prior[lo + n - k - 1];
            if (wordbuf_reverse(out, n) != n || !check(actual, expected, prior)) return 8;
            for (size_t k = 0; k < SPACE; k++) {
                if (input[k] != word(k) || bytes[k] != (uint8_t)(k * 137 + 33)) return 9;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
