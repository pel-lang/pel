#include "paired.h"

enum { SPACE = 288 };

static uint64_t word(size_t i) {
    return UINT64_MAX - UINT64_C(0x98b914e320e99bc3) * i;
}

static uint8_t byte(size_t i) {
    return (uint8_t)(67 * i + 53);
}

static int same(const uint8_t *a, const uint8_t *b, const uint64_t *x, const uint64_t *y) {
    for (size_t i = 0; i < SPACE; i++) {
        if (a[i] != b[i] || x[i] != y[i]) return 0;
    }
    return 1;
}

static void exchange(uint64_t *a, uint64_t *b) {
    uint64_t v = *a;
    *a = *b;
    *b = v;
}

static int pel_main(void) {
    uint8_t src[SPACE], out[SPACE], expected[SPACE];
    uint64_t values[SPACE], words[SPACE];
    for (size_t i = 0; i < SPACE; i++) src[i] = byte(i);
    for (size_t n = 0; n <= 128; n++) {
        for (size_t m = 0; m <= 128; m++) {
            for (size_t j = 0; j < SPACE; j++) {
                expected[j] = out[j] = byte(j + n + 23);
                words[j] = values[j] = word(j + m);
            }
            size_t lo = 1 + (m * 3 + n) % 16, hi = lo + n;
            size_t k = n < m ? n : m;
            size_t pos = (n + m) % 5;
            size_t i = pos == 0 ? SIZE_MAX : pos == 1 ? k : pos == 2 ? 0 : k - 1;
            size_t ok = i < k;
            uint64_t v = word(n + 3 * m);
            if (ok) {
                expected[lo + i] = 1;
                words[lo + i] = v;
            }
            if (paired_put(values + lo, n, out + lo, m, i, v) != ok) return 1;
            if (!same(out, expected, values, words)) return 2;
            if (ok) {
                expected[lo + i] = 0;
                words[lo + i] = 0;
            }
            if (paired_erase(values + lo, n, out + lo, m, i) != ok) return 3;
            if (!same(out, expected, values, words)) return 4;
            if (k) {
                size_t a = m % n, b = n % m;
                exchange(words + lo + a, words + hi + b);
                if (paired_swap_at(values + lo, n, values + hi, m, a, b) != 1) return 5;
                if (!same(out, expected, values, words)) return 6;
            }
            for (size_t j = 0; j < k; j++) exchange(words + lo + j, words + hi + j);
            if (paired_swap_all(values + lo, k, values + hi, k) != k) return 7;
            if (!same(out, expected, values, words)) return 8;
            for (size_t j = 0; j < k; j++) expected[lo + j] = expected[hi + j] = src[lo + j];
            if (paired_mirror(src + lo, k, out + lo, n, out + hi, m) != k) return 9;
            if (!same(out, expected, values, words)) return 10;
            for (size_t j = 0; j < m; j++) expected[hi + j] = src[lo + j];
            for (size_t j = 0; j < n; j++) expected[lo + j] = src[lo + m + j];
            if (paired_split(src + lo, n + m, out + hi, m, out + lo, n) != n + m) return 11;
            if (!same(out, expected, values, words)) return 12;
            for (size_t j = 0; j < k; j++) {
                expected[lo + j] = src[lo + 2 * j];
                expected[hi + j] = src[lo + 2 * j + 1];
            }
            if (paired_unzip(src + lo, 2 * k, out + lo, k, out + hi, k) != k) return 13;
            if (!same(out, expected, values, words)) return 14;
            for (size_t j = 0; j < k; j++) {
                expected[lo + j] = (uint8_t)words[lo + j];
                expected[hi + j] = (uint8_t)(words[lo + j] >> 8);
            }
            if (paired_byte_planes(values + lo, k, out + lo, k, out + hi, k) != k) return 15;
            if (!same(out, expected, values, words)) return 16;
            for (size_t j = 0; j < SPACE; j++) if (src[j] != byte(j)) return 17;
        }
    }
    return 0;
}

#include "pel_main.h"
