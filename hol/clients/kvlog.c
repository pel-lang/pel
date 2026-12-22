#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bytemap.h"
#include "kvlog.h"

static size_t counts[5], cause[4];
static uint8_t stream[16384], observed[16384], expected[16384];
static size_t nchecks;

static size_t oracle(uint8_t *t, size_t n, const uint8_t *s, size_t len) {
    if (!len) return 0;
    if (s[0] > 1) return 2;
    if (len < 3) return 1;
    if (!s[0] && s[2]) return 2;
    const size_t k = s[1], v = s[2], size = 3 + k + v;
    if (len < size) return 1;
    size_t status = s[0] ? bytemap_map_put(t, n, s+3, k, s+3+k, v)
                         : bytemap_map_delete(t, n, s+3, k);
    if (status > 3) abort();
    cause[status]++;
    return status ? 3 : size + 1;
}

static void check(size_t cap, size_t n, int corrupt) {
    uint8_t copy[16384];
    memcpy(copy, stream, sizeof(copy));
    memset(observed, 0xa5, sizeof(observed));
    memset(observed+1, 0, cap);
    if (corrupt) observed[1] = observed[2] = 255;
    memcpy(expected, observed, sizeof(expected));
    size_t offset = 0, outcome;
    for (;;) {
        outcome = oracle(expected+1, cap, stream+offset, n-offset);
        if (outcome < 4) break;
        offset += outcome - 1;
        ++counts[4];
    }
    const size_t got = kvlog_recover(observed+1, cap, stream, n);
    if (got != 4 * offset + outcome || memcmp(observed, expected, sizeof(observed)) ||
        memcmp(copy, stream, sizeof(copy))) {
        fprintf(stderr, "case %zu cap %zu offset %zu size %zu expected %zu got %zu\n",
            nchecks, cap, offset, n, 4 * offset + outcome, got);
        exit(1);
    }
    counts[outcome]++;
    ++nchecks;
}

static size_t add(size_t n, size_t op, size_t k, size_t v, size_t salt) {
    if (n+3+k+v > sizeof(stream)) abort();
    stream[n++] = (uint8_t)op;
    stream[n++] = (uint8_t)k;
    stream[n++] = (uint8_t)v;
    for (size_t i = 0; i < k; ++i) stream[n++] = (uint8_t)(salt + 61*i);
    for (size_t i = 0; i < v; ++i) stream[n++] = (uint8_t)(i ^ salt);
    return n;
}

int main(void) {
    const size_t capacities[] = {4096, 8192, 12299};
    for (size_t c = 0; c < sizeof(capacities) / sizeof(capacities[0]); ++c) {
        size_t cap = capacities[c];
        for (size_t seed = 0; seed < 32; ++seed) {
            size_t n = add(0, 1, 0, 0, 0);
            n = add(n, 1, 3, 2, seed);
            n = add(n, 1, 3, seed, seed);
            n = add(n, 0, 3, 0, seed);
            n = add(n, 1, 255, 255, seed);
            n = add(n, 0, 0, 0, 0);
            n = add(n, 1, 0, 7, seed);
            for (size_t j = 0; j <= n; ++j) check(cap, j, 0);
            check(cap, add(n, 0, 3, 0, 1), 0);
            check(cap, add(n, 0, 0, 1, 1), 0);
            check(cap, add(n, 2, 3, 0, seed), 0);
            check(cap, n, 1);
        }
        size_t n = 0;
        for (size_t i = 0; i < 56; ++i) {
            n = add(n, 1, 1, 255, i);
            check(cap, n, 0);
        }
    }
    for (size_t op = 0; op < 256; ++op) {
        size_t n = add(0, op, 1, 1, op);
        for (size_t j = 1; j <= n; ++j) check(4096, j, 0);
    }
    for (size_t i = 0; i < 5; ++i) if (!counts[i]) return 2;
    for (size_t i = 0; i < 4; ++i) if (!cause[i]) return 3;
    printf("%zu checks end %zu incomplete %zu malformed %zu rejected %zu applied %zu missing %zu full %zu corrupt %zu\n",
        nchecks, counts[0], counts[1], counts[2], counts[3], counts[4], cause[1], cause[2], cause[3]);
    return 0;
}
