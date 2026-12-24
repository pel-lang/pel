#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "beyond.h"

enum { OK, SIZE, FIELD, TABLE };
enum { ROOM = 1 << 23 };

uint64_t ntt_prepare(uint64_t *, uint64_t, uint64_t);
uint64_t ntt_forward(uint32_t *, uint64_t, const uint64_t *, uint64_t, uint64_t);
uint64_t ntt_inverse(uint32_t *, uint64_t, const uint64_t *, uint64_t, uint64_t);
uint64_t ntt_convolve(uint32_t *, uint64_t, uint32_t *, uint64_t, const uint64_t *, uint64_t,
                      uint64_t);

static const uint64_t primes[] = {998244353, 469762049}, tops[] = {1 << 23, 1 << 26};
static uint64_t seed = 88172645463325252u;
static uint8_t *areas[3];

static uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed % n;
}

static uint8_t *edge(void) {
    size_t page = (size_t)getpagesize();
    uint8_t *p = mmap(0, ROOM + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, ROOM, PROT_READ | PROT_WRITE)) exit(2);
    return p + page;
}

static void *place(int area, size_t bytes) {
    if (bytes > ROOM) exit(3);
    return draw(2) ? areas[area] : areas[area] + ROOM - bytes;
}

static uint64_t power(uint64_t x, uint64_t n, uint64_t p) {
    uint64_t r = 1;
    for (; n; n >>= 1, x = x * x % p)
        if (n & 1) r = r * x % p;
    return r;
}

static size_t reversed(size_t i, size_t n) {
    size_t r = 0;
    for (size_t m = 1; m < n; m *= 2, i /= 2) r = 2 * r + i % 2;
    return r;
}

static void fail(const char *what, size_t n, int field) {
    printf("%s: size %zu, field %d\n", what, n, field);
    exit(1);
}

static void fill(uint32_t *a, size_t n) {
    uint64_t kind = draw(4);
    for (size_t i = 0; i < n; i++)
        a[i] = kind == 0 ? UINT32_MAX : kind == 1 ? (uint32_t)draw(2) : (uint32_t)draw(1ull << 32);
}

static void slow(uint32_t *out, const uint32_t *a, size_t n, uint64_t p) {
    uint64_t w = power(3, (p - 1) / n, p);
    for (size_t i = 0; i < n; i++) {
        uint64_t x = power(w, reversed(i, n), p), sum = 0;
        for (size_t j = n; j--;) sum = (sum * x + a[j]) % p;
        out[i] = (uint32_t)sum;
    }
}

static void quick(uint32_t *a, size_t n, uint64_t p) {
    for (size_t h = n / 2; h; h /= 2) {
        uint64_t w = power(3, (p - 1) / (2 * h), p);
        for (size_t s = 0; s < n; s += 2 * h) {
            uint64_t x = 1;
            for (size_t j = s; j < s + h; j++, x = x * w % p) {
                uint64_t u = a[j] % p, v = a[j + h] % p;
                a[j] = (uint32_t)((u + v) % p);
                a[j + h] = (uint32_t)((u + p - v) % p * x % p);
            }
        }
    }
    if (n == 1) a[0] = (uint32_t)(a[0] % p);
}

static void check(size_t n, size_t m, int field, int direct) {
    uint64_t p = primes[field];
    uint64_t *t = place(1, m * 8);
    if (ntt_prepare(t, m, (uint64_t)field) != OK) fail("table refused", m, field);
    uint32_t *a = place(0, n * 4), *b = place(2, n * 4);
    uint32_t *x = malloc(n * 4), *y = malloc(n * 4), *z = malloc(n * 4);
    fill(a, n);
    memcpy(x, a, n * 4);
    memcpy(y, a, n * 4);
    quick(y, n, p);
    if (direct) {
        slow(z, x, n, p);
        if (memcmp(y, z, n * 4)) fail("the test itself is wrong", n, field);
    }
    if (ntt_forward(a, n, t, m, (uint64_t)field) != OK) fail("refused", n, field);
    if (memcmp(a, y, n * 4)) fail("wrong transform", n, field);
    if (ntt_inverse(a, n, t, m, (uint64_t)field) != OK) fail("inverse refused", n, field);
    for (size_t i = 0; i < n; i++)
        if (a[i] != x[i] % p) fail("wrong inverse", n, field);
    memcpy(a, x, n * 4);
    ntt_inverse(a, n, t, m, (uint64_t)field);
    for (size_t i = 0; i < n; i++)
        if (a[i] >= p) fail("inverse too large", n, field);
    quick(a, n, p);
    for (size_t i = 0; i < n; i++)
        if (a[i] != x[i] % p) fail("wrong inverse of any input", n, field);
    memcpy(a, x, n * 4);
    fill(b, n);
    memcpy(y, b, n * 4);
    if (direct) {
        for (size_t k = 0; k < n; k++) {
            uint64_t sum = 0;
            for (size_t i = 0; i < n; i++) sum = (sum + x[i] % p * (y[(k + n - i) % n] % p)) % p;
            z[k] = (uint32_t)sum;
        }
    } else {
        quick(x, n, p);
        quick(y, n, p);
        for (size_t i = 0; i < n; i++) z[i] = (uint32_t)((uint64_t)x[i] * y[i] % p);
        ntt_inverse(z, n, t, m, (uint64_t)field);
    }
    if (ntt_convolve(a, n, b, n, t, m, (uint64_t)field) != OK) fail("convolution refused", n, field);
    if (memcmp(a, z, n * 4)) fail("wrong convolution", n, field);
    free(x), free(y), free(z);
}

static void refuse(size_t n, size_t m, uint64_t field, uint64_t want) {
    uint32_t *a = place(0, 64), *b = place(2, 64), old[16], other[16];
    uint64_t *t = place(1, 64);
    fill(a, 16);
    fill(b, 16);
    memcpy(old, a, 64);
    memcpy(other, b, 64);
    if (beyond(n, sizeof *a)) {
        if (!STOPS(ntt_forward(a, n, t, m, field)) || !STOPS(ntt_inverse(a, n, t, m, field)) ||
            !STOPS(ntt_convolve(a, n, b, n, t, m, field)))
            fail("no stop", n, (int)field);
        return;
    }
    if (ntt_forward(a, n, t, m, field) != want || ntt_inverse(a, n, t, m, field) != want ||
        ntt_convolve(a, n, b, n, t, m, field) != want || memcmp(old, a, 64) || memcmp(other, b, 64))
        fail("wrong refusal", n, (int)field);
}

int main(int argc, char **argv) {
    size_t top = argc > 1 ? strtoull(argv[1], 0, 10) : 1 << 16;
    for (int k = 0; k < 3; k++) areas[k] = edge();
    for (int field = 0; field < 2; field++) {
        for (int round = 0; round < 40; round++)
            for (size_t n = 1; n <= 64; n *= 2)
                for (size_t m = n > 1 ? n / 2 : 1; m <= 128; m *= 2) check(n, m, field, 1);
        for (size_t n = 128; n <= 1024; n *= 2) check(n, n / 2, field, 1);
        for (size_t n = 1024; n <= top; n *= 2) check(n, n / 2, field, 0);
        refuse(0, 8, (uint64_t)field, SIZE);
        for (size_t n = 3; n < 16; n++)
            if (n & (n - 1)) refuse(n, 8, (uint64_t)field, SIZE);
        refuse(2 * tops[field], 8, (uint64_t)field, SIZE);
        refuse(~0ull, 8, (uint64_t)field, SIZE);
        refuse(1ull << 63, 8, (uint64_t)field, SIZE);
        refuse(8, 3, (uint64_t)field, TABLE);
        refuse(1, 0, (uint64_t)field, TABLE);
        uint64_t *t = place(1, 64);
        for (size_t m = 0; m < 9; m++)
            if (!m || m & (m - 1))
                if (ntt_prepare(t, m, (uint64_t)field) != SIZE) fail("table accepted", m, field);
        if (ntt_prepare(t, tops[field], (uint64_t)field) != SIZE) fail("large table accepted", 0, field);
    }
    uint64_t *t = place(1, 64);
    uint32_t *a = place(0, 64), *b = place(2, 64), old[16], other[16];
    ntt_prepare(t, 8, 0);
    memcpy(old, a, 64);
    memcpy(other, b, 64);
    if (ntt_convolve(a, 8, b, 4, t, 8, 0) != SIZE || ntt_convolve(a, 4, b, 8, t, 8, 7) != SIZE ||
        memcmp(old, a, 64) || memcmp(other, b, 64))
        fail("different sizes accepted", 8, 0);
    refuse(8, 4, 2, FIELD);
    refuse(8, 4, ~0ull, FIELD);
    if (ntt_prepare((uint64_t *)areas[1], 4, 2) != FIELD) fail("field accepted", 4, 2);
    puts("ok");
    return 0;
}
