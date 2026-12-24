#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "beyond.h"

enum { OK, SIZE, FIELD, TABLE, LITTLE };
enum { ROOM = 1 << 23 };

uint64_t ntt_prepare(uint64_t *, uint64_t, uint64_t);
uint64_t integer_multiply(uint32_t *, uint64_t, uint64_t, uint32_t *, uint64_t, const uint64_t *,
                          uint64_t);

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

static void fill(uint32_t *a, size_t n) {
    uint64_t kind = draw(4);
    for (size_t i = 0; i < n; i++)
        a[i] = kind == 0 ? UINT32_MAX : kind == 1 ? (uint32_t)draw(2) : (uint32_t)draw(1ull << 32);
}

static uint64_t rest(const uint32_t *a, size_t n, uint64_t m) {
    uint64_t r = 0;
    while (n--) r = (uint64_t)((((unsigned __int128)r << 32) + a[n]) % m);
    return r;
}

static void school(uint32_t *out, const uint32_t *x, size_t n, const uint32_t *y, size_t m) {
    memset(out, 0, (n + m) * 4);
    for (size_t j = 0; j < m; j++) {
        uint64_t carry = 0;
        for (size_t i = 0; i < n; i++, carry >>= 32) {
            carry += out[i + j] + (uint64_t)x[i] * y[j];
            out[i + j] = (uint32_t)carry;
        }
        out[n + j] = (uint32_t)carry;
    }
}

static const uint64_t *prepared(size_t m) {
    static size_t last;
    static uint64_t *t;
    if (m != last) {
        t = place(2, 2 * m * 8);
        if (ntt_prepare(t, m, 0) != OK || ntt_prepare(t + m, m, 1) != OK) exit(4);
        last = m;
    }
    return t;
}

static void check(size_t x, size_t y, int exact) {
    static const uint64_t marks[] = {(1ull << 61) - 1, 18446744073709551557ull, 1000000007};
    size_t total = x + y, n = 1;
    while (n < 2 * total) n *= 2;
    size_t m = (n > 1 ? n / 2 : 1) << (x < 200 ? draw(2) : 0);
    const uint64_t *t = prepared(m);
    uint32_t *a = place(0, total * 4), *room = place(1, 3 * n * 4);
    fill(a, x);
    fill(a + x, y);
    uint32_t *want = malloc(total * 4 + 4);
    uint64_t left[3];
    if (exact) school(want, a, x, a + x, y);
    for (int k = 0; k < 3; k++)
        left[k] = (uint64_t)((unsigned __int128)rest(a, x, marks[k]) * rest(a + x, y, marks[k]) % marks[k]);
    uint64_t code = integer_multiply(a, total, x, room, 3 * n, t, 2 * m);
    int bad = code != OK || (exact && memcmp(a, want, total * 4));
    for (int k = 0; k < 3; k++) bad |= rest(a, total, marks[k]) != left[k];
    if (bad) {
        printf("wrong product of %zu and %zu words, code %zu\n", x, y, (size_t)code);
        exit(1);
    }
    free(want);
}

static void refuse(size_t total, size_t cut, size_t room, size_t table, uint64_t want) {
    const uint64_t *t = prepared(256);
    uint32_t *a = (uint32_t *)areas[0], old[128];
    fill(a, 128);
    memcpy(old, a, sizeof old);
    if (beyond(total, sizeof *a)) {
        if (STOPS(integer_multiply(a, total, cut, (uint32_t *)areas[1], room, t, table))) return;
        printf("no stop: size %zu\n", total);
        exit(1);
    }
    uint64_t code = integer_multiply(a, total, cut, (uint32_t *)areas[1], room, t, table);
    if (code != want || memcmp(a, old, sizeof old)) {
        printf("refusal: %zu words, cut %zu, room %zu, table %zu: %zu\n", total, cut, room, table, (size_t)code);
        exit(1);
    }
}

int main(void) {
    for (int k = 0; k < 3; k++) areas[k] = edge();
    for (size_t x = 0; x < 70; x++)
        for (size_t y = 0; y < 70; y++) check(x, y, 1);
    for (size_t x = 94; x < 99; x++)
        for (size_t y = 60; y < 200; y++) check(x, y, 1), check(y, x, 1);
    for (int r = 0; r < 200; r++) check(draw(700), draw(700), 1);
    for (size_t n = 256; n <= 65536; n *= 4) {
        check(n, n, 0);
        check(n + draw(n), draw(n), 0);
    }
    refuse(100, 101, 768, 512, SIZE);
    refuse(~0ull, 5, 768, 512, SIZE);
    refuse(1 << 23, 5, 768, 512, SIZE);
    refuse(100, 50, 767, 512, LITTLE);
    refuse(100, 50, 768, 511, TABLE);
    refuse(100, 50, 768, 510, TABLE);
    refuse(100, 50, 768, 256, TABLE);
    refuse(100, 50, 768, 0, TABLE);
    puts("ok");
    return 0;
}
