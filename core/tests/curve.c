#include "curve.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

enum { OK, SHAPE, SPACE, ZERO };

uint64_t x25519(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);

typedef uint64_t Number[16];

static uint64_t seed = 88172645463325252u;
static size_t page;
static uint8_t *areas[3];

static uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (seed >> 11) % n;
}

static void fail(const char *what, size_t n) {
    printf("%s, %zu\n", what, n);
    exit(1);
}

static uint8_t *place(int area, size_t n, int low) { return areas[area] + (low ? 0 : page - n); }

static void unhex(uint8_t *out, const char *s) {
    for (int i = 0; i < 32; i++) {
        unsigned x;
        sscanf(s + 2 * i, "%2x", &x);
        out[i] = (uint8_t)x;
    }
}

static void settle(Number a) {
    for (int k = 0; k < 3; k++) {
        uint64_t c = 0;
        for (int i = 0; i < 16; i++) c += a[i], a[i] = c & 65535, c >>= 16;
        a[0] += 38 * c;
    }
}

static void times(Number out, const Number a, const Number b) {
    uint64_t t[32] = {0};
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) t[i + j] += a[i] * b[j];
    for (int i = 0; i < 16; i++) out[i] = t[i] + 38 * t[i + 16];
    settle(out);
}

static void plus(Number out, const Number a, const Number b) {
    for (int i = 0; i < 16; i++) out[i] = a[i] + b[i];
    settle(out);
}

static void minus(Number out, const Number a, const Number b) {
    for (int i = 0; i < 16; i++) out[i] = a[i] + 4 * (i ? 65535 : 65498) - b[i];
    settle(out);
}

static void model(uint8_t *out, const uint8_t *secret, const uint8_t *point) {
    Number u, a = {1}, b = {0}, c, d = {1}, e, f, g, h, k = {56129, 1}, r = {1};
    for (int i = 0; i < 16; i++) u[i] = point[2 * i] | (uint64_t)point[2 * i + 1] << 8;
    u[15] &= 32767;
    memcpy(c, u, sizeof u);
    for (int n = 254; n >= 0; n--) {
        int bit = n == 254 ? 1 : n < 3 ? 0 : secret[n / 8] >> n % 8 & 1;
        for (int i = 0; i < 16 && bit; i++) {
            uint64_t t = a[i];
            a[i] = c[i], c[i] = t, t = b[i], b[i] = d[i], d[i] = t;
        }
        plus(e, a, b), minus(f, a, b), plus(g, c, d), minus(h, c, d);
        times(h, h, e), times(g, g, f), times(e, e, e), times(f, f, f);
        plus(c, h, g), times(c, c, c), minus(d, h, g), times(d, d, d), times(d, d, u);
        times(a, e, f), minus(f, e, f), times(b, f, k), plus(b, b, e), times(b, b, f);
        for (int i = 0; i < 16 && bit; i++) {
            uint64_t t = a[i];
            a[i] = c[i], c[i] = t, t = b[i], b[i] = d[i], d[i] = t;
        }
    }
    for (int n = 254; n >= 0; n--) {
        times(r, r, r);
        if (n != 2 && n != 4) times(r, r, b);
    }
    times(r, r, a);
    for (int t = 0; t < 3; t++) {
        uint64_t x[16], c0 = 19;
        for (int i = 0; i < 16; i++) c0 += r[i], x[i] = c0 & 65535, c0 >>= 16;
        if (x[15] >> 15 || c0) memcpy(r, x, sizeof x), r[15] &= 32767;
    }
    for (int i = 0; i < 32; i++) out[i] = (uint8_t)(r[i / 2] >> 8 * (i % 2));
}

static void compare(const uint8_t *secret, const uint8_t *point, int low, size_t n) {
    static const uint8_t zero[32];
    uint8_t want[32], *out = place(0, 32, low), *a = place(1, 32, low), *b = place(2, 32, low);
    model(want, secret, point);
    memcpy(a, secret, 32), memcpy(b, point, 32), memset(out, 0xa5, 32);
    uint64_t answer = x25519(out, 32, a, 32, b, 32);
    if (memcmp(out, want, 32)) fail("shared secret", n);
    if (answer != (memcmp(want, zero, 32) ? OK : ZERO)) fail("answer", n);
    if (memcmp(a, secret, 32) || memcmp(b, point, 32)) fail("changed an input", n);
}

static void sizes(void) {
    memset(areas[1], 7, page), memset(areas[2], 7, page);
    for (size_t n = 0; n < 40; n++)
        for (int k = 0; k < 3; k++) {
            uint8_t *out = place(0, k == 0 ? n : 32, 0);
            size_t room = k == 0 ? n : 32;
            memset(out, 0xa5, room);
            uint64_t answer = x25519(out, room, place(1, k == 1 ? n : 32, 0), k == 1 ? n : 32,
                                     place(2, k == 2 ? n : 32, 0), k == 2 ? n : 32);
            uint64_t want = k == 0 ? (n < 32 ? SPACE : OK) : n == 32 ? OK : SHAPE;
            if (answer != want) fail("answer for a size", n);
            for (size_t i = want == OK ? 32 : 0; i < room; i++)
                if (out[i] != 0xa5) fail("wrote outside the result", n);
        }
}

static void iterate(long n) {
    static const struct {
        long at;
        const char *text;
    } known[] = {{1, "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"},
                 {1000, "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"},
                 {1000000, "7c3911e0ab2586fd864497297e575e6f3bc601c0883c30df5f4dd2d24f665424"}};
    uint8_t k[32] = {9}, u[32] = {9}, r[32], want[32];
    for (long i = 1; i <= n; i++) {
        x25519(r, 32, k, 32, u, 32);
        memcpy(u, k, 32), memcpy(k, r, 32);
        for (size_t j = 0; j < 3; j++)
            if (known[j].at == i) {
                unhex(want, known[j].text);
                if (memcmp(k, want, 32)) fail("iterated", (size_t)i);
            }
    }
}

int main(int argc, char **argv) {
    page = (size_t)getpagesize();
    for (int i = 0; i < 3; i++) {
        uint8_t *p = mmap(0, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if (p == MAP_FAILED || mprotect(p + page, page, PROT_READ | PROT_WRITE)) return 2;
        areas[i] = p + page;
        memset(areas[i], 7, page);
    }
    uint8_t secret[32], point[32], want[32], out[32];
    for (size_t i = 0; i < sizeof curves / sizeof *curves; i++) {
        unhex(secret, curves[i].secret), unhex(point, curves[i].point), unhex(want, curves[i].out);
        x25519(out, 32, secret, 32, point, 32);
        if (memcmp(out, want, 32)) fail("vector", i);
        compare(secret, point, 0, i);
    }
    sizes();
    iterate(argc > 1 ? atol(argv[1]) : 1000);
    for (size_t n = 0; n < 1500; n++) {
        for (int i = 0; i < 32; i++) secret[i] = (uint8_t)draw(256), point[i] = (uint8_t)draw(256);
        if (n % 5 == 0) memset(point, 255, 32), point[0] = (uint8_t)draw(256), point[31] = draw(2) ? 127 : 255;
        if (n % 5 == 1) memset(point, 0, 32), point[draw(32)] = (uint8_t)draw(256);
        if (n % 7 == 0) memset(secret, draw(2) ? 255 : 0, 32);
        compare(secret, point, (int)(n & 1), n);
    }
    return 0;
}
