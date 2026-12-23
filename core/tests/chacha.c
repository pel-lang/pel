#include "chacha.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

enum { OK, SHAPE, SPACE, LONG, FORGED };
enum { ROOM = 1 << 16 };

uint64_t chacha20(uint8_t *, uint64_t, const uint8_t *, uint64_t, uint64_t, const uint8_t *, uint64_t);
uint64_t chacha_seal(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t,
                     const uint8_t *, uint64_t);
uint64_t chacha_open(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t,
                     const uint8_t *, uint64_t);
uint64_t poly1305(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);

static uint64_t seed = 88172645463325252u;
static uint8_t *areas[4];

static uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (seed >> 11) % n;
}

static uint8_t *place(int area, size_t n, int low) {
    return low ? areas[area] : areas[area] + ROOM - n;
}

static void fail(const char *what, size_t n) {
    printf("%s, %zu\n", what, n);
    exit(1);
}

static size_t unhex(int area, const char *s, uint8_t **out) {
    size_t n = strlen(s) / 2;
    *out = place(area, n, 0);
    for (size_t i = 0; i < n; i++) {
        unsigned x;
        sscanf(s + 2 * i, "%2x", &x);
        (*out)[i] = (uint8_t)x;
    }
    return n;
}

static uint32_t turn(uint32_t x, int n) { return x << n | x >> (32 - n); }

static void quarter(uint32_t *x, int a, int b, int c, int d) {
    x[a] += x[b], x[d] = turn(x[d] ^ x[a], 16);
    x[c] += x[d], x[b] = turn(x[b] ^ x[c], 12);
    x[a] += x[b], x[d] = turn(x[d] ^ x[a], 8);
    x[c] += x[d], x[b] = turn(x[b] ^ x[c], 7);
}

static void model_stream(uint8_t *out, const uint8_t *secret, uint32_t count, const uint8_t *text, size_t n) {
    uint32_t s[16] = {0x61707865, 0x3320646e, 0x79622d32, 0x6b206574}, x[16];
    memcpy(s + 4, secret, 32);
    memcpy(s + 13, secret + 32, 12);
    for (size_t at = 0; at < n; at += 64, count++) {
        s[12] = count;
        memcpy(x, s, 64);
        for (int i = 0; i < 10; i++) {
            for (int k = 0; k < 4; k++) quarter(x, k, 4 + k, 8 + k, 12 + k);
            for (int k = 0; k < 4; k++) quarter(x, k, 4 + (k + 1) % 4, 8 + (k + 2) % 4, 12 + (k + 3) % 4);
        }
        for (int i = 0; i < 16; i++) x[i] += s[i];
        for (size_t i = 0; i < 64 && at + i < n; i++) out[at + i] = text[at + i] ^ ((uint8_t *)x)[i];
    }
}

static void model_add(uint32_t *h, const uint8_t *s, size_t n, int end) {
    uint32_t c = 0;
    for (size_t i = 0; i < 17; i++) {
        c += h[i] + (i < n ? s[i] : i == n && end ? 1 : 0);
        h[i] = c & 255, c >>= 8;
    }
}

static void model_times(uint32_t *h, const uint8_t *r) {
    uint32_t x[17] = {0}, c = 0;
    for (int i = 0; i < 17; i++)
        for (int j = 0; j < 17; j++) {
            uint32_t v = h[j] * (j <= i ? (i - j < 16 ? r[i - j] : 0) : 320u * (i + 17 - j < 16 ? r[i + 17 - j] : 0));
            x[i] += v;
        }
    for (int k = 0; k < 2; k++) {
        for (int i = 0; i < 16; i++) c += x[i], x[i] = c & 255, c >>= 8;
        c += x[16], x[16] = c & 3, c = 5 * (c >> 2);
    }
    x[0] += c;
    memcpy(h, x, sizeof x);
}

static void model_end(uint8_t *tag, uint32_t *h, const uint8_t *key) {
    uint32_t c = 0, g[17];
    for (int i = 0; i < 16; i++) c += h[i], h[i] = c & 255, c >>= 8;
    h[16] += c;
    memcpy(g, h, sizeof g);
    c = 5;
    for (int i = 0; i < 17; i++) c += g[i], g[i] = c & 255, c >>= 8;
    if (g[16] >= 4) memcpy(h, g, sizeof g);
    c = 0;
    for (int i = 0; i < 16; i++) c += h[i] + key[16 + i], tag[i] = (uint8_t)c, c >>= 8;
}

static void clamp(uint8_t *r, const uint8_t *key) {
    memcpy(r, key, 16);
    for (int i = 3; i < 16; i += 4) r[i] &= 15;
    for (int i = 4; i < 16; i += 4) r[i] &= 252;
}

static void model_run(uint32_t *h, const uint8_t *r, const uint8_t *s, size_t n, int fill) {
    static const uint8_t none[16];
    for (size_t at = 0; at < n; at += 16) {
        size_t size = n - at < 16 ? n - at : 16;
        model_add(h, s + at, size, !fill || size == 16);
        if (fill && size < 16) model_add(h, none, 16, 1);
        model_times(h, r);
    }
}

static void model_tag(uint8_t *tag, const uint8_t *key, const uint8_t *s, size_t n) {
    uint32_t h[17] = {0};
    uint8_t r[16];
    clamp(r, key);
    model_run(h, r, s, n, 0);
    model_end(tag, h, key);
}

static void model_seal(uint8_t *out, const uint8_t *secret, const uint8_t *extra, size_t m,
                       const uint8_t *text, size_t n) {
    uint8_t key[64] = {0}, r[16];
    uint32_t h[17] = {0};
    uint64_t sizes[2] = {m, n};
    model_stream(key, secret, 0, key, 64);
    model_stream(out, secret, 1, text, n);
    clamp(r, key);
    model_run(h, r, extra, m, 1);
    model_run(h, r, out, n, 1);
    model_run(h, r, (uint8_t *)sizes, 16, 1);
    model_end(out + n, h, key);
}

static int blank(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++)
        if (p[i] != 0xa5) return 0;
    return 1;
}

static void vectors(void) {
    uint8_t *a, *b, *c, *d, want[1024];
    for (size_t i = 0; i < sizeof streams / sizeof *streams; i++) {
        size_t n = unhex(0, streams[i].out, &a);
        memcpy(want, a, n);
        unhex(1, streams[i].secret, &b);
        if (unhex(2, streams[i].text, &c) != n) fail("stream vector size", i);
        memset(a, 0xa5, n);
        if (chacha20(a, n, b, 44, streams[i].count, c, n) != OK || memcmp(a, want, n)) fail("stream vector", i);
    }
    for (size_t i = 0; i < sizeof marks / sizeof *marks; i++) {
        unhex(0, marks[i].tag, &a);
        memcpy(want, a, 16);
        unhex(1, marks[i].key, &b);
        size_t n = unhex(2, marks[i].text, &c);
        memset(a, 0xa5, 16);
        if (poly1305(a, 16, b, 32, c, n) != OK || memcmp(a, want, 16)) fail("tag vector", i);
    }
    for (size_t i = 0; i < sizeof seals / sizeof *seals; i++) {
        size_t n = unhex(0, seals[i].out, &a);
        memcpy(want, a, n);
        unhex(1, seals[i].secret, &b);
        size_t m = unhex(2, seals[i].extra, &c);
        if (unhex(3, seals[i].text, &d) != n - 16) fail("seal vector size", i);
        if (chacha_seal(a, n, b, 44, c, m, d, n - 16) != OK || memcmp(a, want, n)) fail("seal vector", i);
        uint8_t *back = place(3, n, 1) + 2048;
        if (chacha_open(back, n - 16, b, 44, c, m, a, n) != OK || memcmp(back, d, n - 16)) fail("open vector", i);
    }
}

static void round_trip(size_t n, size_t m, int low) {
    uint8_t *out = place(0, n + 16, low), *secret = place(1, 44, low), *extra = place(2, m, low);
    uint8_t *text = place(3, n, low), want[2048], tag[16];
    int plain = draw(8) == 0;
    for (int i = 0; i < 44; i++) secret[i] = plain ? 255 : (uint8_t)draw(256);
    for (size_t i = 0; i < m; i++) extra[i] = plain ? 255 : (uint8_t)draw(256);
    for (size_t i = 0; i < n; i++) text[i] = plain ? 255 : (uint8_t)draw(256);
    memset(out, 0xa5, n + 16);
    model_seal(want, secret, extra, m, text, n);
    if (chacha_seal(out, n + 16, secret, 44, extra, m, text, n) != OK || memcmp(out, want, n + 16)) fail("seal", n);
    memcpy(want, text, n);
    memcpy(text, out, n);
    text = place(3, n + 16, low);
    memcpy(text, out, n + 16);
    out = place(0, n, low);
    memset(out, 0xa5, n);
    if (chacha_open(out, n, secret, 44, extra, m, text, n + 16) != OK || memcmp(out, want, n)) fail("open", n);
    memset(out, 0xa5, n);
    for (int k = 0; k < 4; k++) {
        size_t bit = draw(8 * (n + 16 + m + 44));
        size_t at = bit / 8;
        uint8_t *p = at < n + 16 ? text + at : at < n + 16 + m ? extra + (at - n - 16) : secret + (at - n - 16 - m);
        *p ^= (uint8_t)(1 << bit % 8);
        if (chacha_open(out, n, secret, 44, extra, m, text, n + 16) != FORGED) fail("accepted a change", n);
        if (!blank(out, n)) fail("wrote after a change", n);
        *p ^= (uint8_t)(1 << bit % 8);
    }
    if (n && chacha_open(out, n - 1, secret, 44, extra, m, text, n + 16) != SPACE) fail("open without room", n);
    if (chacha_open(out, n, secret, 44, extra, m, text, draw(16)) != SHAPE) fail("open without a tag", n);
    if (chacha_open(out, n, secret, draw(44), extra, m, text, n + 16) != SHAPE) fail("open with a short key", n);
    if (!blank(out, n)) fail("wrote after an error", n);
    text = place(3, n, low);
    out = place(0, n + 15, low);
    memset(out, 0xa5, n + 15);
    if (chacha_seal(out, n + draw(16), secret, 44, extra, m, text, n) != SPACE) fail("seal without room", n);
    if (chacha_seal(out, n + 15, secret, 45 + draw(9), extra, m, text, n) != SHAPE) fail("seal with a long key", n);
    if (!blank(out, n + 15)) fail("wrote after an error", n);
    out = place(0, n, low);
    uint64_t count = draw(3) ? draw(1ull << 32) : (1ull << 32) - (n + 63) / 64 - draw(2);
    int fits = count < 1ull << 32 && count + (n + 63) / 64 <= 1ull << 32;
    model_stream(want, secret, (uint32_t)count, text, n);
    if (chacha20(out, n, secret, 44, count, text, n) != (fits ? OK : LONG)) fail("stream answer", n);
    if (fits ? memcmp(out, want, n) != 0 : !blank(out, n)) fail("stream", n);
    out = place(0, 16, low);
    memset(out, 0xa5, 16);
    model_tag(tag, secret, text, n);
    if (poly1305(out, 15, secret, 32, text, n) != SPACE) fail("tag without room", n);
    if (poly1305(out, 16, secret, 31, text, n) != SHAPE || !blank(out, 16)) fail("tag with a short key", n);
    if (poly1305(out, 16, secret, 32, text, n) != OK || memcmp(out, tag, 16)) fail("tag", n);
}

int main(void) {
    size_t page = (size_t)getpagesize();
    for (int i = 0; i < 4; i++) {
        uint8_t *p = mmap(0, ROOM + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if (p == MAP_FAILED || mprotect(p + page, ROOM, PROT_READ | PROT_WRITE)) return 2;
        areas[i] = p + page;
    }
    vectors();
    for (size_t n = 0; n < 700; n++) round_trip(n, n % 67, n & 1);
    for (int i = 0; i < 6000; i++) round_trip(draw(draw(2) ? 300 : 1200), draw(100), (int)draw(2));
    uint64_t most = 274877906880;
    if (chacha_seal(areas[0], ~0ull, areas[1], 44, areas[2], 0, areas[3], most + 1) != LONG) fail("long seal", 0);
    if (chacha_open(areas[0], ~0ull, areas[1], 44, areas[2], 0, areas[3], most + 17) != LONG) fail("long open", 0);
    if (chacha20(areas[0], ~0ull, areas[1], 44, 1, areas[3], most + 1) != LONG) fail("long stream", 0);
    return 0;
}
