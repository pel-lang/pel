#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint64_t above(uint64_t a, uint64_t b, uint64_t c);
uint64_t packed(uint64_t a, uint64_t c);
uint64_t without(uint64_t a, uint64_t c);
uint64_t step(int64_t x, int64_t y, uint64_t n);
uint64_t sign(int64_t x);
uint64_t joined(uint8_t *p, uint64_t size, int64_t x);

static uint64_t next(void) {
    static uint64_t x = 88172645463325252u;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

int main(void) {
    for (int i = 0; i < 1000000; i++) {
        uint64_t a = next() >> (i & 3 ? 0 : 63), b = i & 4 ? next() : ~a + (i >> 3 & 1);
        uint64_t c = next() >> 24, n = next() % 1000;
        int64_t x = (int64_t)next(), y = i & 8 ? (int64_t)next() : x + (i >> 4 & 1);
        uint8_t p[16], want[16];
        for (int k = 0; k < 16; k++) p[k] = want[k] = (uint8_t)(a >> (k & 7) * 4);
        want[0] = 0;
        want[1] = 80;
        uint64_t word, made = 0;
        memcpy(&word, p + 8, 8);
        made |= (uint64_t)(above(a, b, c >> 2) != (c >> 2) * 8 + (a + b < a));
        made |= (uint64_t)(packed(a, c) != c * 256 + (a >> 8 & 255)) << 1;
        made |= (uint64_t)(without(a, c) != (~a & c * 8)) << 2;
        made |= (uint64_t)(step(x, y, n) != (x < y ? 0 : n + 1)) << 3;
        made |= (uint64_t)(sign(x) != (uint64_t)(x < 0)) << 4;
        made |= (uint64_t)(joined(p, 16, x) != word || memcmp(p, want, 16)) << 5;
        if (made) {
            fprintf(stderr, "round %d: %llu\n", i, (unsigned long long)made);
            return 1;
        }
    }
    return 0;
}
