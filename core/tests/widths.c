#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MOST = 80, ROOM = 4 * MOST };

static _Alignas(16) uint8_t first[ROOM], second[ROOM], got[ROOM], want[ROOM];

#define TWO(unit) , const unit *, uint64_t
#define NONE
#define FACTOR , uint8_t
#define LEFT(n) , b, n
#define RIGHT , x

#define FORM(name, cell, unit, step, more, last, rest, by, value) \
    uint64_t name(cell *, uint64_t, const unit *, uint64_t more last); \
    static int name##_differs(int n, uint8_t x) { \
        const unit *s = (const unit *)first, *b = (const unit *)second; \
        cell *out = (cell *)want; \
        (void)b, (void)x; \
        memset(got, 9, ROOM), memset(want, 9, ROOM); \
        for (int i = 0; i < n; i++) out[i] = value; \
        uint64_t made = name((cell *)got, n, s, step * n rest by); \
        return made != (uint64_t)n || memcmp(got, want, ROOM); \
    }

FORM(grow16, uint16_t, uint8_t, 1, NONE, NONE, NONE, NONE, s[i])
FORM(grow32, uint32_t, uint8_t, 1, NONE, NONE, NONE, NONE, s[i])
FORM(grow1632, uint32_t, uint16_t, 1, NONE, NONE, NONE, NONE, s[i])
FORM(scale, uint8_t, uint8_t, 1, NONE, FACTOR, NONE, RIGHT, s[i] * x >> 8)
FORM(blend, uint8_t, uint8_t, 1, TWO(uint8_t), FACTOR, LEFT(1 * n), RIGHT, (s[i] * x + b[i] * (256 - x)) >> 8)
FORM(square, uint32_t, uint8_t, 1, NONE, NONE, NONE, NONE, s[i] * s[i] * 200)
FORM(average, uint8_t, uint8_t, 1, TWO(uint8_t), NONE, LEFT(1 * n), NONE, (s[i] + b[i] + 1) / 2)
FORM(mixed, uint16_t, uint8_t, 1, TWO(uint8_t), NONE, LEFT(1 * n), NONE, s[i] * 256 + b[i])
FORM(times, uint32_t, uint16_t, 1, TWO(uint16_t), NONE, LEFT(1 * n), NONE, (uint32_t)s[i] * b[i])
FORM(times8, uint16_t, uint8_t, 1, TWO(uint8_t), NONE, LEFT(1 * n), NONE, s[i] * b[i])
FORM(luma, uint8_t, uint8_t, 2, TWO(uint8_t), FACTOR, LEFT(2 * n), RIGHT, (s[2 * i] * x + b[2 * i + 1] * 3) >> 9)
FORM(own, uint8_t, uint8_t, 1, NONE, FACTOR, NONE, RIGHT, (out[i] * x + s[i]) >> 8)

#define TRY(name) if (name##_differs(n, x)) return printf("%s differs for %d\n", #name, n), 1

int main(void) {
    for (int round = 0; round < 5000; round++) {
        for (int i = 0; i < ROOM; i++) first[i] = round % 9 ? rand() >> 7 : 255, second[i] = round % 7 ? rand() >> 9 : 255;
        int n = rand() % MOST;
        uint8_t x = round % 5 ? rand() >> 8 : 255;
        TRY(grow16);
        TRY(grow32);
        TRY(grow1632);
        TRY(scale);
        TRY(blend);
        TRY(square);
        TRY(average);
        TRY(mixed);
        TRY(times);
        TRY(times8);
        TRY(luma);
        TRY(own);
    }
    return 0;
}
