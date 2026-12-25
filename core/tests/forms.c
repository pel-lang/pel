#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MOST = 80, ROOM = 8 * MOST };

static _Alignas(16) uint8_t input[ROOM], got[ROOM], want[ROOM];

#define FORM(name, cell, unit, step, value) \
    uint64_t name(cell *out, uint64_t room, const unit *s, uint64_t size); \
    static int name##_differs(int n) { \
        const unit *s = (const unit *)input; \
        cell *out = (cell *)want; \
        memset(got, 9, ROOM), memset(want, 9, ROOM); \
        for (int i = 0; i < n; i++) out[i] = value; \
        uint64_t made = name((cell *)got, n, s, step * n); \
        return made != (uint64_t)n || memcmp(got, want, ROOM); \
    }

FORM(gray, uint8_t, uint8_t, 4, (77 * s[4 * i] + 150 * s[4 * i + 1] + 29 * s[4 * i + 2] + 128) >> 8)
FORM(green, uint8_t, uint8_t, 4, s[4 * i + 1])
FORM(high, uint8_t, uint8_t, 2, s[2 * i + 1])
FORM(low, uint8_t, uint8_t, 2, s[2 * i] ^ 85)
FORM(mean, uint8_t, uint8_t, 2, s[2 * i] / 2 + s[2 * i + 1] / 2)
FORM(pick, uint8_t, uint8_t, 4, s[4 * i + 3] > 127 ? s[4 * i] : s[4 * i + 2])
FORM(added, uint16_t, uint8_t, 2, s[2 * i] + s[2 * i + 1])
FORM(wide, uint16_t, uint8_t, 4, s[4 * i] * 3 + s[4 * i + 3] * 5 + 7)
FORM(every, uint16_t, uint16_t, 2, s[2 * i + 1])
FORM(fourth, uint8_t, uint8_t, 8, s[8 * i + 5])
FORM(halves, uint16_t, uint16_t, 4, s[4 * i + 2] ^ s[4 * i + 1])
FORM(dot, uint32_t, uint8_t, 4, s[4 * i] * 65536 + s[4 * i + 1] * 256 + s[4 * i + 2])
FORM(top, uint8_t, uint16_t, 2, (s[2 * i] / 256 + s[2 * i + 1] / 256) / 2)
FORM(narrow, uint8_t, uint16_t, 1, s[i] / 256)
FORM(narrower, uint8_t, uint32_t, 1, (s[i] / 65536) & 255)
FORM(words, uint8_t, uint32_t, 2, (s[2 * i] ^ s[2 * i + 1]) / 16777216)
FORM(cut, uint16_t, uint32_t, 1, s[i] & 65535)

#define TRY(name) if (name##_differs(n)) return printf("%s differs for %d\n", #name, n), 1

int main(void) {
    for (int round = 0; round < 5000; round++) {
        for (int i = 0; i < ROOM; i++) input[i] = round % 9 ? rand() >> 7 : 255;
        int n = rand() % MOST;
        TRY(gray);
        TRY(green);
        TRY(high);
        TRY(low);
        TRY(mean);
        TRY(pick);
        TRY(added);
        TRY(wide);
        TRY(every);
        TRY(fourth);
        TRY(halves);
        TRY(dot);
        TRY(top);
        TRY(narrow);
        TRY(narrower);
        TRY(words);
        TRY(cut);
    }
    return 0;
}
