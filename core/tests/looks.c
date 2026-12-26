#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { MOST = 90, ROOM = MOST + 32 };

static const uint8_t HEX[] = "0123456789abcdef";
static const uint8_t FIVE[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";
static const uint8_t LETTERS[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

#define TWO(name) uint64_t name(uint8_t *, uint64_t, const uint8_t *, uint64_t)
TWO(hex_low);
TWO(hex_high);
TWO(letters32);
TWO(letters64);
TWO(ones);
TWO(turned);
uint64_t given16(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
uint64_t digits(uint8_t *, uint64_t);

static uint8_t from[ROOM], got[ROOM], want[ROOM];

static int check(const char *name, int n, int start) {
    if (!memcmp(got, want, ROOM)) return 0;
    printf("%s differs for %d bytes from %d\n", name, n, start);
    return 1;
}

static uint8_t bits(uint8_t x, int back) {
    int sum = 0, turned = 0;
    for (int i = 0; i < 8; i++) sum += x >> i & 1, turned |= (x >> i & 1) << (7 - i);
    return (uint8_t)(back ? turned : sum);
}

#define EACH(name, call, mask, value) \
    for (int i = 0; i < ROOM; i++) from[i] = (uint8_t)((start + 7 * i) & (mask)); \
    memset(got, 9, ROOM), memset(want, 9, ROOM); \
    for (int i = 0; i < n; i++) want[i + 1] = value; \
    call; \
    if (check(name, n, start)) return 1;

int main(void) {
    for (int start = 0; start < 256; start++)
        for (int n = 0; n <= MOST; n++) {
            EACH("hex_low", hex_low(got + 1, n, from, n), 255, HEX[from[i] & 15])
            EACH("hex_high", hex_high(got + 1, n, from, n), 255, HEX[from[i] >> 4])
            EACH("letters32", letters32(got + 1, n, from, n), 255, FIVE[from[i] & 31])
            EACH("letters64", letters64(got + 1, n, from, n), 63, LETTERS[from[i]])
            EACH("ones", ones(got + 1, n, from, n), 255, bits(from[i], 0))
            EACH("turned", turned(got + 1, n, from, n), 255, bits(from[i], 1))
            EACH("given16", given16(got + 1, n, from, n, LETTERS + 5, 16), 255, LETTERS[5 + (from[i] & 15)])
            EACH("digits", (memcpy(got + 1, from, n), digits(got + 1, n)), 15, HEX[from[i]])
        }
    return 0;
}
