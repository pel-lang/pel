#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint64_t turn(const uint8_t *code, uint64_t size, uint8_t *s, uint64_t room);
uint64_t name(uint64_t x, uint64_t y);

static uint64_t model(const uint8_t *code, uint64_t size, uint8_t *s) {
    uint64_t a = 1, i = 0;
    while (i < size) {
        switch (code[i++]) {
        case 0: a = (a + 3) & 65535; break;
        case 1: a = (a * 5) & 65535; break;
        case 2: a ^= 513; break;
        case 3: return a;
        case 4: { uint64_t k = a & 63; a = (a + s[k]) & 65535; s[k] = 7; break; }
        case 5: s[a & 63] = (uint8_t)a; break;
        case 6: if (a >= 9) a -= 9; break;
        case 8: a >>= 1; break;
        case 9: a |= 64; break;
        case 10: if (i < size) a = (a + code[i++]) & 65535; break;
        case 13: {
            uint64_t k = a & 15;
            a = k < 4 ? 11 + k : k == 4 ? (a + 15) & 65535 : k < 10 ? 11 + k : 21;
            break;
        }
        case 14: a &= 4095; break;
        default: a ^= 1;
        }
    }
    return a;
}

static uint64_t named(uint64_t x, uint64_t y) {
    uint64_t all[] = {y, y + 1, y + 2, 40, 2 * y, y + 1, 6, 7, y & 31, 9, 40};
    return x < 11 ? all[x] : 99;
}

int main(void) {
    uint64_t x = 88172645463325252u;
    uint64_t reached[256] = {0};
    for (int round = 0; round < 200000; round++) {
        uint8_t code[40], own[64], other[64];
        uint64_t size = round % 41;
        for (int i = 0; i < 64; i++) {
            x ^= x << 13, x ^= x >> 7, x ^= x << 17;
            own[i] = other[i] = (uint8_t)(x >> 9);
            if (i < 40) {
                code[i] = (uint8_t)(x >> 40);
                if (x >> 60) code[i] %= 17;
                if (code[i] == 3 && x >> 58 & 3) code[i] = 13;
            }
        }
        for (uint64_t i = 0; i < size; i++) reached[code[i]]++;
        uint64_t got = turn(code, size, own, 64), want = model(code, size, other);
        if (got != want || memcmp(own, other, 64)) return printf("turn %d: %llu %llu\n", round, (unsigned long long)got, (unsigned long long)want), 1;
    }
    for (int i = 0; i < 256; i++) if (!reached[i]) return 2;
    uint64_t far[] = {11, 12, 13, 64, 4095, 4096, 1ull << 32, (1ull << 32) + 3, 1ull << 61, (1ull << 61) + 3, (1ull << 63) + 5, ~0ull};
    for (uint64_t y = 0; y < 1000; y++) {
        for (uint64_t k = 0; k < 11; k++) if (name(k, y) != named(k, y)) return 3;
        for (int k = 0; k < 12; k++) if (name(far[k], y) != 99) return 4;
    }
    puts("choices agree");
}
