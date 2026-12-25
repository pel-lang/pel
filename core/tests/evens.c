#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

uint64_t pairs(uint8_t *out, uint64_t room, const uint8_t *s, uint64_t size);
int64_t zips(uint8_t *out, uint64_t room, const uint8_t *s, uint64_t size);

int main(void) {
    uint8_t s[32], got[128], want[128];
    for (int round = 0; round < 20000; round++) {
        for (int i = 0; i < 32; i++) s[i] = round % 3 ? rand() : 255;
        pairs(got, 128, s, 32);
        for (int k = 0; k < 4; k++) {
            int size = 1 << k, lanes = 32 >> k;
            for (int i = 0; i < lanes; i++) {
                int place = i % 2 * 16 + i / 2 * size;
                memcpy(want + 32 * k + place, s + i * size, size);
            }
        }
        if (memcmp(got, want, 128)) return puts("pairs differ"), 1;
        int64_t sum = 0, found = zips(got, 128, s, 32);
        for (int k = 0; k < 4; k++) {
            int size = 1 << k, lanes = 32 >> k;
            for (int i = 0; i < lanes; i++)
                memcpy(want + 32 * k + i * size, s + i % 2 * 16 + i / 2 * size, size);
        }
        for (int i = 0; i < 4; i++) {
            int32_t x;
            memcpy(&x, s + 4 * i, 4);
            sum += x;
        }
        if (memcmp(got, want, 128) || sum != found) return puts("zips differ"), 1;
    }
    return 0;
}
