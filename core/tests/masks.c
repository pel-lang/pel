#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MOST = 90 };

uint64_t count_chars(const uint8_t *, uint64_t);
uint64_t count_odd(const uint32_t *, uint64_t);
uint64_t count_alike(const uint16_t *, uint64_t, const uint16_t *, uint64_t);

int main(void) {
    for (int turn = 0; turn < 40000; turn++) {
        int n = rand() % (MOST + 1);
        uint8_t *s = malloc(n + 1);
        uint32_t *v = malloc(4 * n + 1);
        uint16_t *a = malloc(2 * n + 1), *b = malloc(2 * n + 1);
        uint64_t want[3] = {0, 0, 0};
        for (int i = 0; i < n; i++) {
            s[i] = turn % 4 == 0 ? 65 : turn % 4 == 1 ? 128 + rand() % 64 : rand() >> 7;
            v[i] = turn % 4 == 0 ? UINT32_MAX : (uint32_t)rand() * 3;
            a[i] = rand() >> 7;
            b[i] = turn % 4 == 0 || rand() % 2 ? a[i] ^ 256 * (rand() % 256) : rand() >> 7;
            want[0] += (s[i] & 192) != 128;
            want[1] += v[i] & 1;
            want[2] += (uint8_t)a[i] == (uint8_t)b[i];
        }
        uint64_t got[3] = {count_chars(s, n), count_odd(v, n), count_alike(a, n, b, n)};
        for (int i = 0; i < 3; i++) {
            if (got[i] != want[i]) {
                printf("count %d of %d elements: %llu, not %llu\n", i, n, (unsigned long long)got[i], (unsigned long long)want[i]);
                return 1;
            }
        }
        free(s), free(v), free(a), free(b);
    }
    return 0;
}
