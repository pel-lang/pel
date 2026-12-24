#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef const uint64_t *in;
uint64_t nine(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t five_slices(uint64_t *, uint64_t, in, uint64_t, in, uint64_t, uint8_t *, uint64_t, in, uint64_t, uint64_t);
uint64_t narrow_first(uint8_t, in, uint64_t, _Bool, uint32_t, in, uint64_t, uint64_t, in, uint64_t, uint64_t, uint64_t);
uint64_t twenty(in, uint64_t, in, uint64_t, in, uint64_t, in, uint64_t, in, uint64_t, in, uint64_t, in, uint64_t, uint64_t, in, uint64_t,
                uint64_t);
uint64_t with_table(in, uint64_t, in, uint64_t, uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t with_array(in, uint64_t, in, uint64_t, uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static uint64_t seed = 7;

static uint64_t next(void) {
    seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
    return seed;
}

static uint64_t mixed(in a, uint64_t n, in b, uint64_t m, uint64_t all) {
    for (uint64_t i = 0; i < n; i++) all = all * 31 + a[i];
    for (uint64_t i = 0; i < m; i++) all = all * 31 + b[i];
    return all;
}

static void check(int good, const char *what) {
    if (good) return;
    printf("wrong: %s\n", what);
    exit(1);
}

__attribute__((noinline)) static void run(int depth) {
    volatile char room[24 * (depth % 5) + 1];
    room[0] = 1;
    if (depth) run(depth - 1);
    uint64_t x[8][8], n[8], w[10], out[8], keep[4] = {1, 2, 3, 4};
    uint8_t bytes[9];
    for (int k = 0; k < 8; k++) {
        n[k] = 1 + next() % 8;
        for (int j = 0; j < 8; j++) x[k][j] = next();
    }
    for (int k = 0; k < 10; k++) w[k] = next() >> 8;
    uint64_t sum = 0;
    for (int k = 0; k < 9; k++) sum += (k + 1) * (w[k] >> 8);
    check(nine(w[0] >> 8, w[1] >> 8, w[2] >> 8, w[3] >> 8, w[4] >> 8, w[5] >> 8, w[6] >> 8, w[7] >> 8, w[8] >> 8) == sum, "nine");
    check(five_slices(out, n[0], x[0], 8, x[1], 8, bytes, 9, x[2], 8, w[0]) == w[0], "five_slices");
    for (uint64_t k = 0; k < n[0]; k++) check(out[k] == x[0][k] + x[1][k] * x[2][k] + w[0], "five_slices out");
    for (int k = 0; k < 9; k++) check(bytes[k] == (uint8_t)(k + w[0]), "five_slices bytes");
    sum = mixed(x[0], n[0], x[1], n[1], (uint8_t)w[0]) + (w[1] & 1 ? (uint32_t)w[2] : 0);
    sum = mixed(x[2], n[2], x[0], n[0], sum * w[3] + w[4]) * w[5];
    check(narrow_first(w[0], x[0], n[0], w[1] & 1, w[2], x[1], n[1], w[3], x[2], n[2], w[4], w[5]) == sum, "narrow_first");
    sum = 0;
    for (int k = 0; k < 8; k += 2) sum = mixed(x[k], n[k], x[k + 1], n[k + 1], sum);
    sum = sum * w[6] ^ w[7];
    check(twenty(x[0], n[0], x[1], n[1], x[2], n[2], x[3], n[3], x[4], n[4], x[5], n[5], x[6], n[6], w[6], x[7], n[7], w[7]) == sum, "twenty");
    static const uint64_t primes[] = {2, 3, 5};
    uint64_t own[8];
    for (int k = 0; k < 8; k++) own[k] = x[0][k % n[0]] * primes[k % 3] + w[1];
    sum = mixed(own, 8, x[1], n[1], w[2]);
    check(with_table(x[0], n[0], x[1], n[1], out, 8, w[1], w[2], w[3], w[4], w[5]) == (sum ^ w[3] ^ w[4] ^ w[5]), "with_table");
    check(!memcmp(out, own, sizeof own), "with_table out");
    for (int k = 0; k < 8; k++) own[k] = x[0][k % n[0]] * 3 + w[1];
    check(with_array(x[0], n[0], x[1], n[1], out, 2, w[1], w[2], w[3], w[4]) == w[4], "with_array");
    check(out[0] == mixed(own, 8, x[1], n[1], w[2]) && out[1] == w[3], "with_array out");
    check(keep[0] == 1 && keep[1] == 2 && keep[2] == 3 && keep[3] == 4 && room[0] == 1, "the caller");
}

int main(void) {
    for (int k = 0; k < 2000; k++) run(k % 40);
    puts("up to eighteen argument words arrive");
    return 0;
}
