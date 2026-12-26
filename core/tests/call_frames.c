#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint64_t sweep(uint64_t, uint64_t);
uint64_t render_channels(const uint8_t *, uint64_t, uint8_t *, uint64_t);

static uint64_t mix(const uint8_t *left, const uint8_t *right, uint64_t n, uint8_t weight) {
    uint64_t red = left[0] + 2 * left[n] + 3 * left[2 * n];
    uint64_t green = left[3 * n] + 2 * left[4 * n] + right[0];
    uint64_t blue = right[n] + right[2 * n] + right[3 * n] + right[4 * n];
    return (red * weight + green * 7 + blue) % 256;
}

int main(void) {
    uint8_t src[11 * 128], copy[11 * 128], out[130], expected[130];
    uint64_t seed = 99;
    for (uint64_t round = 0; round < 4096; ++round) {
        uint64_t n = round % 129;
        for (uint64_t i = 0; i < sizeof src; ++i) {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            src[i] = (uint8_t)seed;
        }
        uint64_t start = seed & 0xffffffff;
        uint64_t total = 21 * (start + 10 + n * (n - 1) / 2);
        if (sweep(start, n) != total) {
            fprintf(stderr, "wrong loop result at %llu\n", (unsigned long long)n);
            return 1;
        }
        memcpy(copy, src, sizeof src);
        memset(out, 0x7b, sizeof out);
        memcpy(expected, out, sizeof out);
        uint64_t sum = 0;
        for (uint64_t i = 0; i < n; ++i) {
            uint8_t weight = src[10 * n + i];
            uint64_t first = mix(src + i, src + 5 * n + i, n, weight);
            uint64_t second = mix(src + 5 * n + i, src + i, n, weight);
            expected[i + 1] = (uint8_t)second;
            sum += first + 2 * second + 3 * n + weight + src[11 * n - 1 - i];
        }
        uint64_t result = render_channels(src, n * 11, out + 1, n);
        if (result != sum || memcmp(src, copy, sizeof src) || memcmp(out, expected, sizeof out)) {
            fprintf(stderr, "failed at length %llu\n", (unsigned long long)n);
            return 1;
        }
    }
    puts("4096 channel batches checked in both orders");
    return 0;
}
