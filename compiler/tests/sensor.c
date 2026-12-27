#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t normalize(const uint8_t *, uint64_t, uint64_t, uint64_t *, uint64_t);

uint64_t bias(uint64_t value) {
    return value ^ 32768;
}

static int check(uint64_t seed, size_t n, size_t tail, int big) {
    uint8_t bytes[544], saved[sizeof(bytes)];
    uint64_t out[272], expected[272];
    size_t shift = seed % 8 + 1;
    memset(bytes, 0x68, sizeof(bytes));
    memset(out, 0xeb, sizeof(out));
    memcpy(expected, out, sizeof(out));
    for (size_t i = 0; i < n; ++i) {
        uint8_t a = i, b = seed;
        bytes[shift + i * 2] = a;
        bytes[shift + i * 2 + 1] = b;
        uint64_t raw = big ? a * 256 + b : b * 256 + a;
        expected[3 + i] = (raw + 32768) % 65536;
    }
    memcpy(saved, bytes, sizeof(saved));
    size_t available = 2 * n + (tail & 1);
    uint64_t result = normalize(bytes + shift, available, n, out + 3, n + tail);
    return result == n && !memcmp(bytes, saved, sizeof(saved)) && !memcmp(out, expected, sizeof(out));
}

int main(int argc, char **argv) {
    int big = argc == 2 && !strcmp(argv[1], "big");
    if (argc != 1 + big) return 2;
    for (size_t i = 0; i < 256; ++i) {
        if (!check(i, 256, i % 8, big)) return 1;
    }
    for (size_t n = 0; n <= 257; ++n) {
        if (!check(n * 71, n, n % 6, big)) return 1;
    }
    printf("514 %s-endian cases, all 65536 sample values\n", big ? "big" : "little");
    return 0;
}
