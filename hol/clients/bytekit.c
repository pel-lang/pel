#include "bytekit.h"

#define LIMIT 8388609u
static uint8_t input[LIMIT + 32], output[LIMIT + 96];

static int sample(size_t n, size_t shift) {
    uint8_t *src = input + shift;
    uint8_t *dst = output + 7 + shift;
    size_t cap = n + (shift == 0 ? 0 : 29);
    for (size_t i = 0; i < n; i++) src[i] = (uint8_t)(197 * i + n);
    for (int upper = 0; upper <= 1; upper++) {
        for (size_t i = 0; i < cap + 24; i++) output[i] = 165;
        size_t result = upper ? bytekit_upper(src, n, dst, cap) : bytekit_mirror(src, n, dst, cap);
        if (result != n) return 3;
        for (size_t i = 0; i < n; i++) {
            uint8_t x = (uint8_t)(197 * i + n);
            if (src[i] != x) return 4;
            if (upper && 97 <= x && x <= 122) x -= 32;
            if (dst[i] != x) return 5;
        }
        for (size_t i = 0; i < 7 + shift; i++) if (output[i] != 165) return 6;
        for (size_t i = n; i < cap + 8; i++) if (dst[i] != 165) return 7;
    }
    return 0;
}

static int pel_main(void) {
    for (size_t shift = 0; shift <= 7; shift++) {
        for (size_t n = 0; n <= 256; n++) {
            int rc = sample(n, shift);
            if (rc) return rc;
        }
    }
    size_t edges[] = {512, 4096, 65536, 1048576, 8388608};
    for (size_t i = 0; i < sizeof edges / sizeof *edges; i++) {
        for (size_t j = 0; j <= 2; j++) {
            int rc = sample(edges[i] - 1 + j, j);
            if (rc) return rc;
        }
    }
    return 0;
}

#include "pel_main.h"
