#include "branch.h"

static int pel_main(void) {
    const size_t pivot = UINT64_C(1099511627776);
    const size_t limits[] = {0, 1, 255, 256, pivot - 1, pivot, pivot + 1, SIZE_MAX};
    for (size_t i = 0; i < 8; i++) {
        for (size_t j = 0; j < 8; j++) {
            size_t x = limits[i], y = limits[j];
            if (branch_band(x, y) != (size_t)(x >= pivot) + (size_t)(y >= pivot)) return 1;
            if (branch_affine(x, 1, SIZE_MAX - x) != SIZE_MAX) return 2;
            if (branch_affine(0, x, y) != y) return 3;
            for (size_t k = i; k < 8; k++) {
                size_t top = limits[k];
                size_t value = y < x ? x : y > top ? top : y;
                if (branch_clip(y, x, top) != value) return 4;
            }
        }
    }
    uint8_t input[528], output[528];
    uint64_t words[528];
    for (size_t i = 0; i < 528; i++) {
        input[i] = (uint8_t)(i * 137 + i / 16);
        words[i] = UINT64_C(0x1308619d07ff310d) * i;
    }
    for (size_t n = 0; n <= 512; n++) {
        for (size_t t = 0; t < 32; t++) {
            size_t lo = (n * 3 + t * 41) % 269;
            size_t hi = (t * 17 + n) % 280;
            size_t off = t % 8;
            size_t limit = t < 8 ? limits[t] : words[(t + n / 2) % 528];
            size_t found = n, gap = n;
            for (size_t i = n; i > 0; i--) {
                if (input[off + i - 1] == lo) found = i - 1;
                if (words[off + i - 1] > limit) gap = i - 1;
            }
            if (branch_before(input + off, n, lo) != found) return 5;
            if (branch_first_gap(words + off, n, limit) != gap) return 6;
            for (size_t i = 0; i < 528; i++) output[i] = (uint8_t)(i + 197);
            if (branch_mask(input + off, n, output + 5, n + off, lo, hi) != n) return 7;
            for (size_t i = 0; i < 528; i++) {
                uint8_t expected = (uint8_t)(i + 197);
                if (5 <= i && i < n + 5) {
                    size_t byte = input[off + i - 5];
                    expected = lo <= byte && byte < hi;
                }
                if (output[i] != expected) return 8;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
