#include "loop.h"

static int pel_main(void) {
    uint8_t a[528], b[528], work[528];
    uint64_t x[528], y[528], out[528];
    const size_t limits[] = {0, 1, 255, 256, UINT32_MAX, UINT64_C(1) << 63, SIZE_MAX - 1, SIZE_MAX};
    for (size_t n = 0; n <= 513; n++) {
        for (size_t k = 0; k < 8; k++) {
            size_t start = n * k / 7;
            size_t limit = limits[k];
            size_t count = n + k;
            for (size_t i = 0; i < 528; i++) {
                a[i] = (uint8_t)(i * 73 + n);
                b[i] = (uint8_t)(i * 187 + k);
                work[i] = a[i];
                x[i] = y[i] = limits[(i + n) % 8];
                out[i] = SIZE_MAX - i;
            }
            if (loop_width(start, n) != n - start) return 1;
            if (loop_mismatch(x + 2, n, y + 2, count) != n) return 2;
            if (start < n) y[start + 2] ^= UINT64_C(1) << 63;
            if (loop_mismatch(x + 2, n, y + 2, count) != start) return 3;
            if (loop_suffix(work + 3, n, start, k * 36) != n - start) return 4;
            for (size_t i = 0; i < 528; i++) {
                uint8_t wanted = start + 3 <= i && i < n + 3 ? (uint8_t)(k * 36) : a[i];
                if (work[i] != wanted) return 5;
            }
            if (loop_invert(work + 3, n) != n) return 6;
            if (loop_cap(x + 3, n, limit) != n) return 7;
            if (loop_zip_add(a + k, n, b + 1, count, out + 3, count) != n) return 8;
            for (size_t i = 0; i < 528; i++) {
                uint8_t byte = a[i];
                uint64_t word = limits[(i + n) % 8];
                uint64_t sum = SIZE_MAX - i;
                if (3 <= i && i < n + 3) {
                    byte = (uint8_t)(255 - (i < start + 3 ? a[i] : k * 36));
                    if (word > limit) word = limit;
                    sum = (uint64_t)a[i - 3 + k] + b[i - 2];
                }
                if (x[i] != word || out[i] != sum || work[i] != byte) return 9;
            }
            if (loop_mismatch(out, count, out, count) != count) return 10;
        }
    }
    return 0;
}

#include "pel_main.h"
