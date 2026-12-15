#include "packed.h"

static size_t number(const uint8_t *data, size_t width, int little) {
    size_t value = 0;
    for (size_t i = 0; i < width; ++i)
        value = value * 256 + data[little ? width - i - 1 : i];
    return value;
}

static int pel_main(void) {
    uint8_t first[536], second[536];
    for (size_t n = 0; n <= 513; ++n) {
        for (size_t pad = 0; pad < 16; ++pad) {
            for (size_t j = 0; j < 536; ++j) {
                first[j] = pad == 0 ? 255 : pad == 1 ? 0 : (uint8_t)(j * 67 + n * pad);
                second[j] = (uint8_t)(j * 131 + pad);
            }
            const uint8_t *a = first + pad, *b = second + 15 - pad;
            if (packed_leading16(a, n) != (n < 2 ? 0 : number(a, 2, 0))) return 1;
            if (n >= 5 && packed_little32(a, n) != number(a + 1, 4, 1)) return 2;
            for (size_t side = 0; side < 2; ++side) {
                if (n >= 2) {
                    size_t i = side ? n - 2 : 0;
                    if (packed_little16(a, n, i) != number(a + i, 2, 1)) return 3;
                    if (packed_split(a, n, b, n, i) != a[i] + 256u * b[i + 1]) return 4;
                }
                if (n >= 3) {
                    size_t i = side ? n - 3 : 0;
                    if (packed_gapped(a, n, i) != 256u * a[i] + a[i + 2]) return 5;
                }
                if (n >= 5) {
                    size_t i = side ? n - 5 : 0;
                    if (packed_network32(i, a, n) != number(a + i + 1, 4, 0)) return 6;
                }
                if (n >= 8) {
                    size_t i = side ? n - 8 : 0;
                    if (packed_little64(a, n, i) != number(a + i, 8, 1)) return 7;
                    if (packed_network64(a, n, i) != number(a + i, 8, 0)) return 8;
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
