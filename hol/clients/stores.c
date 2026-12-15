#include "stores.h"

static int match(const uint8_t *actual, const uint8_t *expected) {
    for (size_t k = 0; k < 536; ++k)
        if (actual[k] != expected[k]) return 0;
    return 1;
}

static void write_bytes(uint8_t *dest, size_t value, size_t size, int big) {
    for (size_t k = 0; k < size; ++k) {
        dest[big ? size - k - 1 : k] = (uint8_t)value;
        value >>= 8;
    }
}

static int pel_main(void) {
    uint8_t memory[536], expected[536];
    for (size_t n = 0; n <= 513; ++n) {
        for (size_t pad = 0; pad < 16; ++pad) {
            for (size_t k = 0; k < 536; ++k)
                memory[k] = expected[k] = (uint8_t)(k * 67 + n * pad);
            size_t value = pad == 0 ? 0 : pad == 1 ? SIZE_MAX : (n + pad * 257) * UINT64_C(0x9e3779b97f4a7c15);
            uint8_t *p = memory + pad + 1, *want = expected + pad + 1;
            if (n >= 4) write_bytes(want, value, 4, 0);
            if (stores_header(p, n, value) != (n >= 4 ? 4 : 0) || !match(memory, expected)) return 1;
            for (size_t end = 0; end < 2; ++end) {
                if (n >= 2) {
                    size_t i = end ? n - 2 : 0;
                    write_bytes(want + i, value, 2, 0);
                    if (stores_emit16(p, n, i, value) != i + 2 || !match(memory, expected)) return 2;
                    write_bytes(want + i, ~value, 2, 1);
                    if (stores_send16(p, n, i, ~value) != i + 2 || !match(memory, expected)) return 3;
                    want[i] = (uint8_t)value;
                    want[i + 1] = (uint8_t)(~value >> 8);
                    if (stores_two(p, n, i, value, ~value) != i + 2 || !match(memory, expected)) return 4;
                }
                if (n >= 3) {
                    size_t i = end ? n - 3 : 0;
                    want[i] = (uint8_t)~value;
                    want[i + 2] = (uint8_t)(~value >> 8);
                    if (stores_gap(p, n, i, ~value) != i + 3 || !match(memory, expected)) return 5;
                }
                if (n >= 4) {
                    size_t i = end ? n - 4 : 0;
                    write_bytes(want + i, value, 4, 0);
                    if (stores_emit32(p, n, i, value) != i + 4 || !match(memory, expected)) return 6;
                    write_bytes(want + i, ~value, 4, 1);
                    if (stores_send32(p, n, i, ~value) != i + 4 || !match(memory, expected)) return 7;
                }
                if (n >= 8) {
                    size_t i = end ? n - 8 : 0;
                    write_bytes(want + i, value, 8, 0);
                    if (stores_emit64(p, n, i, value) != i + 8 || !match(memory, expected)) return 8;
                    write_bytes(want + i, ~value, 8, 1);
                    if (stores_send64(p, n, i, ~value) != i + 8 || !match(memory, expected)) return 9;
                }
                value ^= UINT64_C(0x58714a13c2b95821);
            }
        }
    }
    return 0;
}

#include "pel_main.h"
