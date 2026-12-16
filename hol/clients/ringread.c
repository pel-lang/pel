#include "ringread.h"

static int pel_main(void) {
    uint8_t bytes[40];
    uint64_t words[40];
    for (size_t i = 0; i < 40; ++i) {
        bytes[i] = (uint8_t)(i * 137 + 1);
        words[i] = UINT64_MAX - i * UINT64_C(0xcad8d5c00ff1ee17);
    }
    size_t calls = 0;
    for (size_t off = 1; off <= 4; ++off) {
        for (size_t n = 1; n <= 32; ++n) {
            for (size_t cut = 0; cut <= n; ++cut) {
                for (size_t i = 0; i < n; ++i) {
                    size_t j = (cut + i) % n;
                    if (ringread_slot8(bytes + off, n, cut, i) != bytes[off + j]) return 1;
                    if (ringread_slot64(words + off, n, cut, i) != words[off + j]) return 2;
                    ++calls;
                }
            }
        }
    }
    for (size_t i = 0; i < 40; ++i) {
        if (bytes[i] != (uint8_t)(i * 137 + 1)) return 3;
        if (words[i] != UINT64_MAX - i * UINT64_C(0xcad8d5c00ff1ee17)) return 4;
    }
    return calls == 47872 ? 0 : 5;
}

#include "pel_main.h"
