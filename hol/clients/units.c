#include <stddef.h>
#include <stdint.h>

extern size_t pel_stack_read(const uint8_t *, size_t, size_t, size_t);
extern size_t pel_stack_view(const uint8_t *, size_t, size_t, size_t);
extern size_t pel_packet_get(const uint8_t *, size_t, size_t, size_t);

static int pel_main(void) {
    _Alignas(16) uint8_t data[512];
    for (size_t i = 0; i < sizeof data; ++i) data[i] = (uint8_t)(i * 151 + 39);
    size_t calls = 0;
    for (size_t off = 0; off < 4; ++off) {
        for (size_t len = 1; len <= 32; ++len) {
            for (size_t base = 0; base < len; ++base) {
                for (size_t depth = 0; depth < len - base; ++depth) {
                    uint8_t expected = data[off + len - 1 - depth];
                    if (pel_stack_read(data + off, len, base, depth) != expected) return 1;
                    if (pel_stack_view(data + off, len, base, depth) != expected) return 2;
                    calls += 2;
                }
            }
        }
    }
    for (size_t seed = 0; seed < 256; ++seed) {
        for (size_t i = 0; i < sizeof data; ++i) data[i] = (uint8_t)(i * 139 + seed);
        for (size_t at = 0; at + 32 <= sizeof data; at += 16) {
            size_t count = 0;
            size_t stamp = 0;
            for (size_t i = 1; i <= 4; ++i) count = count * 256 + data[at + i];
            for (size_t i = 0; i < 8; ++i) stamp |= (size_t)data[at + 8 + i] << (8 * i);
            if (pel_packet_get(data, sizeof data, at, 0) != count) return 3;
            if (pel_packet_get(data, sizeof data, at, seed + 1) != stamp) return 4;
            calls += 2;
        }
        for (size_t i = 0; i < sizeof data; ++i) {
            if (data[i] != (uint8_t)(i * 139 + seed)) return 5;
        }
    }
    return calls == 63744 ? 0 : 6;
}

#include "pel_main.h"
