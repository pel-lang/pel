#include <stddef.h>
#include <stdint.h>

typedef size_t (*write_slot)(uint8_t *, size_t, size_t, const uint8_t *, size_t);
typedef size_t (*read_slot)(const uint8_t *, size_t, size_t, uint8_t *, size_t);
typedef size_t (*read_key)(const uint8_t *, size_t, size_t);

static int exercise(size_t width, write_slot push, write_slot set, read_slot get,
                    read_key key, size_t key_offset, int big) {
    _Alignas(16) uint8_t block[144];
    uint8_t value[16], expected[144], out[33];
    for (size_t step = 0; step < 8192; ++step) {
        size_t n = step / 37 % 6;
        size_t cap = n * width + step % (2 * width + 1);
        size_t start = (step / 7 % 2) * 16;
        uint8_t *data = block + start;
        for (size_t j = 0; j < sizeof(block); ++j)
            block[j] = expected[j] = (uint8_t)(step * 43 + j * 29);
        for (size_t j = 0; j < sizeof(value); ++j) value[j] = (uint8_t)(step * 7 + j * 47);
        for (size_t j = 0; j < sizeof(out); ++j) out[j] = (uint8_t)(step + j);
        size_t fit = cap - n * width >= width;
        if (push(data, cap, n, value, width) != n + fit) return 1;
        if (fit) {
            for (size_t j = 0; j < width; ++j) expected[start + n * width + j] = value[j];
        }
        for (size_t j = 0; j < sizeof(block); ++j)
            if (block[j] != expected[j]) return 2;
        size_t index = (step * 13 + 3) % 7;
        size_t at = index * width;
        for (size_t j = 0; j < width; ++j) {
            value[j] ^= (uint8_t)(j * 21 + 1);
            expected[start + at + j] = value[j];
        }
        size_t len = at + width + (step % (width + 1));
        if (set(data, len, index, value, width) != width) return 3;
        if (get(data, len, index, out + 1, width + step % (width + 1)) != width) return 4;
        for (size_t j = 0; j < sizeof(block); ++j)
            if (block[j] != expected[j]) return 5;
        for (size_t j = 0; j < sizeof(out); ++j) {
            uint8_t b = j && j <= width ? value[j - 1] : (uint8_t)(step + j);
            if (out[j] != b) return 6;
        }
        if (key) {
            uint32_t k = 0;
            for (size_t j = 0; j < 4; ++j)
                k |= (uint32_t)value[key_offset + j] << (8 * (big ? 3 - j : j));
            if (key(data, len, at) != k) return 7;
        }
    }
    return 0;
}
