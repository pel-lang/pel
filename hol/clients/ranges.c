#include "ranges.h"

struct block {
    uint8_t bytes[544];
    uint64_t words[544];
};

static uint64_t pattern(size_t index, size_t bias) {
    return (index + bias) * UINT64_C(0x9e3779b97f4a7c15);
}

static int matches(const struct block *block, size_t size, size_t start, size_t end, size_t bias, size_t delta, uint64_t fill, int fixed) {
    for (size_t i = 0; i < size; ++i) {
        uint64_t expected = pattern(i, 7);
        if (i >= start && i < end) expected = fixed ? fill : pattern(i - start + delta, bias);
        if (block->bytes[i] != (uint8_t)expected || block->words[i] != expected) return 0;
    }
    return 1;
}

static int examine(size_t n, size_t src, size_t dst, size_t count) {
    struct block a, b;
    size_t offset = 1 + (n + src + dst + count) % 16;
    size_t size = n + offset + 8;
    size_t start = offset + dst, end = start + count;
    uint64_t value = (count & 1) ? UINT64_MAX : pattern(count, dst);
    for (size_t i = 0; i < size; ++i) {
        a.words[i] = pattern(i, 7);
        a.bytes[i] = (uint8_t)a.words[i];
        b.words[i] = pattern(i, 31);
        b.bytes[i] = (uint8_t)b.words[i];
    }
    if (ranges_within8(a.bytes + offset, n, src, dst, count) != count) return 1;
    if (ranges_within64(a.words + offset, n, src, dst, count) != count) return 2;
    if (!matches(&a, size, start, end, 7, src + offset, 0, 0)) return 3;
    if (ranges_fill8(a.bytes + offset, n, dst, count, (uint8_t)value) != count) return 4;
    if (ranges_fill64(a.words + offset, n, dst, count, value) != count) return 5;
    if (!matches(&a, size, start, end, 0, 0, value, 1)) return 6;
    if (ranges_from8(b.bytes + 1, n, src, a.bytes + offset, n, dst, count) != count) return 7;
    if (ranges_from64(b.words + 1, n, src, a.words + offset, n, dst, count) != count) return 8;
    if (!matches(&a, size, start, end, 31, src + 1, 0, 0)) return 9;
    if (!matches(&b, size, 0, size, 31, 0, 0, 0)) return 10;
    return 0;
}

static int pel_main(void) {
    for (size_t n = 0; n <= 16; ++n)
        for (size_t len = 0; len <= n; ++len)
            for (size_t src = 0; src <= n - len; ++src)
                for (size_t dst = 0; dst <= n - len; ++dst) {
                    int error = examine(n, src, dst, len);
                    if (error) return error;
                }
    for (size_t power = 5; power <= 9; ++power) {
        for (size_t n = (1u << power) - 1; n <= (1u << power) + 1; ++n) {
            size_t sizes[] = {0, 1, n / 2, n - 1, n};
            for (size_t i = 0; i < 5; ++i) {
                size_t count = sizes[i];
                if (examine(n, 0, n - count, count)) return 11;
                if (examine(n, n - count, 0, count)) return 12;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
