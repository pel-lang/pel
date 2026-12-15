#include "sequence.h"

enum operation { APPEND, FILL, REPLACE, STRIP };

static uint64_t original(size_t j, size_t seed) {
    return ((uint64_t)j * 3 + seed + 1) * UINT64_C(0x9e3779b97f4a7c15);
}

static int exercise(size_t size, size_t n, size_t k, size_t m) {
    uint64_t words[560], src[560];
    uint8_t bytes[560], input[560];
    size_t offset = 1 + ((n ^ k ^ m) & 15);
    size_t end = offset + size + 8;
    size_t value = (m & 1) ? SIZE_MAX : original(m, k);
    size_t count = m == SIZE_MAX ? 0 : m;
    size_t stop = m <= n ? n - m : n;
    for (size_t j = 0; j < count + 8; ++j) {
        src[j] = original(j, k + 97);
        input[j] = (uint8_t)src[j];
    }
    for (int mode = APPEND; mode <= STRIP; ++mode) {
        for (size_t j = 0; j < end; ++j) {
            uint64_t x = original(j, m);
            if (mode == STRIP && offset <= j && j < offset + n) {
                if (j >= offset + stop) x = value;
                else if (j + 1 == offset + stop) x = value ^ 1;
            }
            words[j] = x;
            bytes[j] = (uint8_t)x;
        }
        uint8_t *b = bytes + offset;
        uint64_t *w = words + offset;
        size_t a, c, want = n, start = n, written = 0;
        if (mode == APPEND) {
            written = count < k - n ? count : k - n;
            want = n + written;
            a = sequence_append8(b, size, n, k, input + 3, count);
            c = sequence_append64(w, size, n, k, src + 3, count);
        } else if (mode == FILL) {
            written = k - n;
            want = k;
            a = sequence_fill8(b, size, n, k, (uint8_t)value);
            c = sequence_fill64(w, size, n, k, value);
        } else if (mode == REPLACE) {
            if (m <= n && m < k) {
                start = m;
                written = 1;
                want = m + 1;
            }
            a = sequence_replace8(b, size, n, k, m, (uint8_t)value);
            c = sequence_replace64(w, size, n, k, m, value);
        } else {
            want = stop;
            a = sequence_strip8(b, size, n, (uint8_t)value);
            c = sequence_strip64(w, size, n, value);
        }
        if (a != want || c != want) return 1;
        for (size_t j = 0; j < end; ++j) {
            uint64_t expected = original(j, m);
            if (mode == STRIP && offset <= j && j < offset + n) {
                if (j >= offset + stop) expected = value;
                else if (j + 1 == offset + stop) expected = value ^ 1;
            }
            if (j >= offset + start && j < offset + start + written)
                expected = mode == APPEND ? original(j - offset - start + 3, k + 97) : value;
            if (words[j] != expected || bytes[j] != (uint8_t)expected) return 2;
        }
    }
    for (size_t j = 0; j < count + 8; ++j) {
        uint64_t x = original(j, k + 97);
        if (src[j] != x || input[j] != (uint8_t)x) return 3;
    }
    return 0;
}

static int pel_main(void) {
    for (size_t size = 0; size <= 12; ++size)
        for (size_t k = 0; k <= size; ++k)
            for (size_t n = 0; n <= k; ++n) {
                for (size_t m = 0; m <= size + 2; ++m)
                    if (exercise(size, n, k, m)) return 1;
                if (exercise(size, n, k, SIZE_MAX)) return 2;
            }
    for (size_t p = 5; p <= 9; ++p)
        for (size_t size = (1u << p) - 1; size <= (1u << p) + 1; ++size) {
            size_t capacities[] = {0, 1, size / 2 - 1, size / 2, size / 2 + 1, size - 1, size};
            for (size_t i = 0; i < 7; ++i) {
                size_t k = capacities[i];
                size_t lengths[] = {0, k / 2, k - (k > 0), k};
                for (size_t j = 0; j < 4; ++j) {
                    size_t n = lengths[j];
                    size_t targets[] = {0, n, n + 1, k, size, size + 1, SIZE_MAX};
                    for (size_t t = 0; t < 7; ++t)
                        if (exercise(size, n, k, targets[t])) return 3;
                }
            }
        }
    return 0;
}

#include "pel_main.h"
