#include "reserve.h"

enum operation { APPEND, EXTEND, INSERT, RESERVE };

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
    for (size_t j = 0; j < count + 8; ++j) {
        src[j] = original(j, k + 97);
        input[j] = (uint8_t)src[j];
    }
    for (int mode = APPEND; mode <= RESERVE; ++mode) {
        if (mode >= INSERT && k == size) continue;
        int relocates = k < size && k < m && m <= size - (k + 1);
        if (mode == INSERT && !relocates) continue;
        for (size_t j = 0; j < end; ++j) {
            words[j] = original(j, m);
            bytes[j] = (uint8_t)words[j];
        }
        uint8_t *b = bytes + offset;
        uint64_t *w = words + offset;
        size_t a, c, expected, at = n, written = 0;
        if (mode == APPEND) {
            written = count < size - n ? count : size - n;
            expected = n + written;
            a = reserve_append8(b, size, n, k, input + 3, count);
            c = reserve_append64(w, size, n, k, src + 3, count);
        } else if (mode == EXTEND) {
            expected = m < k ? k : m > size ? size : m;
            written = expected - n;
            a = reserve_extend8(b, size, n, k, expected, (uint8_t)value);
            c = reserve_extend64(w, size, n, k, expected, value);
        } else if (mode == INSERT) {
            at = k + 1;
            expected = written = n + 1;
            a = reserve_insert8(b, size, n, k, m, (uint8_t)value);
            c = reserve_insert64(w, size, n, k, m, value);
        } else {
            at = k + 1;
            expected = relocates ? m : k;
            written = relocates ? n : 0;
            a = reserve_reserve8(b, size, n, k, m);
            c = reserve_reserve64(w, size, n, k, m);
        }
        if (a != expected || c != expected) return 1;
        for (size_t j = 0; j < end; ++j) {
            uint64_t item = original(j, m);
            if (j >= offset + at && j < offset + at + written) {
                size_t i = j - offset - at;
                if (mode == APPEND) item = original(3 + i, k + 97);
                else if (mode == EXTEND || i == n) item = value;
                else item = original(offset + i, m);
            }
            if (words[j] != item || bytes[j] != (uint8_t)item) return 2;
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
