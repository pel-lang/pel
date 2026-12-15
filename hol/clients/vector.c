#include "vector.h"

enum operation { PUSH, TRUNCATE, RESERVE, RELOCATE, EXTEND };

static uint64_t original(size_t j, size_t seed) {
    return ((uint64_t)j * 3 + seed + 1) * UINT64_C(0x9e3779b97f4a7c15);
}

static int exercise(size_t size, size_t n, size_t k, size_t m) {
    uint64_t words[560];
    uint8_t bytes[560];
    size_t offset = 1 + ((n ^ k ^ m) & 15);
    size_t end = offset + size + 8;
    size_t value = (m & 1) ? SIZE_MAX : original(m, k);
    for (int mode = PUSH; mode <= EXTEND; ++mode) {
        if (mode >= RELOCATE && k == size) continue;
        for (size_t j = 0; j < end; ++j) {
            words[j] = original(j, m);
            bytes[j] = (uint8_t)words[j];
        }
        uint8_t *b = bytes + offset;
        uint64_t *w = words + offset;
        size_t a, c, want = n, copied = 0, write = SIZE_MAX;
        if (mode == PUSH) {
            if (n < k) {
                write = n;
                want = n + 1;
            }
            a = vector_push8(b, size, n, k, (uint8_t)value);
            c = vector_push64(w, size, n, k, value);
        } else if (mode == TRUNCATE) {
            if (m < n) want = m;
            a = vector_truncate8(b, size, n, k, m);
            c = vector_truncate64(w, size, n, k, m);
        } else if (mode == RESERVE) {
            want = n <= m && m <= size ? m : k;
            a = vector_reserve8(b, size, n, k, m);
            c = vector_reserve64(w, size, n, k, m);
        } else {
            if (mode == RELOCATE) want = k;
            if (k + 1 <= size - (k + 1)) {
                ++want;
                copied = n;
                if (mode == EXTEND) write = k + 1 + n;
            }
            if (mode == RELOCATE) {
                a = vector_relocate8(b, size, n, k);
                c = vector_relocate64(w, size, n, k);
            } else {
                a = vector_extend8(b, size, n, k, (uint8_t)value);
                c = vector_extend64(w, size, n, k, value);
            }
        }
        if (a != want || c != want) return 1;
        for (size_t j = 0; j < end; ++j) {
            uint64_t expected = original(j, m);
            if (j >= offset + k + 1 && j < offset + k + 1 + copied)
                expected = original(j - k - 1, m);
            if (write != SIZE_MAX && j == offset + write) expected = value;
            if (words[j] != expected || bytes[j] != (uint8_t)expected) return 2;
        }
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
