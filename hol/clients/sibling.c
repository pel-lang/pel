#include "sibling.h"

static uint64_t value(size_t j, size_t seed) {
    return UINT64_C(0x9e3779b97f4a7c15) * (seed + 1 + 37 * j);
}

static int exercise(size_t id) {
    static const size_t sizes[] = {0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 31, 32, 63, 127, 256, 257};
    const size_t k = sizes[id % 16], m = sizes[id / 16 % 16];
    const size_t positions[] = {0, k / 2, k - (k > 0), k};
    const size_t n = positions[id / 256 % 4];
    const size_t padding[] = {0, 1, 7, 16};
    const size_t tail = padding[id / 1024 % 4], a = 1 + 3 * (id / 4096);
    const size_t length = m + k + tail;
    uint64_t words[560], src[257];
    uint8_t bytes[560], input[257];
    for (size_t j = 0; j < 257; ++j) {
        src[j] = value(j, id + 5);
        input[j] = (uint8_t)src[j];
    }
    for (int op = 0; op < 3; ++op) {
        if (op == 2 && !n) continue;
        for (size_t j = 0; j < 560; ++j) {
            words[j] = value(j, id);
            bytes[j] = (uint8_t)words[j];
        }
        size_t got8, got64;
        const int fits = m <= k - n;
        const size_t target = fits ? n + m : n;
        if (op == 0) {
            got8 = sibling_prefix8(bytes + a, length, n, k, m);
            got64 = sibling_prefix64(words + a, length, n, k, m);
        } else if (op == 1) {
            got8 = sibling_suffix8(bytes + a, length, n, k, m);
            got64 = sibling_suffix64(words + a, length, n, k, m);
        } else {
            got8 = sibling_on_failure8(bytes + a, k, n, input, m);
            got64 = sibling_on_failure64(words + a, k, n, src, m);
        }
        if (op == 2) {
            uint64_t expected = fits ? 0 : value(a, id);
            if (got64 != expected || got8 != (uint8_t)expected) return 1;
        } else if (got64 != target || got8 != target) return 2;
        const size_t start = a + (op == 0 ? m : 0) + n;
        for (size_t j = 0; j < 560; ++j) {
            uint64_t expected = value(j, id);
            if (fits && j >= start && j - start < m) {
                size_t i = j - start;
                expected = op == 2 ? value(i, id + 5) : value(a + (op == 0 ? 0 : k) + i, id);
            }
            if (bytes[j] != (uint8_t)expected || words[j] != expected) return 3;
        }
        for (size_t j = 0; j < 257; ++j) {
            if (src[j] != value(j, id + 5) || input[j] != (uint8_t)src[j]) return 4;
        }
    }
    return 0;
}

static int pel_main(void) {
    for (size_t id = 0; id < 16384; ++id) {
        int error = exercise(id);
        if (error) return error;
    }
    return 0;
}

#include "pel_main.h"
