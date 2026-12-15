#include "resize.h"

enum action { ADJUST, TAIL, RELOCATE, APPEND, OBSERVE };

static uint64_t word(size_t index, size_t prefix) {
    return (index + 3 * prefix + 1) * UINT64_C(0x9e3779b97f4a7c15);
}

static int examine(size_t cap, size_t n, size_t p, size_t k) {
    uint8_t bytes[544];
    uint64_t words[544];
    size_t offset = 1 + (n + p + k) % 16;
    size_t bound = cap + offset + 8;
    uint8_t *b = bytes + offset;
    uint64_t *w = words + offset;
    size_t value = k & 1 ? SIZE_MAX : word(k, n);
    for (int mode = ADJUST; mode <= OBSERVE; ++mode) {
        size_t got8, got64;
        size_t want = n, src = 0, dst = 0, copied = 0, written = SIZE_MAX;
        if (mode == RELOCATE && (k <= cap - p || k > p)) continue;
        if (mode != TAIL && mode != RELOCATE && n == cap) continue;
        if (mode == OBSERVE && !n) continue;
        for (size_t j = 0; j < bound; ++j) {
            words[j] = word(j, p);
            bytes[j] = (uint8_t)words[j];
        }
        if (mode == TAIL) {
            if (k <= cap - p) want = k;
            got8 = resize_tail8(b, cap, p, n, k);
            got64 = resize_tail64(w, cap, p, n, k);
        } else if (mode == RELOCATE) {
            want = k;
            copied = n;
            src = p;
            got8 = resize_relocate8(b, cap, p, n, k);
            got64 = resize_relocate64(w, cap, p, n, k);
        } else {
            size_t request = mode == ADJUST ? k : n + 1;
            if (request <= n) want = request;
            else if (request <= cap - n - 1) {
                want = request;
                copied = n;
                dst = n + 1;
                if (mode == APPEND) written = dst + n;
            }
            if (mode == ADJUST) {
                got8 = resize_adjust8(b, cap, n, k);
                got64 = resize_adjust64(w, cap, n, k);
            } else if (mode == APPEND) {
                got8 = resize_append8(b, cap, n, (uint8_t)value);
                got64 = resize_append64(w, cap, n, value);
            } else {
                want = word(offset, p);
                got8 = resize_observe8(b, cap, n);
                got64 = resize_observe64(w, cap, n);
            }
        }
        if (got64 != want || got8 != (mode == OBSERVE ? (uint8_t)want : want)) return 1;
        for (size_t j = 0; j < bound; ++j) {
            uint64_t expected = word(j, p);
            if (j >= offset + dst && j < offset + dst + copied) expected = word(j - dst + src, p);
            if (written != SIZE_MAX && j == offset + written) expected = value;
            if (words[j] != expected || bytes[j] != (uint8_t)expected) return 2;
        }
    }
    return 0;
}

static int pel_main(void) {
    for (size_t cap = 0; cap <= 12; ++cap)
        for (size_t used = 0; used <= cap; ++used)
            for (size_t prefix = 0; prefix <= cap - used; ++prefix) {
                for (size_t count = 0; count <= cap + 1; ++count)
                    if (examine(cap, used, prefix, count)) return 1;
                if (examine(cap, used, prefix, SIZE_MAX)) return 2;
            }
    for (size_t power = 5; power <= 9; ++power)
        for (size_t cap = (1u << power) - 1; cap <= (1u << power) + 1; ++cap) {
            size_t sizes[] = {0, 1, cap / 2 - 1, cap / 2, cap / 2 + 1, cap - 1, cap};
            for (size_t i = 0; i < 7; ++i) {
                size_t n = sizes[i];
                size_t requests[] = {0, 1, n, n + 1, cap - n, cap - n - (n < cap), SIZE_MAX};
                for (size_t j = 0; j < 7; ++j) {
                    if (examine(cap, n, 0, requests[j])) return 3;
                    if (examine(cap, n, cap - n, requests[j])) return 4;
                }
            }
        }
    return 0;
}

#include "pel_main.h"
