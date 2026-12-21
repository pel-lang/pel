#include "guards.h"

enum { N = 13 };

static int pel_main(void) {
    uint64_t tags[N], words[N];
    uint8_t bytes[N];
    for (size_t i = 0; i < N; ++i) {
        words[i] = UINT64_MAX - i;
        bytes[i] = (uint8_t)(200 + i);
    }
    for (size_t stop = 0; stop <= N + 1; ++stop) {
        size_t want = stop < N ? stop : N;
        if (guards_walk8(bytes, N, stop, 17) != want) return 1;
        if (guards_walk64(words, N, stop, 3) != want) return 2;
        for (size_t i = 0; i < N; ++i) {
            if (guards_nested8(bytes, N, i, 11, 0) != 0) return 3;
            if (guards_nested64(words, N, i, 0, UINT64_MAX) != UINT64_MAX) return 4;
            if (words[i] != UINT64_MAX - i || bytes[i] != 200 + i) return 5;
        }
    }
    for (size_t mask = 0; mask < (1U << (N - 1)); ++mask) {
        tags[0] = 8;
        for (size_t j = 1; j < N; ++j) tags[j] = (mask >> (j - 1)) & 1;
        for (size_t width = 0; width <= N; ++width) {
            size_t p = 0, available = 0;
            for (size_t i = 1; i < N; ++i) {
                available = tags[i] ? 0 : available + 1;
                if (width && available == width) { p = i + 1 - width; break; }
            }
            uint64_t prev = tags[0];
            if (guards_reserve_once(tags, N, width) != p) return 6;
            if (tags[0] != prev + (p != 0)) return 7;
            for (size_t i = 1; i < N; ++i)
                if (tags[i] != ((mask >> (i - 1)) & 1)) return 8;
        }
    }
    tags[0] = UINT64_MAX - 1;
    tags[1] = 0;
    if (guards_clear8(bytes, N, N - 1, tags, N, N - 1) != N - 1) return 9;
    if (tags[1] || tags[0] != UINT64_MAX || bytes[N - 1] != 200 + N - 1) return 10;
    if (guards_clear64(words, N, N, tags, N, N - 1) != SIZE_MAX) return 11;
    if (words[N - 1] != UINT64_MAX - N + 1 || tags[1] || tags[0] != UINT64_MAX) return 12;
    if (guards_reserve_once(tags, N, SIZE_MAX)) return 13;
    if (guards_walk8(bytes, 0, SIZE_MAX, 1) || guards_walk64(words, 0, 0, 3)) return 14;
    return 0;
}

#include "pel_main.h"
