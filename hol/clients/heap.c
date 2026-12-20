#include "heap.h"

#ifndef PEL_HIGH
#define PEL_HIGH 0
#endif

enum { MAX_CELLS = 5, WIDTH = MAX_CELLS + 2 };

static size_t gap(const uint64_t *tags, size_t end, size_t skip, size_t n, size_t count) {
    if (!count || count >= end) return 0;
    for (size_t step = 0; step < end - count; ++step) {
        size_t i = PEL_HIGH ? end - count - step : 1 + step;
        size_t k = i;
        for (; k < i + count; ++k)
            if (tags[k] && (k < skip || k >= skip + n)) break;
        if (k == i + count) return i;
    }
    return 0;
}

static int explore(const uint64_t *before, size_t end, size_t depth) {
    uint64_t tags[WIDTH];
    for (size_t p = 1; p < end; ++p) {
        size_t id = before[p];
        if (!id || (p > 1 && before[p - 1] == id)) continue;
        size_t n = 1;
        while (p + n < end && before[p + n] == id) ++n;
        if (!heap_check(before, end, p, n, id)) return 1;
        for (size_t i = 0; i < WIDTH; ++i) tags[i] = before[i];
        if (heap_release(tags, end, p, n, id) != 1) return 2;
        if (heap_release(tags, end, p, n, id) || heap_check(tags, end, p, n, id)) return 3;
        for (size_t i = 0; i < WIDTH; ++i)
            if (tags[i] != ((p <= i && i < p + n) ? 0 : before[i])) return 4;
        if (depth > 1) {
            int code = explore(tags, end, depth - 1);
            if (code) return code;
        }
        for (size_t count = 0; count <= end; ++count) {
            size_t want = gap(before, end, p, n, count);
            uint64_t words[WIDTH];
            uint8_t bytes[WIDTH];
            for (size_t i = 0; i < WIDTH; ++i) {
                tags[i] = before[i];
                words[i] = SIZE_MAX - 59 * i;
                bytes[i] = (uint8_t)(17 * i + 1);
            }
            if (heap_resize(tags, end, p, n, id, count) != want) return 5;
            for (size_t pass = 0; pass < 3; ++pass) {
                if (pass) {
                    for (size_t i = 0; i < WIDTH; ++i) tags[i] = before[i];
                    size_t q = pass == 1 ? heap_resize64(tags, end, words, end, p, n, id, count) :
                                           heap_resize8(tags, end, bytes, end, p, n, id, count);
                    if (q != want) return 6;
                }
                for (size_t i = 0; i < WIDTH; ++i) {
                    size_t next = before[i];
                    if (want && p <= i && i < p + n) next = 0;
                    if (want && (!i || (want <= i && i < want + count))) next = before[0] + 1;
                    if (tags[i] != next) return 7;
                    size_t source = want && want <= i && i < want + n && i < want + count ? p + i - want : i;
                    if (pass >= 1 && words[i] != SIZE_MAX - 59 * source) return 8;
                    if (pass >= 2 && bytes[i] != 17 * source + 1) return 9;
                }
            }
            if (want) {
                if (heap_check(tags, end, p, n, id) || !heap_check(tags, end, want, count, tags[0])) return 10;
                if (depth > 1) {
                    int code = explore(tags, end, depth - 1);
                    if (code) return code;
                }
            }
        }
    }
    for (size_t count = 0; count <= end; ++count) {
        size_t want = gap(before, end, 0, 0, count);
        for (size_t i = 0; i < WIDTH; ++i) tags[i] = before[i];
        if (heap_locate(tags, end, count) != want || heap_allocate(tags, end, count) != want) return 11;
        for (size_t i = 0; i < WIDTH; ++i) {
            size_t next = want && (!i || (want <= i && i < want + count)) ? before[0] + 1 : before[i];
            if (tags[i] != next) return 12;
        }
        if (want && depth > 1) {
            int code = explore(tags, end, depth - 1);
            if (code) return code;
        }
    }
    return 0;
}

static int pel_main(void) {
    for (size_t end = 1; end <= MAX_CELLS + 1; ++end) {
        uint64_t tags[WIDTH];
        for (size_t i = 0; i < WIDTH; ++i) tags[i] = i < end ? 0 : SIZE_MAX;
        int code = explore(tags, end, 4);
        if (code) return code;
    }
    uint64_t tags[] = {SIZE_MAX - 1, 0, 0};
    if (heap_allocate(tags, 3, SIZE_MAX) || heap_allocate(tags, 3, 2) != 1) return 13;
    if (heap_resize(tags, 3, 1, 2, SIZE_MAX, 1) || heap_release(tags, 3, 1, 1, SIZE_MAX)) return 14;
    if (heap_release(tags, 3, 2, 1, SIZE_MAX) || heap_release(tags, 3, 1, SIZE_MAX, SIZE_MAX)) return 15;
    if (heap_release(tags, 3, SIZE_MAX, 1, SIZE_MAX) || heap_release(tags, 3, 1, 2, 0)) return 16;
    uint64_t words[] = {0, 0, 0};
    uint8_t bytes[] = {0, 0, 0};
    if (heap_write64(tags, 3, words, 3, SIZE_MAX, 1, SIZE_MAX) != 1 ||
        heap_read64(tags, 3, words, 3, SIZE_MAX, 1, 0) != SIZE_MAX) return 21;
    if (heap_write8(tags, 3, bytes, 3, SIZE_MAX, 2, 255) != 1 ||
        heap_read8(tags, 3, bytes, 3, SIZE_MAX, 2, 0) != 255) return 22;
    if (!heap_release(tags, 3, 1, 2, SIZE_MAX) || heap_allocate(tags, 3, 1)) return 17;
    if (tags[0] != SIZE_MAX || tags[1] || tags[2]) return 18;
    if (heap_write64(tags, 3, words, 3, SIZE_MAX, 1, 1) ||
        heap_read64(tags, 3, words, 3, SIZE_MAX, 1, 33) != 33 || words[1] != SIZE_MAX) return 23;
    if (heap_write8(tags, 3, bytes, 3, SIZE_MAX, 2, 1) ||
        heap_read8(tags, 3, bytes, 3, SIZE_MAX, 2, 512) != 512 || bytes[2] != 255) return 24;
    uint64_t split[] = {3, 1, 1, 0, 1, 1};
    if (heap_check(split, 6, 1, 5, 1) || heap_release(split, 6, 1, 5, 1)) return 19;
    if (heap_resize(split, 6, 1, 5, 1, 4)) return 20;
    return 0;
}

#include "pel_main.h"
