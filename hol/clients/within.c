#include "within.h"

enum operation { EXTEND_RANGE, COPY_RANGE, GROW_RANGE, REPLACE_RANGE, REPEAT_PREFIX };

static uint64_t sample(size_t index, size_t id) {
    return (index + 5 * id + 1) * UINT64_C(0x9e3779b97f4a7c15);
}

static int exercise(size_t id) {
    static const size_t limits[] = {0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 63, 64, 65, 255, 256, 257};
    size_t cap = limits[id % 16];
    size_t lengths[] = {0, cap > 0, cap / 4, cap / 2, (cap + 1) / 2, cap * 3 / 4, cap - (cap > 0), cap};
    size_t n = lengths[(id / 16) % 8];
    size_t starts[] = {0, 1, n / 2, n - (n > 0), n, n + 1, SIZE_MAX - 1, SIZE_MAX};
    size_t start = starts[(id / 128) % 8];
    size_t counts[] = {0, 1, n / 2, n, cap - n, n > start ? n - start : 0, SIZE_MAX - 1, SIZE_MAX};
    size_t count = counts[(id / 1024) % 8];
    size_t cut = (id / 8192) ? n / 2 : n;
    size_t limit = n + (cap - n) * (id % 3) / 2;
    size_t base = 1 + (id * 43) % 29;
    for (int op = EXTEND_RANGE; op <= REPEAT_PREFIX; ++op) {
        uint8_t bytes[288];
        uint64_t words[288];
        for (size_t j = 0; j < 288; ++j) {
            words[j] = sample(j, id);
            bytes[j] = (uint8_t)words[j];
        }
        size_t at = op == REPLACE_RANGE ? cut : n;
        size_t from = op == REPEAT_PREFIX ? 0 : start;
        size_t take = op == REPEAT_PREFIX ? n : count;
        int fits = from <= at && take <= at - from && take <= cap - at;
        size_t result = fits ? at + take : n;
        size_t got8, got64;
        switch (op) {
            case EXTEND_RANGE:
                got8 = within_extend_range8(bytes + base, cap, n, start, count);
                got64 = within_extend_range64(words + base, cap, n, start, count);
                break;
            case COPY_RANGE:
                got8 = within_copy_range8(bytes + base, cap, n, start, count);
                got64 = within_copy_range64(words + base, cap, n, start, count);
                break;
            case GROW_RANGE:
                got8 = within_grow_range8(bytes + base, cap, n, start, count, limit);
                got64 = within_grow_range64(words + base, cap, n, start, count, limit);
                break;
            case REPLACE_RANGE:
                got8 = within_replace_range8(bytes + base, cap, n, start, count, cut);
                got64 = within_replace_range64(words + base, cap, n, start, count, cut);
                break;
            case REPEAT_PREFIX:
                got8 = within_repeat_prefix8(bytes + base, cap, n);
                got64 = within_repeat_prefix64(words + base, cap, n);
                break;
            default: return 1;
        }
        if (got8 != result || got64 != result) return 2 + op;
        for (size_t j = 0; j < 288; ++j) {
            size_t source = fits && j >= base + at && j < base + result ? base + from + (j - base - at) : j;
            uint64_t expected = sample(source, id);
            if (words[j] != expected) return 10 + op;
            if (bytes[j] != (uint8_t)expected) return 20 + op;
        }
    }
    return 0;
}

static int pel_main(void) {
    for (size_t i = 0; i < 16384; ++i) {
        int error = exercise(i);
        if (error) return error;
    }
    return 0;
}

#include "pel_main.h"
