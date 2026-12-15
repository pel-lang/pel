#include "batch.h"

enum operation { JOIN, PUSH_ALL, GATHER, WINDOW, GROW_BATCH, REPLACE_TAIL };

static uint64_t original(size_t j, size_t salt) {
    return (j + 3 * salt + 1) * UINT64_C(0x9e3779b97f4a7c15);
}

static int exercise(size_t id) {
    static const size_t limits[] = {0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 63, 64, 65, 255, 256, 257};
    size_t cap = limits[id % 16], len = limits[(id / 16) % 16];
    size_t prefix[] = {0, cap / 2, cap - (cap > 0), cap};
    size_t n = prefix[(id / 256) % 4];
    size_t cut = (id & 1) ? n : n / 2;
    size_t k = (id & 2) ? n : cap;
    size_t starts[] = {0, len / 2, len, SIZE_MAX};
    size_t start = starts[(id / 1024) % 4];
    size_t counts[] = {0, len - len / 2, cap - n, SIZE_MAX};
    size_t count = counts[(id / 4096) % 4];
    size_t a = 1 + (id & 15), b = 1 + ((id / 8) & 15);
    uint64_t words[288], src[288];
    uint8_t bytes[288], input[288];
    for (size_t j = 0; j < 288; ++j) {
        src[j] = original(j, id + 9);
        input[j] = (uint8_t)src[j];
    }
    for (int mode = JOIN; mode <= REPLACE_TAIL; ++mode) {
        for (size_t j = 0; j < 288; ++j) {
            words[j] = original(j, id);
            bytes[j] = (uint8_t)words[j];
        }
        int range = mode == GATHER || mode == WINDOW;
        size_t at = mode == REPLACE_TAIL ? cut : n;
        size_t from = range ? start : 0;
        size_t take = range ? count : len;
        int fits = from <= len && take <= len - from && take <= cap - at;
        size_t target = fits ? at + take : n;
        size_t got8, got64;
        switch (mode) {
            case JOIN:
                got8 = batch_join8(bytes + a, cap, n, input + b, len);
                got64 = batch_join64(words + a, cap, n, src + b, len);
                break;
            case PUSH_ALL:
                got8 = batch_push_all8(bytes + a, cap, n, input + b, len);
                got64 = batch_push_all64(words + a, cap, n, src + b, len);
                break;
            case GATHER:
                got8 = batch_gather8(bytes + a, cap, n, input + b, len, start, count);
                got64 = batch_gather64(words + a, cap, n, src + b, len, start, count);
                break;
            case WINDOW:
                got8 = batch_window8(bytes + a, cap, n, input + b, len, start, count);
                got64 = batch_window64(words + a, cap, n, src + b, len, start, count);
                break;
            case GROW_BATCH:
                got8 = batch_grow_batch8(bytes + a, cap, n, input + b, len, k);
                got64 = batch_grow_batch64(words + a, cap, n, src + b, len, k);
                break;
            case REPLACE_TAIL:
                got8 = batch_replace_tail8(bytes + a, cap, n, input + b, len, cut);
                got64 = batch_replace_tail64(words + a, cap, n, src + b, len, cut);
                break;
            default: return 1;
        }
        if (got8 != target || got64 != target) return 2;
        for (size_t j = 0; j < 288; ++j) {
            uint64_t wanted = fits && a + at <= j && j < a + target
                ? original(b + from + (j - a - at), id + 9) : original(j, id);
            if (words[j] != wanted || bytes[j] != (uint8_t)wanted) return 3;
            uint64_t before = original(j, id + 9);
            if (src[j] != before || input[j] != (uint8_t)before) return 4;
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
