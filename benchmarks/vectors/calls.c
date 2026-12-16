#include "../access/access.h"
#include "vectors.h"
#include <string.h>

enum { FLOOR, PUSH8, POP64, SET8, GET64, EXTEND8, EXTEND64, RESERVE8, RESERVE64 };
const operation jobs[] = {{"floor", 0, 0}, {"push8", 1, 0}, {"pop64", 8, 0}, {"set8", 1, 0},
                          {"get64", 8, 0}, {"extend8", 1, 0}, {"extend64", 8, 0},
                          {"reserve8", 1, 0}, {"reserve64", 8, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return 2 * n + 24;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    return id >= EXTEND8 && layout < 2 ? n * jobs[id].width : 0;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t n = in->n, width = jobs[id].width, offset = layout & 1;
    if (id == FLOOR) return n;
    if (layout >= 2) {
        if (id == POP64) return 0;
        if (id == EXTEND8 || id == EXTEND64) return 3;
        return n;
    }
    uint8_t *p = in->a + offset * width;
    size_t i = layout == 0 ? n / 2 : n - 1;
    switch (id) {
        case PUSH8:
            p[n] = (uint8_t)in->values[0];
            return n + 1;
        case POP64:
            memcpy(p + width * (n + 1), p + width * (n - 1), width);
            return n - 1;
        case SET8:
            p[i] = (uint8_t)in->values[0];
            return n;
        case GET64:
            memcpy(p + width * (n + 1), p + width * i, width);
            return n;
        case EXTEND8:
        case EXTEND64:
            memcpy(p + width * 3, in->b + offset * width, n * width);
            return n + 3;
        case RESERVE8:
        case RESERVE64:
            memcpy(p + width * (offset + n + 1), p + width * offset, n * width);
            return n + 1;
        default:
            abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t n = in->n, layout = in->values[1], offset = layout & 1;
    size_t index = layout == 3 ? SIZE_MAX : layout == 2 ? n : layout == 1 ? n - 1 : n / 2;
    size_t m = layout == 3 ? SIZE_MAX : n + 1;
    size_t start = n, cap = n + 1, end = n;
    if (id == PUSH8) {
        if (layout >= 2) cap = n;
        else end += 1;
    } else if (id == POP64) {
        if (layout >= 2) start = end = 0;
        else end -= 1;
    } else if (id == EXTEND8 || id == EXTEND64) {
        start = 3;
        cap = start + n + (layout == 0 ? 7 : 0);
        if (layout >= 2) cap = layout == 2 ? cap - 1 : start;
        end = start + (layout < 2 ? n : 0);
    } else if (id >= RESERVE8) {
        start = offset + n + (layout != 3);
        cap = start + n + (layout == 0 ? 7 : layout == 1);
        end = start + (layout < 2 ? m : 0);
    }
    size_t sum = 0;
    uint8_t *bytes = in->a + offset;
    uint64_t *words = (uint64_t *)in->a + offset;
    Bytes b = {bytes, start, cap};
    Words w = {words, start, cap};
    size_t x = (uint8_t)in->values[0];
    switch (id) {
        case FLOOR:
            for (size_t j = 0; j < passes; ++j) sum += bench_floor(n, cap, m);
            break;
        case PUSH8:
            for (size_t j = 0; j < passes; ++j) {
                b.len = start;
                sum += vectors_push8(&b, x);
            }
            break;
        case POP64:
            for (size_t j = 0; j < passes; ++j) {
                w.len = start;
                sum += vectors_pop64(&w, words + n + 1, 1);
            }
            break;
        case SET8:
            for (size_t j = 0; j < passes; ++j) sum += vectors_set8(&b, index, x);
            break;
        case GET64:
            for (size_t j = 0; j < passes; ++j) sum += vectors_get64(&w, index, words + n + 1, 1);
            break;
        case EXTEND8:
            for (size_t j = 0; j < passes; ++j) {
                b.len = start;
                sum += vectors_extend8(&b, in->b + offset, n);
            }
            break;
        case EXTEND64:
            for (size_t j = 0; j < passes; ++j) {
                w.len = start;
                sum += vectors_extend64(&w, (uint64_t *)in->b + offset, n);
            }
            break;
        case RESERVE8:
            for (size_t j = 0; j < passes; ++j) {
                b.len = start;
                sum += vectors_reserve8(&b, offset, n, n, m);
            }
            break;
        case RESERVE64:
            for (size_t j = 0; j < passes; ++j) {
                w.len = start;
                sum += vectors_reserve64(&w, offset, n, n, m);
            }
            break;
        default:
            abort();
    }
    if (b.data != bytes || w.data != words || b.cap != cap || w.cap != cap ||
        (jobs[id].width == 8 ? w.len : b.len) != end) abort();
    return sum;
}
