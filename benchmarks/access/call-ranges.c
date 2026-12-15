#include "access.h"
#include "ranges.h"
#include <string.h>

enum { FLOOR, FROM8, FROM64, WITHIN8, WITHIN64, FILL8, FILL64 };

const operation jobs[] = {
    {"floor", 0, 0}, {"from8", 1, 0}, {"from64", 8, 0}, {"within8", 1, 0},
    {"within64", 8, 0}, {"fill8", 1, 0}, {"fill64", 8, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    size_t delta = layout < 2 ? (n + 1) / 2 : (n + 15) / 16 * 8;
    return n + delta + 2;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)layout;
    return jobs[id].width * n;
}

size_t reference(size_t id, inputs *in, size_t direction) {
    size_t n = in->n, width = jobs[id].width;
    size_t half = (n + 1) / 2;
    size_t begin = direction < 2 ? 1 : 0;
    size_t end = direction < 2 ? 1 + half : (half + 7) / 8 * 8;
    size_t src = direction % 2 ? end : begin, dst = direction % 2 ? begin : end;
    if (id == FLOOR) return n;
    const uint8_t *source = id == FROM8 || id == FROM64 ? in->b : in->a;
    uint8_t *saved = malloc(n * width);
    if (!saved) abort();
    for (size_t i = 0; i < n; ++i) {
        const uint8_t *where = id == FILL8 || id == FILL64
                                   ? (const uint8_t *)in->values
                                   : source + (src + i) * width;
        memcpy(saved + i * width, where, width);
    }
    memcpy(in->a + dst * width, saved, n * width);
    free(saved);
    return n;
}

#define RUN(expr) \
    do { \
        size_t sum = 0; \
        for (size_t i = 0; i < passes; ++i) sum += (expr); \
        return sum; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t n = in->n, layout = in->values[1];
    size_t delta = layout & 2 ? ((n + 15) >> 4) * 8 : (n + 1) / 2;
    size_t first = layout & 2 ? 0 : 1;
    size_t src = first + (layout & 1) * delta, dst = first + (1 - (layout & 1)) * delta;
    size_t m = n + delta + 2;
    uint8_t *a = in->a;
    uint64_t *words = (uint64_t *)a;
    switch (id) {
        case FLOOR: RUN(bench_floor(n, src, dst));
        case FROM8: RUN(ranges_from8(in->b, m, src, a, m, dst, n));
        case FROM64: RUN(ranges_from64((const uint64_t *)in->b, m, src, words, m, dst, n));
        case WITHIN8: RUN(ranges_within8(a, m, src, dst, n));
        case WITHIN64: RUN(ranges_within64(words, m, src, dst, n));
        case FILL8: RUN(ranges_fill8(a, m, dst, n, in->values[0] & 255u));
        case FILL64: RUN(ranges_fill64(words, m, dst, n, in->values[0]));
        default: abort();
    }
}
