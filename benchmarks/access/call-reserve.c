#include "access.h"
#include "reserve.h"
#include <string.h>

enum { FLOOR, APPEND8, APPEND64, EXTEND8, EXTEND64, INSERT8, INSERT64, RESERVE8, RESERVE64 };

const operation jobs[] = {
    {"floor", 0, 0}, {"append8", 1, 0}, {"append64", 8, 0}, {"extend8", 1, 0}, {"extend64", 8, 0},
    {"insert8", 1, 0}, {"insert64", 8, 0}, {"reserve8", 1, 0}, {"reserve64", 8, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return 2 * n + 16;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    if (layout >= 2 && id != INSERT8 && id != INSERT64) return 0;
    return n * jobs[id].width;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t width = jobs[id].width, n = in->n;
    if (id == FLOOR) return n;
    uint8_t *s = in->a + width * (layout & 1);
    if (id < INSERT8) {
        if (layout >= 2) return n;
        size_t at = layout == 0 ? 0 : 3;
        for (size_t i = 0; i < n; ++i) {
            const uint8_t *item = id < EXTEND8 ? in->b + (i + 1) * width : (const uint8_t *)in->values;
            memcpy(s + (at + i) * width, item, width);
        }
        return at + n;
    }
    size_t k = n + layout;
    if (id >= RESERVE8 && layout >= 2) return k;
    for (size_t i = 0; i < n * width; ++i) s[(k + 1) * width + i] = s[i];
    if (id >= RESERVE8) return k + 1 + 4 * layout;
    memcpy(s + (k + 1 + n) * width, in->values, width);
    return n + 1;
}

#define RUN(expr) \
    do { \
        size_t result = 0; \
        for (size_t i = 0; i < passes; ++i) result += (expr); \
        return result; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1], n = in->n;
    size_t prefix = layout == 0 ? 0 : layout == 1 ? 3 : n;
    size_t amount = layout < 2 ? n : 0;
    size_t cap = prefix + amount + (layout == 0 || layout == 3 ? 4 : 0);
    size_t prior = prefix + (layout == 1 ? n / 2 : 0);
    size_t count = layout == 3 ? 0 : layout == 1 ? n + 1 : n;
    size_t k = n + layout, space = 2 * n + 13;
    size_t grow = k + 1 + 4 * (layout & 1);
    size_t request = layout == 3 ? SIZE_MAX : layout == 2 ? k : grow;
    size_t value = in->values[0];
    uint8_t *a = in->a + (layout & 1);
    uint64_t *w = (uint64_t *)in->a + (layout & 1);
    switch (id) {
        case FLOOR: RUN(bench_floor(n, layout, cap));
        case APPEND8: RUN(reserve_append8(a, cap, prefix, prior, in->b + 1, count));
        case APPEND64: RUN(reserve_append64(w, cap, prefix, prior, (uint64_t *)in->b + 1, count));
        case EXTEND8: RUN(reserve_extend8(a, cap, prefix, prior, prefix + amount, (uint8_t)value));
        case EXTEND64: RUN(reserve_extend64(w, cap, prefix, prior, prefix + amount, value));
        case INSERT8: RUN(reserve_insert8(a, space, n, k, grow, (uint8_t)value));
        case INSERT64: RUN(reserve_insert64(w, space, n, k, grow, value));
        case RESERVE8: RUN(reserve_reserve8(a, space, n, k, request));
        case RESERVE64: RUN(reserve_reserve64(w, space, n, k, request));
        default: abort();
    }
}
