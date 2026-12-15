#include "access.h"
#include "resize.h"
#include <string.h>

enum { FLOOR, ADJUST8, ADJUST64, TAIL8, TAIL64, RELOCATE8, RELOCATE64, APPEND8, APPEND64, OBSERVE8, OBSERVE64 };

const operation jobs[] = {
    {"floor", 0, 0}, {"adjust8", 1, 0}, {"adjust64", 8, 0}, {"tail8", 1, 0},
    {"tail64", 8, 0}, {"relocate8", 1, 0}, {"relocate64", 8, 0}, {"append8", 1, 0},
    {"append64", 8, 0}, {"observe8", 1, 0}, {"observe64", 8, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return 2 * n + 24;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    if (id == TAIL8 || id == TAIL64) return 0;
    if (id == RELOCATE8 || id == RELOCATE64) return n * jobs[id].width;
    if (layout == 2 || (layout == 3 && (id == ADJUST8 || id == ADJUST64))) return 0;
    return n * jobs[id].width;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t n = in->n;
    size_t width = jobs[id].width;
    uint8_t *s = in->a + (layout % 2) * width;
    if (id == FLOOR) return n;
    if (id == RELOCATE8 || id == RELOCATE64) {
        size_t prefix = n + 1 + 2 * layout;
        for (size_t i = 0; i < n * width; ++i) s[i] = s[prefix * width + i];
        return n + 1;
    }
    if (id == TAIL8 || id == TAIL64 || id == ADJUST8 || id == ADJUST64) {
        if (layout == 3) return n - 1;
        if (layout == 2) return n;
        if (id == TAIL8 || id == TAIL64) return n + 1;
    }
    size_t observed = 0;
    memcpy(&observed, s, width);
    if (layout != 2) {
        for (size_t i = 0; i < n * width; ++i) s[(n + 1) * width + i] = s[i];
        if (id == APPEND8 || id == APPEND64) memcpy(s + (2 * n + 1) * width, in->values, width);
    }
    if (id == OBSERVE8 || id == OBSERVE64) return observed;
    return layout == 2 ? n : n + 1;
}

#define RUN(expr) \
    do { \
        size_t result = 0; \
        for (size_t i = 0; i < passes; ++i) result += (expr); \
        return result; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t n = in->n, layout = in->values[1];
    size_t extra = layout == 1 ? 7 : 0;
    size_t cap = 2 * n + (layout == 2 ? 1 : 2 + extra);
    size_t k = layout == 3 ? n - 1 : n + 1;
    size_t p = n + 1 + layout * 2;
    size_t tail = n + 3 + (layout == 2 ? 0 : 1 + extra);
    uint8_t *a = in->a + (layout & 1) * jobs[id].width;
    uint64_t *w = (uint64_t *)in->a + (layout & 1);
    switch (id) {
        case FLOOR: RUN(bench_floor(n, layout, cap));
        case ADJUST8: RUN(resize_adjust8(a, cap, n, k));
        case ADJUST64: RUN(resize_adjust64(w, cap, n, k));
        case TAIL8: RUN(resize_tail8(a, tail, 3, n, k));
        case TAIL64: RUN(resize_tail64(w, tail, 3, n, k));
        case RELOCATE8: RUN(resize_relocate8(a, p + n, p, n, n + 1));
        case RELOCATE64: RUN(resize_relocate64(w, p + n, p, n, n + 1));
        case APPEND8: RUN(resize_append8(a, cap, n, in->values[0] & 255));
        case APPEND64: RUN(resize_append64(w, cap, n, in->values[0]));
        case OBSERVE8: RUN(resize_observe8(a, cap, n));
        case OBSERVE64: RUN(resize_observe64(w, cap, n));
        default: abort();
    }
}
