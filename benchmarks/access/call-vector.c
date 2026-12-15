#include "access.h"
#include "vector.h"
#include <string.h>

enum { FLOOR, PUSH8, PUSH64, TRUNCATE8, TRUNCATE64, RESERVE8, RESERVE64, RELOCATE8, RELOCATE64, EXTEND8, EXTEND64 };

const operation jobs[] = {
    {"floor", 0, 0}, {"push8", 1, 0}, {"push64", 8, 0}, {"truncate8", 1, 0},
    {"truncate64", 8, 0}, {"reserve8", 1, 0}, {"reserve64", 8, 0}, {"relocate8", 1, 0},
    {"relocate64", 8, 0}, {"extend8", 1, 0}, {"extend64", 8, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return 2 * n + 24;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    if (id < RELOCATE8 || layout >= 2) return 0;
    return n * jobs[id].width;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t n = in->n, width = jobs[id].width;
    size_t spare[] = {0, 1, 0, 7};
    size_t k = n + spare[layout];
    uint8_t *s = in->a + (layout % 2) * width;
    if (id == FLOOR) return n;
    if (id == PUSH8 || id == PUSH64) {
        if (!spare[layout]) return n;
        memcpy(s + n * width, in->values, width);
        return n + 1;
    }
    if (id == TRUNCATE8 || id == TRUNCATE64) return layout == 0 ? n - 1 : n;
    if (id == RESERVE8 || id == RESERVE64) return layout == 1 ? n + 2 : n;
    if (layout <= 1) {
        size_t start = (k + 1) * width;
        for (size_t i = 0; i < n * width; ++i) s[start + i] = s[i];
        if (id == EXTEND8 || id == EXTEND64) memcpy(s + start + n * width, in->values, width);
    }
    if (id == RELOCATE8 || id == RELOCATE64) return k + (layout <= 1);
    return n + (layout <= 1);
}

#define RUN(expr) \
    do { \
        size_t result = 0; \
        for (size_t i = 0; i < passes; ++i) result += (expr); \
        return result; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t n = in->n, layout = in->values[1];
    size_t k = n + (layout == 1 ? 1 : layout == 3 ? 7 : 0);
    size_t cap = layout == 3 ? k + 1 : 2 * k + (layout == 0 ? 2 : layout == 1 ? 9 : 1);
    size_t m = layout == 0 ? n - 1 : layout == 1 ? k + 1 : layout == 2 ? cap + 1 : n;
    uint8_t *a = in->a + (layout & 1) * jobs[id].width;
    uint64_t *w = (uint64_t *)in->a + (layout & 1);
    switch (id) {
        case FLOOR: RUN(bench_floor(n, layout, cap));
        case PUSH8: RUN(vector_push8(a, cap, n, k, in->values[0] & 255));
        case PUSH64: RUN(vector_push64(w, cap, n, k, in->values[0]));
        case TRUNCATE8: RUN(vector_truncate8(a, cap, n, k, m));
        case TRUNCATE64: RUN(vector_truncate64(w, cap, n, k, m));
        case RESERVE8: RUN(vector_reserve8(a, cap, n, k, m));
        case RESERVE64: RUN(vector_reserve64(w, cap, n, k, m));
        case RELOCATE8: RUN(vector_relocate8(a, cap, n, k));
        case RELOCATE64: RUN(vector_relocate64(w, cap, n, k));
        case EXTEND8: RUN(vector_extend8(a, cap, n, k, in->values[0] & 255));
        case EXTEND64: RUN(vector_extend64(w, cap, n, k, in->values[0]));
        default: abort();
    }
}
