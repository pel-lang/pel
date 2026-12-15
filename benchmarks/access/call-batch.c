#include "access.h"
#include "batch.h"
#include <string.h>

enum { FLOOR, JOIN8, JOIN64, PUSH_ALL8, PUSH_ALL64, GATHER8, GATHER64, WINDOW8, WINDOW64, GROW_BATCH8, GROW_BATCH64, REPLACE_TAIL8, REPLACE_TAIL64 };

const operation jobs[] = {
    {"floor", 0, 0},
    {"join8", 1, 0}, {"join64", 8, 0},
    {"push_all8", 1, 0}, {"push_all64", 8, 0},
    {"gather8", 1, 0}, {"gather64", 8, 0},
    {"window8", 1, 0}, {"window64", 8, 0},
    {"grow_batch8", 1, 0}, {"grow_batch64", 8, 0},
    {"replace_tail8", 1, 0}, {"replace_tail64", 8, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n + 16;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    return layout < 2 ? n * jobs[id].width : 0;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t n = in->n, width = jobs[id].width;
    if (id == FLOOR) return n;
    size_t at = layout == 0 ? 0 : 3;
    if (layout >= 2) return at + (layout == 2 && id >= REPLACE_TAIL8 ? n / 2 : 0);
    size_t from = 1;
    if (id >= GATHER8 && id <= WINDOW64) from += layout + 1;
    uint8_t *dst = in->a + (at + layout) * width;
    for (size_t i = 0; i < n * width; ++i) dst[i] = in->b[from * width + i];
    return at + n;
}

#define RUN(expr) \
    do { \
        size_t result = 0; \
        for (size_t i = 0; i < passes; ++i) result += (expr); \
        return result; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1], n = in->n;
    size_t prefix = layout == 0 ? 0 : 3;
    size_t length = layout == 3 ? 0 : n;
    size_t cap = prefix + (layout == 2 ? n - 1 : n) + (layout == 0 ? 4 : 0);
    size_t prior = prefix + (layout == 3 ? 1 : n / 2);
    size_t reserved = layout == 1 ? cap : prefix;
    size_t window_cap = prefix + n;
    size_t start = layout == 2 ? SIZE_MAX : (layout & 1) + 1;
    size_t count = layout == 3 ? SIZE_MAX : n;
    uint8_t *a = in->a + (layout & 1);
    uint64_t *w = (uint64_t *)in->a + (layout & 1);
    switch (id) {
        case FLOOR: RUN(bench_floor(n, layout, cap));
        case JOIN8: RUN(batch_join8(a, cap, prefix, in->b + 1, length));
        case JOIN64: RUN(batch_join64(w, cap, prefix, (const uint64_t *)in->b + 1, length));
        case PUSH_ALL8: RUN(batch_push_all8(a, cap, prefix, in->b + 1, length));
        case PUSH_ALL64: RUN(batch_push_all64(w, cap, prefix, (const uint64_t *)in->b + 1, length));
        case GATHER8: RUN(batch_gather8(a, window_cap, prefix, in->b + 1, n + 2, start, count));
        case GATHER64: RUN(batch_gather64(w, window_cap, prefix, (const uint64_t *)in->b + 1, n + 2, start, count));
        case WINDOW8: RUN(batch_window8(a, window_cap, prefix, in->b + 1, n + 2, start, count));
        case WINDOW64: RUN(batch_window64(w, window_cap, prefix, (const uint64_t *)in->b + 1, n + 2, start, count));
        case GROW_BATCH8: RUN(batch_grow_batch8(a, cap, prefix, in->b + 1, length, reserved));
        case GROW_BATCH64: RUN(batch_grow_batch64(w, cap, prefix, (const uint64_t *)in->b + 1, length, reserved));
        case REPLACE_TAIL8: RUN(batch_replace_tail8(a, cap, prior, in->b + 1, length, prefix));
        case REPLACE_TAIL64: RUN(batch_replace_tail64(w, cap, prior, (const uint64_t *)in->b + 1, length, prefix));
        default: abort();
    }
}
