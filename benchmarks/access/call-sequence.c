#include "access.h"
#include "sequence.h"
#include <string.h>

enum { FLOOR, APPEND8, APPEND64, FILL8, FILL64, REPLACE8, REPLACE64, STRIP8, STRIP64 };

const operation jobs[] = {
    {"floor", 0, 0}, {"append8", 1, 0}, {"append64", 8, 0}, {"fill8", 1, 0}, {"fill64", 8, 0},
    {"replace8", 1, 0}, {"replace64", 8, 0}, {"strip8", 1, 0}, {"strip64", 8, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n + 16;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    if (layout >= 2 || id == REPLACE8 || id == REPLACE64) return 0;
    return n * jobs[id].width;
}

static void suffix(const inputs *in, size_t width, size_t layout) {
    size_t value = in->values[0];
    uint8_t *p = in->a + (layout & 1) * width;
    for (size_t i = 0; i < in->n; ++i) memcpy(p + i * width, &value, width);
    if (layout == 2) p[(in->n - 1) * width] ^= 1;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t width = jobs[id].width, n = in->n;
    if (id == FLOOR) return n;
    uint8_t *s = in->a + width * (layout & 1);
    if (id >= STRIP8) {
        suffix(in, width, layout);
        return layout == 2 ? n : 0;
    }
    if (id >= REPLACE8) {
        if (layout == 2 || layout == 3) return n;
        size_t pos = layout == 0 ? n / 2 : n;
        memcpy(s + pos * width, in->values, width);
        return pos + 1;
    }
    if (layout > 1) return n;
    size_t at = layout == 0 ? 0 : 3;
    for (size_t i = 0; i < n; ++i) {
        if (id < FILL8) {
            for (size_t j = 0; j < width; ++j) s[(at + i) * width + j] = in->b[(i + 1) * width + j];
        } else {
            memcpy(s + (at + i) * width, in->values, width);
        }
    }
    return n + at;
}

#define RUN(expr) \
    do { \
        size_t result = 0; \
        for (size_t i = 0; i < passes; ++i) result += (expr); \
        return result; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1] & 3, n = in->n, cap = n + 8;
    size_t prefix = layout == 0 ? 0 : layout == 1 ? 3 : n;
    size_t limit = n + (layout == 1 ? 3 : 0);
    size_t count = layout == 3 ? 0 : layout == 1 ? n + 3 : n;
    size_t cut = layout == 0 ? n / 2 : layout == 2 ? SIZE_MAX : n;
    size_t k = layout == 3 ? n : n + 1;
    size_t length = layout == 3 ? 0 : n;
    size_t value = in->values[0];
    uint8_t *a = in->a + (layout & 1);
    uint64_t *w = (uint64_t *)in->a + (layout & 1);
    if (id >= STRIP8 && in->values[1] < 4) {
        suffix(in, jobs[id].width, layout);
        in->values[1] += 4;
    }
    switch (id) {
        case FLOOR: RUN(bench_floor(n, layout, cap));
        case APPEND8: RUN(sequence_append8(a, cap, prefix, limit, in->b + 1, count));
        case APPEND64: RUN(sequence_append64(w, cap, prefix, limit, (uint64_t *)in->b + 1, count));
        case FILL8: RUN(sequence_fill8(a, cap, prefix, limit, (uint8_t)value));
        case FILL64: RUN(sequence_fill64(w, cap, prefix, limit, value));
        case REPLACE8: RUN(sequence_replace8(a, cap, n, k, cut, (uint8_t)value));
        case REPLACE64: RUN(sequence_replace64(w, cap, n, k, cut, value));
        case STRIP8: RUN(sequence_strip8(a, cap, length, (uint8_t)value));
        case STRIP64: RUN(sequence_strip64(w, cap, length, value));
        default: abort();
    }
}
