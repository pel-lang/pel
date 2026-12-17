#include "../../access/access.h"
#include "rows.h"
#include <string.h>

enum { FLOOR, PUSH16, GET16, SET16, PUSH32, GET32, SET32 };
const operation jobs[] = {
    {"floor", 0, 0}, {"push16", 2, 0}, {"get16", 2, 0}, {"set16", 2, 0},
    {"push32", 4, 0}, {"get32", 4, 0}, {"set32", 4, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    return n + layout + 8;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)n;
    if (layout == 3 && (id == PUSH16 || id == PUSH32)) return 0;
    return jobs[id].width;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (id == FLOOR) return layout;
    size_t i = layout + (layout > 1);
    size_t size = jobs[id].width;
    uint8_t *page = in->a + layout + i * size;
    uint8_t *value = in->b + 3 - layout;
    if (id == GET16 || id == GET32) {
        memcpy(value, page, size);
        return size;
    }
    if (id == SET16 || id == SET32) {
        memcpy(page, value, size);
        return size;
    }
    if (layout == 3) return i;
    memcpy(page, value, size);
    return i + 1;
}

#define RUN(expr) \
    do { \
        size_t total = 0; \
        for (size_t pass = 0; pass < passes; ++pass) total += (expr); \
        return total; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1], i = layout + (layout > 1), size = jobs[id].width;
    size_t n = (i + 1) * size;
    uint8_t *a = in->a + layout, *b = in->b + 3 - layout;
    switch (id) {
        case FLOOR: RUN(bench_floor(layout, n, i));
        case PUSH16: RUN(rows_push16(a, n - (layout == 3), i, b, size));
        case PUSH32: RUN(rows_push32(a, n - (layout == 3), i, b, size));
        case GET16: RUN(rows_get16(a, n, i, b, size + layout));
        case GET32: RUN(rows_get32(a, n, i, b, size + layout));
        case SET16: RUN(rows_set16(a, n, i, b, size));
        case SET32: RUN(rows_set32(a, n, i, b, size));
        default: abort();
    }
}
