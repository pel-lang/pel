#include "../access/access.h"
#include "views.h"
#include <string.h>

enum { FLOOR, EXTRACT, LENGTH, LIMIT, PATCH, PUT16, REPLACE };

const operation jobs[] = {
    {"floor", 0, 0}, {"extract", 1, 0}, {"length", 0, 0}, {"limit", 1, 0},
    {"patch", 2, 0}, {"put16", 2, 0}, {"replace", 16, 0}
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)n;
    (void)layout;
    return 1024;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)layout;
    return n * jobs[id].width;
}

typedef struct { size_t len, at, count; } region;

static region select_region(size_t layout) {
    switch (layout) {
        case 0: return (region){2, 0, 1};
        case 1: return (region){37, 1, 36};
        case 2: return (region){64, 62, 2};
        case 3: return (region){1024, 255, 256};
        default: abort();
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    region r = select_region(layout);
    size_t v = in->values[0];
    if (in->values[1] != layout || r.at + r.count > r.len || r.at + 2 > r.len) abort();
    switch (id) {
        case FLOOR: return v;
        case EXTRACT: return in->a[r.at + r.count - 1];
        case LENGTH: return r.count;
        case LIMIT: return in->a[r.count - 1];
        case PATCH: return in->a[r.at] = (uint8_t)v;
        case PUT16:
            in->a[r.at] = (uint8_t)v;
            in->a[r.at + 1] = (uint8_t)(v >> 8);
            return r.at + 2;
        case REPLACE:
            memcpy(in->a + 8 * r.at, &v, sizeof(v));
            return v;
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    region r = select_region(in->values[1]);
    size_t v = in->values[0], sum = 0;
    uint8_t *s = in->a;
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; ++i) sum += bench_floor(v, r.at, r.count);
            break;
        case EXTRACT:
            for (size_t i = 0; i < passes; ++i) sum += views_extract(s, r.len, r.at, r.count);
            break;
        case LENGTH:
            for (size_t i = 0; i < passes; ++i) sum += views_length(s, r.len, r.at, r.count);
            break;
        case LIMIT:
            for (size_t i = 0; i < passes; ++i) sum += views_limit(s, r.len, in->b, r.count);
            break;
        case PATCH:
            sum = (size_t)(uint8_t)v - s[r.at];
            for (size_t i = 0; i < passes; ++i) sum += views_patch(s, r.len, r.at, r.count, v);
            break;
        case PUT16:
            for (size_t i = 0; i < passes; ++i) sum += views_put16(s, r.len, r.at, v);
            break;
        case REPLACE: {
            size_t before;
            memcpy(&before, s + 8 * r.at, sizeof(before));
            sum = v - before;
            for (size_t i = 0; i < passes; ++i) sum += views_replace((uint64_t *)s, r.len, r.at, v);
            break;
        }
        default: abort();
    }
    return sum;
}
