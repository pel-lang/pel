#include "../access/access.h"
#include "propagate.h"
#include <string.h>

enum { FLOOR, CONSUME, PAIR64, PAIR8, CAP = 257 };

const operation jobs[] = {
    {"floor", 0, 0}, {"consume", 2, 0}, {"pair64", 16, 0}, {"pair8", 2, 0}
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)n;
    (void)layout;
    return CAP;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)layout;
    return n * jobs[id].width;
}

typedef struct { size_t used, scratch, at; } region;

static region select_region(size_t layout) {
    switch (layout) {
        case 0: return (region){CAP, 0, 0};
        case 1: return (region){CAP - 1, 1, CAP + 1};
        case 2: return (region){0, 1, 0};
        case 3: return (region){CAP - 2, 32, CAP - 3};
        default: abort();
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    region r = select_region(layout);
    size_t v = in->values[0], n = r.used;
    uint64_t pair[] = {v, ~v};
    if (in->values[1] != layout) abort();
    if (id == FLOOR) return v;
    if (id == CONSUME) {
        if (!r.scratch) return SIZE_MAX;
        if (r.at >= CAP) return r.at;
        in->a[r.at] = in->b[0];
        in->b[0] = 0;
        return CAP;
    }
    for (size_t i = 0; i < 2; ++i) {
        if (n == CAP) return i == 0 ? 0 : SIZE_MAX;
        if (id == PAIR8) in->a[n] = (uint8_t)pair[i];
        else if (id == PAIR64) memcpy(in->a + 8 * n, pair + i, sizeof(*pair));
        else abort();
        ++n;
    }
    return n;
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    region r = select_region(in->values[1]);
    size_t v = in->values[0], sum = 0;
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; ++i) sum += bench_floor(v, r.used, r.at);
            break;
        case CONSUME:
            for (size_t i = 0; i < passes; ++i) sum += propagate_consume(in->a, CAP, CAP, in->b, r.scratch, r.at);
            break;
        case PAIR64:
            for (size_t i = 0; i < passes; ++i) sum += propagate_pair64((uint64_t *)in->a, CAP, r.used, v, ~v, SIZE_MAX);
            break;
        case PAIR8:
            for (size_t i = 0; i < passes; ++i) sum += propagate_pair8(in->a, CAP, r.used, (uint8_t)v, (uint8_t)~v, SIZE_MAX);
            break;
        default: abort();
    }
    return sum;
}
