#include "../access/access.h"
#include "returns.h"

enum { FLOOR, REDUCE, NARROW, BUCKET, PAIR };

const operation jobs[] = {
    {"floor", 0, 0}, {"reduce", 0, 0}, {"narrow", 0, 0}, {"bucket", 0, 0}, {"pair", 0, 0}
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)id;
    (void)n;
    (void)layout;
    return 0;
}

typedef struct { size_t x, y; } args;

static args selected(const inputs *in) {
    const size_t v = in->values[0];
    switch (in->values[1]) {
        case 0: return (args){0, 1};
        case 1: return (args){255, 256};
        case 2: return (args){SIZE_MAX, SIZE_MAX};
        case 3: return (args){v, (v >> 11) ^ (v << 5)};
        default: abort();
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (in->values[1] != layout) abort();
    args a = selected(in);
    switch (id) {
        case FLOOR: return a.x;
        case REDUCE:
        case NARROW: return a.x & 255;
        case BUCKET: return 0;
        case PAIR: return (a.x & 255) + (a.y & 255);
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    args a = selected(in);
    size_t sum = 0;
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; ++i) sum += bench_floor(a.x, a.y, 0);
            break;
        case REDUCE:
            for (size_t i = 0; i < passes; ++i) sum += returns_reduce(a.x);
            break;
        case NARROW:
            for (size_t i = 0; i < passes; ++i) sum += returns_narrow(a.x);
            break;
        case BUCKET:
            for (size_t i = 0; i < passes; ++i) sum += returns_bucket(a.x);
            break;
        case PAIR:
            for (size_t i = 0; i < passes; ++i) sum += returns_pair(a.x, a.y);
            break;
        default: abort();
    }
    return sum;
}
