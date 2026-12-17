#include "../access/access.h"
#include "guidance.h"

enum { FLOOR, SPLIT, QUOTIENT, ORDERED, BUCKET, STRIDE_FN, OFFSET, SELECT, EDGE, NARROW };
const operation jobs[] = {
    {"floor", 0, 0}, {"split", 0, 0}, {"quotient", 0, 0}, {"ordered", 0, 0}, {"bucket", 0, 0},
    {"stride", 0, 0}, {"offset", 0, 0}, {"select", 0, 0}, {"edge", 0, 0}, {"narrow", 0, 0}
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

typedef struct { size_t x, y, z; } args;

static size_t within(size_t v, size_t limit, size_t layout) {
    if (layout == 0) return 0;
    if (layout == 1) return limit;
    return v % (limit + 1);
}

static args selected(size_t id, const inputs *in) {
    size_t v = in->values[0], w = (v >> 17) ^ (v << 7), t = in->values[1];
    switch (id) {
        case FLOOR: return (args){v, w, t};
        case SPLIT: return (args){within(v, 255, t), 0, 0};
        case QUOTIENT: return (args){within(v, 1023, t), 1024 + within(w, SIZE_MAX - 1024, t), 0};
        case ORDERED: {
            size_t m = within(w, SIZE_MAX - 1, t);
            size_t d = t == 3 ? SIZE_MAX : m + 1;
            return (args){within(v, m, t), m, d};
        }
        case BUCKET: return (args){512 + within(v, 255, t), 0, 0};
        case STRIDE_FN: return (args){within(v, 203, t), within(w, 31, t), 0};
        case OFFSET: return (args){4 + within(v, 63, t), within(w, 4095, t), 0};
        case SELECT: return (args){within(v, 31, t), within(w, 31, t), (t & 1) ? v | 1 : 0};
        case EDGE: return (args){within(v, 256, t), 0, 0};
        case NARROW: return (args){t == 0 ? 0 : t == 1 ? SIZE_MAX : v, 0, 0};
        default: abort();
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (in->values[1] != layout) abort();
    args a = selected(id, in);
    switch (id) {
        case FLOOR: return a.x;
        case SPLIT: if (a.x <= 255) return a.x % 256; break;
        case QUOTIENT: if (a.x < 1024 && a.y >= 1024) return a.x / a.y; break;
        case ORDERED: if (a.x <= a.y && a.y < a.z) return a.x / a.z; break;
        case BUCKET: if (a.x >= 512 && a.x < 768) return a.x / 256; break;
        case STRIDE_FN: if (a.x <= 203 && a.y < 32) return (a.x * 5 + 7) % 1024 + a.y; break;
        case OFFSET: if (a.x >= 4 && a.x <= 67 && a.y < 4096) return a.y + (a.x - 4) % 64; break;
        case SELECT: if (a.x < 32 && a.y <= 31) return (a.z ? a.x : a.y) % 32; break;
        case EDGE: if (a.x <= 256) return a.x % 256; break;
        case NARROW: return a.x % 256;
    }
    abort();
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    args a = selected(id, in);
    size_t sum = 0;
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; i++) sum += bench_floor(a.x, a.y, a.z);
            break;
        case SPLIT:
            for (size_t i = 0; i < passes; i++) sum += guidance_split(a.x);
            break;
        case QUOTIENT:
            for (size_t i = 0; i < passes; i++) sum += guidance_quotient(a.x, a.y);
            break;
        case ORDERED:
            for (size_t i = 0; i < passes; i++) sum += guidance_ordered(a.x, a.y, a.z);
            break;
        case BUCKET:
            for (size_t i = 0; i < passes; i++) sum += guidance_bucket(a.x);
            break;
        case STRIDE_FN:
            for (size_t i = 0; i < passes; i++) sum += guidance_stride(a.x, a.y);
            break;
        case OFFSET:
            for (size_t i = 0; i < passes; i++) sum += guidance_offset(a.x, a.y);
            break;
        case SELECT:
            for (size_t i = 0; i < passes; i++) sum += guidance_select(a.x, a.y, a.z);
            break;
        case EDGE:
            for (size_t i = 0; i < passes; i++) sum += guidance_edge(a.x);
            break;
        case NARROW:
            for (size_t i = 0; i < passes; i++) sum += guidance_narrow(a.x);
            break;
        default: abort();
    }
    return sum;
}
