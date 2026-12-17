#include "../access/access.h"
#include "decisions.h"

enum {
    FLOOR, INDEX, INDEX_EDGE, WITHIN, WITHIN_EDGE, SORTED, CLAMPED, EQUAL, LOWER,
    AFTER, NONZERO, BUCKET, BUMP, DIFFERENT, REGION, REGION_EDGE, FIXED
};
const operation jobs[] = {
    {"floor", 0, 0}, {"index", 0, 0}, {"index_edge", 0, 0}, {"within", 0, 0},
    {"within_edge", 0, 0}, {"sorted", 0, 0}, {"clamped", 0, 0}, {"equal", 0, 0},
    {"lower", 0, 0}, {"after", 0, 0}, {"nonzero", 0, 0}, {"bucket", 0, 0},
    {"bump", 0, 0}, {"different", 0, 0}, {"region", 0, 0}, {"region_edge", 0, 0},
    {"fixed", 0, 0},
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

static args selected(size_t id, const inputs *in) {
    size_t v = in->values[0], w = (v >> 17) ^ (v << 7), t = in->values[1];
    size_t byte = v & 255;
    size_t d = w ? w : 1;
    switch (id) {
        case FLOOR: return (args){v, w, t};
        case INDEX: case BUMP:
            if (t == 0) return (args){255, 256, 0};
            if (t == 1) return (args){256, 256, 0};
            return (args){t == 2 ? byte : v, w % 257, 0};
        case INDEX_EDGE:
            if (t == 0) return (args){256, 257, 0};
            if (t == 1) return (args){257, 257, 0};
            return (args){t == 2 ? byte : v, w % 258, 0};
        case WITHIN: case WITHIN_EDGE:
            return (args){t == 0 ? d - 1 : t == 1 ? d : t == 2 ? v : SIZE_MAX, d, 0};
        case SORTED:
            return (args){t == 0 ? d - 1 : t == 1 ? d : t == 2 ? v : SIZE_MAX, d - 1, d};
        case CLAMPED: case EQUAL: case DIFFERENT:
            if (t == 0) return (args){255, 255, 0};
            if (t == 1) return (args){0, 255, 0};
            return (args){t == 2 ? byte : v, w & 255, 0};
        case LOWER:
            if (t == 0) return (args){511, 256, 0};
            if (t == 1) return (args){255, 256, 0};
            return (args){v & 511, t == 2 ? 256 + (w & 255) : SIZE_MAX, 0};
        case AFTER:
            if (t == 0) return (args){249, 249, 0};
            if (t == 1) return (args){250, 249, 0};
            return (args){t == 2 ? byte : v % 4096, w % 250, 0};
        case NONZERO: return (args){t == 0 ? 0 : t == 1 ? SIZE_MAX : v, t == 3 ? 1 : d, 0};
        case BUCKET: return (args){t == 0 ? 0 : t == 1 ? 255 : byte, t == 3 ? SIZE_MAX : 256, 0};
        case REGION: case REGION_EDGE: {
            size_t hi = id == REGION ? 255 : 256;
            size_t delta = t == 0 ? 0 : t == 1 ? hi : t == 2 ? byte : v % (hi + 1);
            return (args){1099511627520 + delta, 0, 0};
        }
        case FIXED: return (args){UINT64_C(18446744073634512888), 0, 0};
        default: abort();
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (in->values[1] != layout) abort();
    args args_in = selected(id, in);
    size_t x = args_in.x, y = args_in.y, z = args_in.z;
    switch (id) {
        case FLOOR: return x;
        case INDEX: if (y <= 256) return x < y ? x % 256 : 0; break;
        case INDEX_EDGE: if (y <= 257) return x < y ? x % 256 : 0; break;
        case WITHIN: if (y > 0) return x < y ? x / y : 1; break;
        case WITHIN_EDGE: if (y > 0) return x <= y ? x / y : 1; break;
        case SORTED: if (y < z) return x <= y ? x / z : 1; break;
        case CLAMPED: if (y < 256) return x < y ? x % 256 : y % 256; break;
        case EQUAL: if (y < 256) return x == y ? x % 256 : 0; break;
        case LOWER: if (x < 512 && y >= 256) return y <= x ? (x - y) % 256 : 0; break;
        case AFTER: if (x < 4096 && y <= 249) return x <= y ? (x + 6) % 256 : x / 256; break;
        case NONZERO: if (y > 0) return y == 0 ? 0 : x / y; break;
        case BUCKET: if (x < 256 && y >= 256) return x < y ? x % 256 : y; break;
        case BUMP: if (y <= 256) return x < y ? x % 256 + 1 : x; break;
        case DIFFERENT: if (y <= 255) return x == y ? x / 256 : 1; break;
        case REGION: if (x >= 1099511627520 && x < 1099511627776) return x / 256; break;
        case REGION_EDGE: if (x >= 1099511627520 && x <= 1099511627776) return x / 256; break;
        case FIXED: if (x == UINT64_C(18446744073634512888)) return x + 7; break;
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
        case INDEX:
            for (size_t i = 0; i < passes; i++) sum += decisions_index(a.x, a.y);
            break;
        case INDEX_EDGE:
            for (size_t i = 0; i < passes; i++) sum += decisions_index_edge(a.x, a.y);
            break;
        case WITHIN:
            for (size_t i = 0; i < passes; i++) sum += decisions_within(a.x, a.y);
            break;
        case WITHIN_EDGE:
            for (size_t i = 0; i < passes; i++) sum += decisions_within_edge(a.x, a.y);
            break;
        case SORTED:
            for (size_t i = 0; i < passes; i++) sum += decisions_sorted(a.x, a.y, a.z);
            break;
        case CLAMPED:
            for (size_t i = 0; i < passes; i++) sum += decisions_clamped(a.x, a.y);
            break;
        case EQUAL:
            for (size_t i = 0; i < passes; i++) sum += decisions_equal(a.x, a.y);
            break;
        case LOWER:
            for (size_t i = 0; i < passes; i++) sum += decisions_lower(a.x, a.y);
            break;
        case AFTER:
            for (size_t i = 0; i < passes; i++) sum += decisions_after(a.x, a.y);
            break;
        case NONZERO:
            for (size_t i = 0; i < passes; i++) sum += decisions_nonzero(a.x, a.y);
            break;
        case BUCKET:
            for (size_t i = 0; i < passes; i++) sum += decisions_bucket(a.x, a.y);
            break;
        case BUMP:
            for (size_t i = 0; i < passes; i++) sum += decisions_bump(a.x, a.y);
            break;
        case DIFFERENT:
            for (size_t i = 0; i < passes; i++) sum += decisions_different(a.x, a.y);
            break;
        case REGION:
            for (size_t i = 0; i < passes; i++) sum += decisions_region(a.x);
            break;
        case REGION_EDGE:
            for (size_t i = 0; i < passes; i++) sum += decisions_region_edge(a.x);
            break;
        case FIXED:
            for (size_t i = 0; i < passes; i++) sum += decisions_fixed(a.x);
            break;
        default: abort();
    }
    return sum;
}
