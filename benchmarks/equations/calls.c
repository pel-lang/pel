#include "../access/access.h"
#include "compose.h"

enum { FLOOR, PAIR, ROW, BLEND, REMAINING, DIFFERENCE, LONGEST };

const operation jobs[] = {
    {"floor", 0, 0}, {"pair_scale", 0, 0}, {"row_at", 0, 0}, {"blend", 0, 0},
    {"remaining", 0, 0}, {"difference", 0, 0}, {"longest", 0, 0}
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

typedef struct { size_t x, y, z, w; } args;

static args selected(const inputs *in, size_t id) {
    size_t v = in->values[0];
    args a;
    switch (in->values[1]) {
        case 0: a = (args){0, 0, 0, 0}; break;
        case 1: a = (args){1, 63, 8, 3}; break;
        case 2: a = (args){SIZE_MAX, 0, SIZE_MAX, SIZE_MAX}; break;
        case 3: a = (args){v, (v >> 11) ^ (v << 5), (v >> 4) ^ (v << 21), ~v}; break;
        default: abort();
    }
    if (id == ROW || id == PAIR || id == BLEND) {
        a.x &= UINT32_MAX;
        a.y &= UINT32_MAX;
        a.z &= INT32_MAX;
        size_t left = SIZE_MAX - (a.x + a.y) * a.z;
        if (a.w > left) a.w = left;
    } else if (id == REMAINING || id == DIFFERENCE) {
        if (a.x > a.y) {
            size_t t = a.y;
            a.y = a.x;
            a.x = t;
        }
        size_t room = id == REMAINING ? a.y - a.x : SIZE_MAX - a.y;
        if (a.z > room) a.z = room;
    }
    return a;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (in->values[1] != layout) abort();
    args a = selected(in, id);
    switch (id) {
        case FLOOR: return a.x;
        case PAIR: return a.x * a.z + a.y * a.z;
        case ROW: return a.y * a.z + a.x;
        case BLEND: return a.x * a.z + a.y * a.z + a.w;
        case REMAINING: return a.y - (a.z + a.x);
        case DIFFERENCE: return a.y - a.x + a.z;
        case LONGEST: return a.x < a.y ? a.y : a.x;
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    args a = selected(in, id);
    size_t sum = 0;
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; ++i) sum += bench_floor(a.x, a.y, 0);
            break;
        case PAIR:
            for (size_t i = 0; i < passes; ++i) sum += compose_pair_scale(a.x, a.y, a.z);
            break;
        case ROW:
            for (size_t i = 0; i < passes; ++i) sum += compose_row_at(a.x, a.y, a.z);
            break;
        case BLEND:
            for (size_t i = 0; i < passes; ++i) sum += compose_blend(a.x, a.y, a.z, a.w);
            break;
        case REMAINING:
            for (size_t i = 0; i < passes; ++i) sum += compose_remaining(a.x, a.y, a.z);
            break;
        case DIFFERENCE:
            for (size_t i = 0; i < passes; ++i) sum += compose_difference(a.x, a.y, a.z);
            break;
        case LONGEST:
            for (size_t i = 0; i < passes; ++i) sum += compose_longest(a.x, a.y);
            break;
        default: abort();
    }
    return sum;
}
