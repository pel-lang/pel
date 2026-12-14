#include "access.h"
#include "compose.h"
#include <string.h>

enum { FLOOR, BLEND, DIFFERENCE, LONGEST, PAIR_SCALE, REMAINING, ROW_AT };

const operation jobs[] = {
    {"floor", 0, 0}, {"blend", 0, 0}, {"difference", 0, 0}, {"longest", 0, 0},
    {"pair_scale", 0, 0}, {"remaining", 0, 0}, {"row_at", 0, 0},
};

const size_t job_count = sizeof(jobs) / sizeof(jobs[0]);

static inline size_t word(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

size_t reference(size_t id, inputs *in, size_t i) {
    const uint8_t *p = in->a + i;
    size_t x = word(p), y = word(p + 4), z = word(p + 8) >> 1, base = word(p + 12);
    switch (id) {
        case FLOOR: return i;
        case BLEND: return x * z + y * z + base;
        case DIFFERENCE: return y + z;
        case LONGEST: return x > y ? x : y;
        case PAIR_SCALE: return x * z + y * z;
        case REMAINING: return y;
        case ROW_AT: return x * y + base;
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    const uint8_t *a = in->a;
    size_t n = in->n;
    switch (id) {
        case FLOOR: REPEAT(bench_floor(i, n, 0));
        case BLEND: REPEAT(compose_blend(word(a + i), word(a + i + 4), word(a + i + 8) >> 1, word(a + i + 12)));
        case DIFFERENCE: REPEAT(compose_difference(word(a + i), word(a + i) + word(a + i + 4), word(a + i + 8) >> 1));
        case LONGEST: REPEAT(compose_longest(word(a + i), word(a + i + 4)));
        case PAIR_SCALE: REPEAT(compose_pair_scale(word(a + i), word(a + i + 4), word(a + i + 8) >> 1));
        case REMAINING: REPEAT(compose_remaining(word(a + i), word(a + i) + word(a + i + 4) + (word(a + i + 8) >> 1), word(a + i + 8) >> 1));
        case ROW_AT: REPEAT(compose_row_at(word(a + i + 12), word(a + i), word(a + i + 4)));
        default: abort();
    }
}
