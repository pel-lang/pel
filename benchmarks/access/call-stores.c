#include "access.h"
#include "stores.h"

enum { FLOOR, EMIT16, EMIT32, EMIT64, GAP, HEADER, SEND16, SEND32, SEND64, TWO };

const operation jobs[] = {
    {"floor", 0, 0}, {"emit16", 2, 0}, {"emit32", 4, 0}, {"emit64", 8, 0}, {"gap", 2, 0},
    {"header", 4, 0}, {"send16", 2, 0}, {"send32", 4, 0}, {"send64", 8, 0}, {"two", 2, 0},
};

const size_t job_count = sizeof(jobs) / sizeof(jobs[0]);

size_t reference(size_t id, inputs *in, size_t i) {
    if (id == FLOOR) return i;
    size_t value = in->values[i / STRIDE];
    if (id == GAP || id == TWO) {
        in->a[i] = (uint8_t)value;
        size_t last = i + (id == GAP ? 2 : 1);
        in->a[last] = (uint8_t)((id == GAP ? value : ~value) >> 8);
        return last + 1;
    }
    size_t width = jobs[id].width;
    int big = id == SEND16 || id == SEND32 || id == SEND64;
    for (size_t k = 0; k < width; ++k) {
        in->a[i + (big ? width - 1 - k : k)] = (uint8_t)value;
        value >>= 8;
    }
    return id == HEADER ? 4 : i + width;
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    uint8_t *a = in->a;
    const size_t *v = in->values;
    size_t n = in->n;
    switch (id) {
        case FLOOR: REPEAT(bench_floor(i, n, v[i / STRIDE]));
        case EMIT16: REPEAT(stores_emit16(a, n, i, v[i / STRIDE]));
        case EMIT32: REPEAT(stores_emit32(a, n, i, v[i / STRIDE]));
        case EMIT64: REPEAT(stores_emit64(a, n, i, v[i / STRIDE]));
        case GAP: REPEAT(stores_gap(a, n, i, v[i / STRIDE]));
        case HEADER: REPEAT(stores_header(a + i, n - i, v[i / STRIDE]));
        case SEND16: REPEAT(stores_send16(a, n, i, v[i / STRIDE]));
        case SEND32: REPEAT(stores_send32(a, n, i, v[i / STRIDE]));
        case SEND64: REPEAT(stores_send64(a, n, i, v[i / STRIDE]));
        case TWO: REPEAT(stores_two(a, n, i, v[i / STRIDE], ~v[i / STRIDE]));
        default: abort();
    }
}
