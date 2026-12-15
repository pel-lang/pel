#include "access.h"
#include "packed.h"

enum { FLOOR, GAPPED, LEADING16, LITTLE16, LITTLE32, LITTLE64, NETWORK32, NETWORK64, SPLIT };

const operation jobs[] = {
    {"floor", 0, 0}, {"gapped", 2, 0}, {"leading16", 2, 0}, {"little16", 2, 0}, {"little32", 4, 1},
    {"little64", 8, 0}, {"network32", 4, 1}, {"network64", 8, 0}, {"split", 2, 0},
};

const size_t job_count = sizeof(jobs) / sizeof(jobs[0]);

size_t reference(size_t id, inputs *in, size_t i) {
    const uint8_t *p = in->a + i + jobs[id].offset;
    if (id == FLOOR) return i;
    if (id == GAPPED) return p[0] * 256u + p[2];
    if (id == SPLIT) return p[0] + 256u * in->b[i + 1];
    int big = id == LEADING16 || id == NETWORK32 || id == NETWORK64;
    size_t width = jobs[id].width, value = 0;
    for (size_t k = 0; k < width; ++k) value = value * 256 + p[big ? k : width - 1 - k];
    return value;
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    const uint8_t *a = in->a, *b = in->b;
    size_t n = in->n;
    switch (id) {
        case FLOOR: REPEAT(bench_floor(i, n, 0));
        case GAPPED: REPEAT(packed_gapped(a, n, i));
        case LEADING16: REPEAT(packed_leading16(a + i, n - i));
        case LITTLE16: REPEAT(packed_little16(a, n, i));
        case LITTLE32: REPEAT(packed_little32(a + i, n - i));
        case LITTLE64: REPEAT(packed_little64(a, n, i));
        case NETWORK32: REPEAT(packed_network32(i, a, n));
        case NETWORK64: REPEAT(packed_network64(a, n, i));
        case SPLIT: REPEAT(packed_split(a, n, b, n, i));
        default: abort();
    }
}
