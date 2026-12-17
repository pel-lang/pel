#include "../access/access.h"
#include "probes.h"
#include <string.h>

enum { FLOOR, ZERO, PREFIX, FROM, COMBINED };

const operation jobs[] = {{"floor", 0, 0}, {"first_zero", 1, 0}, {"common_prefix", 2, 0},
                          {"first_zero_from", 1, 0}, {"common_nonzero", 2, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n + 32;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    return layout < 2 ? n * jobs[id].width : 0;
}

static void initialize(size_t id, const inputs *in, size_t layout) {
    size_t length = in->n;
    uint8_t *a = in->a + (layout & 1);
    uint8_t *b = in->b + (layout & 1);
    if (id == FROM) {
        const size_t start = in->values[0] & 31;
        memset(a, 0, start);
        a += start;
    }
    for (size_t j = 0; j < length; ++j) a[j] |= 1;
    memcpy(b, a, length);
    if (layout) {
        const size_t i = layout == 1 ? length - 1 : layout == 2 ? length / 2 : 0;
        if (id == COMBINED && layout == 1) {
            b[i] = a[i] ^ 2;
        } else {
            a[i] = 0;
            b[i] = id == COMBINED && layout == 2 ? 0 : 1;
        }
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    initialize(id, in, layout);
    const size_t start = id == FROM ? in->values[0] & 31 : 0;
    if (id == FLOOR || layout == 0) return start + in->n;
    if (layout == 1) return start + in->n - 1;
    if (layout == 2) return start + in->n / 2;
    return start;
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    static int ready;
    size_t layout = in->values[1], n = in->n;
    if (!ready) {
        initialize(id, in, layout);
        ready = 1;
    }
    const uint8_t *a = in->a + (layout & 1);
    const uint8_t *b = in->b + (layout & 1);
    size_t sum = 0;
    switch (id) {
        case FLOOR:
            for (size_t j = 0; j < passes; ++j) sum += bench_floor(n, n, n);
            break;
        case ZERO:
            for (size_t j = 0; j < passes; ++j) sum += probes_first_zero(a, n);
            break;
        case PREFIX:
            for (size_t j = 0; j < passes; ++j) sum += probes_common_prefix(a, n, b, n);
            break;
        case FROM: {
            const size_t start = in->values[0] & 31;
            for (size_t j = 0; j < passes; ++j) sum += probes_first_zero_from(a, n + start, start);
            break;
        }
        case COMBINED:
            for (size_t j = 0; j < passes; ++j) sum += probes_common_nonzero(a, n, b, n);
            break;
        default:
            abort();
    }
    return sum;
}
