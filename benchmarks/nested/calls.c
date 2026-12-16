#include "../access/access.h"
#include "nested.h"

enum { FLOOR, GET_VALUE, SET_VALUE, GET_KIND, SET_KIND, GET_ID, SET_ID };
const operation jobs[] = {{"floor", 0, 0}, {"get_value", 2, 0}, {"set_value", 2, 0},
                          {"get_kind", 1, 0}, {"set_kind", 1, 0}, {"get_id", 4, 0}, {"set_id", 4, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);
static const size_t aligned[] = {0, 8, 40, 80}, packed[] = {0, 1, 53, 224};

size_t capacity(size_t n, size_t layout) {
    (void)n;
    (void)layout;
    return 256;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)n;
    (void)layout;
    return jobs[id].width;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t x = in->values[0], a = aligned[layout], b = packed[layout];
    size_t i = x % 4, j = (x >> 2) % 3, k = (x >> 6) % 2;
    size_t v = a + 10 + 16 * i + 2 * j, p = a + 16 + 80 * k + 16 * i;
    uint8_t *d = in->a + b + 2 + 9 * j;
    switch (id) {
        case FLOOR: return x;
        case GET_VALUE: return in->a[v] + (size_t)in->a[v + 1] * 256;
        case SET_VALUE:
            in->a[v] = x;
            in->a[v + 1] = x >> 8;
            return a + 80;
        case GET_KIND: return in->a[p];
        case SET_KIND:
            in->a[p] = x;
            return a + 176;
        case GET_ID: return ((size_t)d[0] << 24) | ((size_t)d[1] << 16) | ((size_t)d[2] << 8) | d[3];
        case SET_ID:
            for (size_t h = 0; h < 4; ++h) d[h] = x >> (24 - 8 * h);
            return b + 32;
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1], x = in->values[0], a = aligned[layout], b = packed[layout];
    size_t i = x & 3, j = (x >> 2) % 3, k = (x >> 6) & 1, sum = 0;
    uint8_t *data = in->a;
    switch (id) {
        case FLOOR:
            for (size_t t = 0; t < passes; ++t) sum += bench_floor(x, a, b);
            break;
        case GET_VALUE:
            for (size_t t = 0; t < passes; ++t) sum += nested_get_value(data, 256, a, i, j);
            break;
        case SET_VALUE:
            for (size_t t = 0; t < passes; ++t) sum += nested_set_value(data, 256, a, i, j, (uint16_t)x);
            break;
        case GET_KIND:
            for (size_t t = 0; t < passes; ++t) sum += nested_get_kind(data, 256, a, k, i);
            break;
        case SET_KIND:
            for (size_t t = 0; t < passes; ++t) sum += nested_set_kind(data, 256, a, k, i, (uint8_t)x);
            break;
        case GET_ID:
            for (size_t t = 0; t < passes; ++t) sum += nested_get_id(data, 256, b, j);
            break;
        case SET_ID:
            for (size_t t = 0; t < passes; ++t) sum += nested_set_id(data, 256, b, j, (uint32_t)x);
            break;
        default: abort();
    }
    return sum;
}
