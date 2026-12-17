#include "../access/access.h"
#include "records.h"

enum { FLOOR, READ_STAMP, WRITE_STAMP, READ_SAMPLE, WRITE_SAMPLE, READ_COUNT, WRITE_COUNT };
const operation jobs[] = {{"floor", 0, 0}, {"read_stamp", 8, 0}, {"write_stamp", 8, 0},
                          {"read_sample", 2, 0}, {"write_sample", 2, 0}, {"read_count", 4, 0}, {"write_count", 4, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);
static const size_t aligned[] = {0, 16, 48, 224}, packed[] = {0, 1, 61, 249};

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
    size_t j = (x >> 7) % 3, result = 0;
    uint8_t *data = in->a;
    switch (id) {
        case FLOOR: return x;
        case READ_STAMP:
            for (size_t i = 0; i < 8; i++) result |= (size_t)data[a + 8 + i] << (8 * i);
            return result;
        case WRITE_STAMP:
            for (size_t i = 0; i < 8; i++) data[a + 8 + i] = x >> (8 * i);
            return a + 32;
        case READ_SAMPLE:
            return data[a + 16 + 2 * j] + (size_t)data[a + 17 + 2 * j] * 256;
        case WRITE_SAMPLE:
            data[a + 16 + 2 * j] = x;
            data[a + 17 + 2 * j] = x >> 8;
            return a + 32;
        case READ_COUNT:
            for (size_t i = 0; i < 4; i++) result = result * 256 + data[b + 1 + i];
            return result;
        case WRITE_COUNT:
            for (size_t i = 0; i < 4; i++) data[b + 1 + i] = x >> (24 - 8 * i);
            return b + 7;
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t x = in->values[0], layout = in->values[1], a = aligned[layout], b = packed[layout];
    size_t j = (x >> 7) % 3, sum = 0;
    uint8_t *data = in->a;
    switch (id) {
        case FLOOR:
            for (size_t t = 0; t < passes; ++t) sum += bench_floor(x, a, b);
            break;
        case READ_STAMP:
            for (size_t t = 0; t < passes; ++t) sum += records_read_stamp(data, 256, a);
            break;
        case WRITE_STAMP:
            for (size_t t = 0; t < passes; ++t) sum += records_write_stamp(data, 256, a, x);
            break;
        case READ_SAMPLE:
            for (size_t t = 0; t < passes; ++t) sum += records_read_sample(data, 256, a, j);
            break;
        case WRITE_SAMPLE:
            for (size_t t = 0; t < passes; ++t) sum += records_write_sample(data, 256, a, j, (uint16_t)x);
            break;
        case READ_COUNT:
            for (size_t t = 0; t < passes; ++t) sum += records_read_count(data, 256, b);
            break;
        case WRITE_COUNT:
            for (size_t t = 0; t < passes; ++t) sum += records_write_count(data, 256, b, (uint32_t)x);
            break;
        default: abort();
    }
    return sum;
}
