#include "../access/access.h"
#include "samples.h"

enum { FLOOR, GET_CODE, SET_CODE, WRAP_CODE, GET_TEMP, SET_TEMP, WRAP_TEMP, GET_DELTA, SET_DELTA, GET_SHIFT, SET_SHIFT, GET_VALUE, SET_VALUE, GET_TICK, SET_TICK };
const operation jobs[] = {
    {"floor", 0, 0},
    {"get_code", 1, 0},
    {"set_code", 1, 0},
    {"wrap_code", 1, 0},
    {"get_temp", 2, 0},
    {"set_temp", 2, 0},
    {"wrap_temp", 2, 0},
    {"get_delta", 4, 0},
    {"set_delta", 4, 0},
    {"get_shift", 4, 0},
    {"set_shift", 4, 0},
    {"get_value", 2, 0},
    {"set_value", 2, 0},
    {"get_tick", 4, 0},
    {"set_tick", 4, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);
static const size_t aligned[] = {0, 4, 44, 228}, packed[] = {0, 1, 61, 243};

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

static int32_t signed_bits(size_t x, unsigned bits) {
    size_t b = (size_t)1 << (bits - 1);
    return (int32_t)((int64_t)((x & (b * 2 - 1)) ^ b) - (int64_t)b);
}

static size_t read_value(const uint8_t *p, unsigned n, int big) {
    size_t x = 0;
    for (unsigned i = 0; i < n; ++i) x = (x << 8) | p[big ? i : n - 1 - i];
    return (size_t)signed_bits(x, 8 * n);
}

static void write_value(uint8_t *p, size_t x, unsigned n, int big) {
    for (unsigned i = 0; i < n; ++i) p[big ? n - 1 - i : i] = (uint8_t)(x >> (8 * i));
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t x = in->values[0], a = aligned[layout], b = packed[layout];
    size_t row = (x >> 7) & 1, col = (x >> 9) % 3;
    uint8_t *data = in->a;
    switch (id) {
        case FLOOR: return x;
        case GET_CODE:
            return read_value(data + b + 7, 1, 0);
        case SET_CODE:
            write_value(data + b + 7, x, 1, 0);
            return b + 13;
        case WRAP_CODE:
            write_value(data + b + 7, x, 1, 0);
            return b + 13;
        case GET_TEMP:
            return read_value(data + b + 1, 2, 1);
        case SET_TEMP:
            write_value(data + b + 1, x, 2, 1);
            return b + 13;
        case WRAP_TEMP:
            write_value(data + b + 1, x, 2, 1);
            return b + 13;
        case GET_DELTA:
            return read_value(data + b + 3, 4, 0);
        case SET_DELTA:
            write_value(data + b + 3, x, 4, 0);
            return b + 13;
        case GET_SHIFT:
            return read_value(data + b + 8, 4, 1);
        case SET_SHIFT:
            write_value(data + b + 8, x, 4, 1);
            return b + 13;
        case GET_VALUE:
            return read_value(data + a + 6 + 12 * row + 2 * col, 2, 0);
        case SET_VALUE:
            write_value(data + a + 6 + 12 * row + 2 * col, x, 2, 0);
            return a + 28;
        case GET_TICK:
            return read_value(data + a + 12 + 12 * row, 4, 0);
        case SET_TICK:
            write_value(data + a + 12 + 12 * row, x, 4, 0);
            return a + 28;
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t x = in->values[0], layout = in->values[1];
    size_t a = aligned[layout], b = packed[layout];
    size_t row = (x >> 7) & 1, col = (x >> 9) % 3, sum = 0;
    int32_t byte = signed_bits(x, 8), half = signed_bits(x, 16), word = signed_bits(x, 32);
    uint8_t *data = in->a;
    switch (id) {
        case FLOOR:
            for (size_t t = 0; t < passes; ++t) sum += bench_floor(x, a, b);
            break;
        case GET_CODE:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_get_code(data, 256, b);
            break;
        case SET_CODE:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_set_code(data, 256, b, byte);
            break;
        case WRAP_CODE:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_wrap_code(data, 256, b, word);
            break;
        case GET_TEMP:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_get_temp(data, 256, b);
            break;
        case SET_TEMP:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_set_temp(data, 256, b, half);
            break;
        case WRAP_TEMP:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_wrap_temp(data, 256, b, word);
            break;
        case GET_DELTA:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_get_delta(data, 256, b);
            break;
        case SET_DELTA:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_set_delta(data, 256, b, word);
            break;
        case GET_SHIFT:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_get_shift(data, 256, b);
            break;
        case SET_SHIFT:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_set_shift(data, 256, b, word);
            break;
        case GET_VALUE:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_get_value(data, 256, a, row, col);
            break;
        case SET_VALUE:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_set_value(data, 256, a, row, col, half);
            break;
        case GET_TICK:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_get_tick(data, 256, a, row);
            break;
        case SET_TICK:
            for (size_t t = 0; t < passes; ++t) sum += (size_t)samples_set_tick(data, 256, a, row, word);
            break;
        default: abort();
    }
    return sum;
}
