#include "samples.h"
#include <string.h>

typedef struct { uint8_t kind; int16_t values[3]; int32_t tick; } Sensor;
typedef struct { uint8_t revision; Sensor readings[2]; } Batch;
typedef struct { uint8_t tag, temp[2], delta[4], code, shift[4], tail; } Sample;

int32_t samples_get_code(const uint8_t *data, size_t len, size_t at) {
    (void)len;
    size_t offset = at + offsetof(Sample, code);
    int8_t v;
    memcpy(&v, data + offset, sizeof(v));
    return v;
}

size_t samples_set_code(uint8_t *data, size_t len, size_t at, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Sample, code);
    uint8_t v = (uint8_t)x;
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Sample);
}

size_t samples_wrap_code(uint8_t *data, size_t len, size_t at, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Sample, code);
    uint8_t v = (uint8_t)x;
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Sample);
}

int32_t samples_get_temp(const uint8_t *data, size_t len, size_t at) {
    (void)len;
    size_t offset = at + offsetof(Sample, temp);
    uint16_t v;
    memcpy(&v, data + offset, sizeof(v));
    return (int16_t)__builtin_bswap16(v);
}

size_t samples_set_temp(uint8_t *data, size_t len, size_t at, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Sample, temp);
    uint16_t v = __builtin_bswap16((uint16_t)x);
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Sample);
}

size_t samples_wrap_temp(uint8_t *data, size_t len, size_t at, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Sample, temp);
    uint16_t v = __builtin_bswap16((uint16_t)x);
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Sample);
}

int32_t samples_get_delta(const uint8_t *data, size_t len, size_t at) {
    (void)len;
    size_t offset = at + offsetof(Sample, delta);
    int32_t v;
    memcpy(&v, data + offset, sizeof(v));
    return v;
}

size_t samples_set_delta(uint8_t *data, size_t len, size_t at, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Sample, delta);
    uint32_t v = (uint32_t)x;
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Sample);
}

int32_t samples_get_shift(const uint8_t *data, size_t len, size_t at) {
    (void)len;
    size_t offset = at + offsetof(Sample, shift);
    uint32_t v;
    memcpy(&v, data + offset, sizeof(v));
    return (int32_t)__builtin_bswap32(v);
}

size_t samples_set_shift(uint8_t *data, size_t len, size_t at, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Sample, shift);
    uint32_t v = __builtin_bswap32((uint32_t)x);
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Sample);
}

int32_t samples_get_value(const uint8_t *data, size_t len, size_t at, size_t row, size_t col) {
    (void)len;
    size_t offset = at + offsetof(Batch, readings) + row * sizeof(Sensor) + offsetof(Sensor, values) + col * sizeof(int16_t);
    int16_t v;
    memcpy(&v, data + offset, sizeof(v));
    return v;
}

size_t samples_set_value(uint8_t *data, size_t len, size_t at, size_t row, size_t col, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Batch, readings) + row * sizeof(Sensor) + offsetof(Sensor, values) + col * sizeof(int16_t);
    uint16_t v = (uint16_t)x;
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Batch);
}

int32_t samples_get_tick(const uint8_t *data, size_t len, size_t at, size_t row) {
    (void)len;
    size_t offset = at + offsetof(Batch, readings) + row * sizeof(Sensor) + offsetof(Sensor, tick);
    int32_t v;
    memcpy(&v, data + offset, sizeof(v));
    return v;
}

size_t samples_set_tick(uint8_t *data, size_t len, size_t at, size_t row, int32_t x) {
    (void)len;
    size_t offset = at + offsetof(Batch, readings) + row * sizeof(Sensor) + offsetof(Sensor, tick);
    uint32_t v = (uint32_t)x;
    memcpy(data + offset, &v, sizeof(v));
    return at + sizeof(Batch);
}
