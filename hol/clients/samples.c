#include "samples.h"

typedef struct { uint8_t kind; int16_t values[3]; int32_t tick; } Sensor;
typedef struct { uint8_t revision; Sensor readings[2]; } Batch;
typedef struct { uint8_t tag, temp[2], delta[4], code, shift[4], tail; } Sample;

_Static_assert(sizeof(Sensor) == 12 && offsetof(Sensor, values) == 2 && offsetof(Sensor, tick) == 8, "Sensor");
_Static_assert(sizeof(Batch) == 28 && _Alignof(Batch) == 4 && offsetof(Batch, readings) == 4, "Batch");
_Static_assert(sizeof(Sample) == 13 && _Alignof(Sample) == 1 && offsetof(Sample, code) == 7, "Sample");

static int32_t signed_bits(uint32_t value, unsigned width) {
    uint32_t sign = 1u << (width - 1);
    return (int32_t)((int64_t)((value & (sign | (sign - 1))) ^ sign) - sign);
}

static void put(uint8_t *p, int32_t value, unsigned bytes, int big) {
    for (unsigned i = 0; i < bytes; ++i)
        p[big ? bytes - 1 - i : i] = (uint8_t)((uint32_t)value >> (8 * i));
}

static int equal(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; ++i) if (a[i] != b[i]) return 0;
    return 1;
}

static int pel_main(void) {
    uint8_t data[96], model[96];
    for (size_t i = 0; i < sizeof(data); ++i) data[i] = model[i] = (uint8_t)(i * 13 + 139);
    for (uint32_t t = 0; t < 65536; ++t) {
        size_t at = t % (sizeof(data) - sizeof(Sample) + 1);
        size_t end = at + sizeof(Sample);
        size_t n = t & 1 ? sizeof(data) : end;
        int32_t byte = signed_bits(t, 8), half = signed_bits(t, 16);
        uint32_t raw = t < 4 ? (t >> 1) * 0x80000000u - (t & 1) : t * 0x61c88647u;
        int32_t full = signed_bits(raw, 32);
        if (samples_set_code(data, n, at, byte) != end) return 1;
        put(model + at + offsetof(Sample, code), byte, 1, 0);
        if (!equal(data, model, sizeof(data)) || samples_get_code(model, n, at) != byte) return 2;
        if (samples_set_temp(data, n, at, half) != end) return 3;
        put(model + at + offsetof(Sample, temp), half, 2, 1);
        if (!equal(data, model, sizeof(data)) || samples_get_temp(model, n, at) != half) return 4;
        if (samples_set_delta(data, n, at, full) != end) return 5;
        put(model + at + offsetof(Sample, delta), full, 4, 0);
        if (!equal(data, model, sizeof(data)) || samples_get_delta(model, n, at) != full) return 6;
        if (samples_set_shift(data, n, at, full) != end) return 7;
        put(model + at + offsetof(Sample, shift), full, 4, 1);
        if (!equal(data, model, sizeof(data)) || samples_get_shift(model, n, at) != full) return 8;
        if (samples_wrap_code(data, n, at, full) != end) return 9;
        put(model + at + offsetof(Sample, code), full, 1, 0);
        if (!equal(data, model, sizeof(data)) || samples_get_code(model, n, at) != signed_bits(raw, 8)) return 10;
        if (samples_wrap_temp(data, n, at, full) != end) return 11;
        put(model + at + offsetof(Sample, temp), full, 2, 1);
        if (!equal(data, model, sizeof(data)) || samples_get_temp(model, n, at) != signed_bits(raw, 16)) return 12;

        at = (t % 18) * _Alignof(Batch);
        end = at + sizeof(Batch);
        size_t row = (t / 3) % 2, col = t % 3;
        size_t base = at + offsetof(Batch, readings) + row * sizeof(Sensor);
        if (samples_set_tick(data, end, at, row, full) != end) return 13;
        put(model + base + offsetof(Sensor, tick), full, 4, 0);
        if (!equal(data, model, sizeof(data)) || samples_get_tick(model, end, at, row) != full) return 14;
        if (samples_set_value(data, end, at, row, col, half) != end) return 15;
        put(model + base + offsetof(Sensor, values) + col * sizeof(int16_t), half, 2, 0);
        if (!equal(data, model, sizeof(data)) || samples_get_value(model, end, at, row, col) != half) return 16;
    }
    return 0;
}

#include "pel_main.h"
