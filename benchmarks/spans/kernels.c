#include "records.h"
#include <string.h>

typedef struct {
    uint8_t state;
    uint16_t flags;
    uint32_t total;
    uint64_t stamp;
    uint16_t samples[3];
} __attribute__((aligned(16))) Reading;

typedef struct {
    uint8_t tag;
    uint8_t count[4];
    uint8_t sequence[2];
} Frame;

_Static_assert(sizeof(Reading) == 32 && sizeof(Frame) == 7, "record wire sizes");

size_t records_read_stamp(const uint8_t *p, size_t n, size_t at) {
    (void)n;
    uint64_t value;
    memcpy(&value, p + at + offsetof(Reading, stamp), sizeof(value));
    return value;
}

size_t records_write_stamp(uint8_t *p, size_t n, size_t at, size_t value) {
    (void)n;
    memcpy(p + at + offsetof(Reading, stamp), &value, sizeof(value));
    return at + sizeof(Reading);
}

size_t records_read_sample(const uint8_t *p, size_t n, size_t at, size_t index) {
    (void)n;
    uint16_t value;
    memcpy(&value, p + at + offsetof(Reading, samples) + index * sizeof(value), sizeof(value));
    return value;
}

size_t records_write_sample(uint8_t *p, size_t n, size_t at, size_t index, size_t value) {
    (void)n;
    uint16_t raw = value;
    memcpy(p + at + offsetof(Reading, samples) + index * sizeof(raw), &raw, sizeof(raw));
    return at + sizeof(Reading);
}

size_t records_read_count(const uint8_t *p, size_t n, size_t at) {
    (void)n;
    uint32_t value;
    memcpy(&value, p + at + offsetof(Frame, count), sizeof(value));
    return __builtin_bswap32(value);
}

size_t records_write_count(uint8_t *p, size_t n, size_t at, size_t value) {
    (void)n;
    uint32_t raw = __builtin_bswap32(value);
    memcpy(p + at + offsetof(Frame, count), &raw, sizeof(raw));
    return at + sizeof(Frame);
}
