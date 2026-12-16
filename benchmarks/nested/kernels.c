#include "nested.h"
#include <string.h>

typedef struct { uint8_t kind; uint16_t values[3]; uint64_t tick; } Point;
typedef struct { uint32_t revision; Point points[4]; uint32_t flags; } Series;
typedef struct { uint8_t status; Series series[2]; uint32_t total; } Catalog;
typedef struct { uint8_t tag, id[4], pair[2][2]; } Label;
typedef struct { uint8_t version; Label labels[3]; uint8_t checksum[4]; } Wire;

static size_t value_at(size_t at, size_t row, size_t col) {
    return at + offsetof(Series, points) + row * sizeof(Point) + offsetof(Point, values) + col * sizeof(uint16_t);
}

static size_t kind_at(size_t at, size_t i, size_t j) {
    return at + offsetof(Catalog, series) + i * sizeof(Series) + offsetof(Series, points) + j * sizeof(Point);
}

static size_t id_at(size_t at, size_t i) {
    return at + offsetof(Wire, labels) + i * sizeof(Label) + offsetof(Label, id);
}

size_t nested_get_value(const uint8_t *data, size_t n, size_t at, size_t row, size_t col) {
    (void)n;
    uint16_t x;
    memcpy(&x, data + value_at(at, row, col), sizeof(x));
    return x;
}

size_t nested_set_value(uint8_t *data, size_t n, size_t at, size_t row, size_t col, size_t x) {
    (void)n;
    uint16_t v = (uint16_t)x;
    memcpy(data + value_at(at, row, col), &v, sizeof(v));
    return at + sizeof(Series);
}

size_t nested_get_kind(const uint8_t *data, size_t n, size_t at, size_t i, size_t j) {
    (void)n;
    return data[kind_at(at, i, j)];
}

size_t nested_set_kind(uint8_t *data, size_t n, size_t at, size_t i, size_t j, size_t x) {
    (void)n;
    data[kind_at(at, i, j)] = (uint8_t)x;
    return at + sizeof(Catalog);
}

size_t nested_get_id(const uint8_t *data, size_t n, size_t at, size_t i) {
    (void)n;
    uint32_t x;
    memcpy(&x, data + id_at(at, i), sizeof(x));
    return __builtin_bswap32(x);
}

size_t nested_set_id(uint8_t *data, size_t n, size_t at, size_t i, size_t x) {
    (void)n;
    uint32_t v = __builtin_bswap32((uint32_t)x);
    memcpy(data + id_at(at, i), &v, sizeof(v));
    return at + sizeof(Wire);
}
