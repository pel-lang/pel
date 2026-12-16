#include "nested.h"

typedef struct { uint8_t kind; uint16_t values[3]; uint64_t tick; } Point;
typedef struct { uint32_t revision; Point points[4]; uint32_t flags; } Series;
typedef struct { uint8_t status; Series series[2]; uint32_t total; } Catalog;
typedef struct { uint8_t tag, id[4], pair[2][2]; } Label;
typedef struct { uint8_t version; Label labels[3]; uint8_t checksum[4]; } Wire;

_Static_assert(sizeof(Point) == 16 && _Alignof(Point) == 8 && offsetof(Point, values) == 2 && offsetof(Point, tick) == 8, "Point");
_Static_assert(sizeof(Series) == 80 && _Alignof(Series) == 8 && offsetof(Series, points) == 8 && offsetof(Series, flags) == 72, "Series");
_Static_assert(sizeof(Catalog) == 176 && _Alignof(Catalog) == 8 && offsetof(Catalog, series) == 8 && offsetof(Catalog, total) == 168, "Catalog");
_Static_assert(sizeof(Label) == 9 && _Alignof(Label) == 1 && offsetof(Label, pair) == 5, "Label");
_Static_assert(sizeof(Wire) == 32 && _Alignof(Wire) == 1 && offsetof(Wire, checksum) == 28, "Wire");

static int pel_main(void) {
    uint8_t actual[240], expected[240];
    for (size_t j = 0; j < sizeof(actual); ++j) actual[j] = expected[j] = (uint8_t)(j * 79 + 113);
    for (size_t t = 0; t < 16384; ++t) {
        size_t at = t % 8 * 8;
        size_t i = (t / 8) % 4, j = (t / 32) % 3, k = (t / 96) % 2;
        size_t v = at + offsetof(Series, points) + i * sizeof(Point) + offsetof(Point, values) + 2 * j;
        uint16_t x = (uint16_t)(t * 0x9e37);
        if (nested_get_value(actual, sizeof(actual), at, i, j) != (expected[v] | ((size_t)expected[v + 1] << 8))) return 1;
        if (nested_set_value(actual, sizeof(actual), at, i, j, x) != at + sizeof(Series)) return 2;
        expected[v] = (uint8_t)x;
        expected[v + 1] = (uint8_t)(x >> 8);

        size_t p = at + offsetof(Catalog, series) + k * sizeof(Series) + offsetof(Series, points) + i * sizeof(Point);
        uint8_t kind = (uint8_t)(t ^ (t >> 7));
        if (nested_get_kind(actual, sizeof(actual), at, k, i) != expected[p]) return 3;
        if (nested_set_kind(actual, sizeof(actual), at, k, i, kind) != at + sizeof(Catalog)) return 4;
        expected[p] = kind;

        size_t base = t % 201;
        size_t b = base + offsetof(Wire, labels) + j * sizeof(Label) + offsetof(Label, id);
        uint32_t y = 0, id = (uint32_t)(t * 0x9e3779b9u);
        for (size_t h = 0; h < 4; ++h) y = (y << 8) | expected[b + h];
        if (nested_get_id(actual, sizeof(actual), base, j) != y) return 5;
        if (nested_set_id(actual, sizeof(actual), base, j, id) != base + sizeof(Wire)) return 6;
        for (size_t h = 0; h < 4; ++h) expected[b + h] = (uint8_t)(id >> (24 - 8 * h));

        for (size_t h = 0; h < sizeof(actual); ++h) if (actual[h] != expected[h]) return 7;
    }
    return 0;
}

#include "pel_main.h"
