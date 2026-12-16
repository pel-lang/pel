#include "variants.h"

typedef union { uint16_t count; uint32_t address; uint8_t status, code[3]; } Value;
typedef struct { uint8_t kind; Value value; } Choice;
typedef struct { uint8_t version; Choice items[3]; uint16_t check; } Batch;
typedef union { uint32_t resource; Choice details; } Payload;
typedef struct __attribute__((packed)) { uint8_t kind; Payload payload; } Event;

_Static_assert(sizeof(Choice) == 8 && _Alignof(Choice) == 4 && offsetof(Choice, value) == 4, "Choice");
_Static_assert(sizeof(Batch) == 32 && _Alignof(Batch) == 4 && offsetof(Batch, items) == 4 && offsetof(Batch, check) == 28, "Batch");
_Static_assert(sizeof(Event) == 9 && _Alignof(Event) == 1 && offsetof(Event, payload) == 1, "Event");

static int same(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; ++i) if (a[i] != b[i]) return 0;
    return 1;
}

static int pel_main(void) {
    uint8_t data[64], model[64];
    size_t n = sizeof(data);
    for (size_t t = 0; t < 65536; ++t) {
        for (size_t i = 0; i < n; ++i) data[i] = model[i] = (uint8_t)(i * 71 + t * 93 + t / 47);
        size_t at = t % 9 * 4, row = (t / 9) % 3, col = (t / 27) % 3;
        size_t a = at + offsetof(Batch, items) + row * sizeof(Choice);
        size_t pos = a + offsetof(Choice, value);
        data[a] = model[a] = (uint8_t)t;
        size_t x = model[a] == 255 ? model[pos + col] : 256;
        if (variants_code(data, n, at, row, col) != x) return 1;
        x = model[a] == 7 ? model[pos] + 256u * model[pos + 1] : 65536;
        if (variants_count(data, n, a) != x || !same(data, model, n)) return 2;

        if (variants_select(data, n, a, t) != a + sizeof(Choice)) return 3;
        model[a] = 7;
        model[pos] = (uint8_t)t;
        model[pos + 1] = (uint8_t)(t >> 8);
        if (!same(data, model, n) || variants_count(data, n, a) != t) return 4;
        size_t y = 65535 - t;
        if (variants_set_count(data, n, a, y) != a + sizeof(Choice)) return 5;
        model[pos] = (uint8_t)y;
        model[pos + 1] = (uint8_t)(y >> 8);
        if (!same(data, model, n) || variants_count(data, n, a) != y) return 6;

        size_t b = t % (n - sizeof(Event) + 1);
        size_t inner = b + offsetof(Event, payload), value = inner + offsetof(Choice, value);
        data[b] = model[b] = (uint8_t)(t >> 8);
        data[inner] = model[inner] = (uint8_t)t;
        x = model[b] != 2 ? 257 : model[inner] != 0 ? 256 : model[value];
        if (variants_status(data, n, b) != x || !same(data, model, n)) return 7;
        data[b] = model[b] = 2;
        uint32_t id = (uint32_t)(t * 2654435769u);
        if (variants_assign(data, n, b, id) != b + sizeof(Event)) return 8;
        model[inner] = 42;
        for (size_t j = 0; j < 4; ++j) model[value + j] = (uint8_t)(id >> (24 - 8 * j));
        if (!same(data, model, n) || variants_status(data, n, b) != 256) return 9;
    }
    return 0;
}

#include "pel_main.h"
