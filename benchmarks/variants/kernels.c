#include "variants.h"
#include <string.h>

typedef struct {
    uint8_t kind;
    union {
        uint16_t count;
        uint32_t address;
        uint8_t status;
        uint8_t code[3];
    };
} choice;

typedef struct {
    uint8_t version;
    choice items[3];
    uint16_t check;
} batch;

size_t variants_count(const uint8_t *data, size_t n, size_t at) {
    (void)n;
    if (data[at] != 7) return 65536;
    uint16_t count;
    memcpy(&count, data + at + offsetof(choice, count), sizeof(count));
    return count;
}

size_t variants_set_count(uint8_t *data, size_t n, size_t at, size_t v) {
    (void)n;
    uint16_t count = v;
    memcpy(data + at + offsetof(choice, count), &count, sizeof(count));
    return at + sizeof(choice);
}

size_t variants_select(uint8_t *data, size_t n, size_t at, size_t v) {
    size_t end = variants_set_count(data, n, at, v);
    data[at] = 7;
    return end;
}

size_t variants_code(const uint8_t *data, size_t n, size_t at, size_t row, size_t col) {
    (void)n;
    const uint8_t *item = data + at + offsetof(batch, items) + sizeof(choice) * row;
    return item[0] == 255 ? item[offsetof(choice, code) + col] : 256;
}

size_t variants_status(const uint8_t *data, size_t n, size_t at) {
    (void)n;
    if (data[at] != 2) return 257;
    if (data[at + 1] != 0) return 256;
    return data[at + 1 + offsetof(choice, status)];
}

size_t variants_assign(uint8_t *data, size_t n, size_t at, size_t v) {
    (void)n;
    uint32_t address = __builtin_bswap32((uint32_t)v);
    memcpy(data + at + 1 + offsetof(choice, address), &address, sizeof(address));
    data[at + 1] = 42;
    return at + 1 + sizeof(choice);
}
