#include "stores.h"
#include <string.h>

size_t stores_emit16(uint8_t *a, size_t n, size_t i, size_t value) {
    (void)n;
    uint16_t v = (uint16_t)value;
    memcpy(a + i, &v, 2);
    return i + 2;
}

size_t stores_emit32(uint8_t *a, size_t n, size_t i, size_t value) {
    (void)n;
    uint32_t v = (uint32_t)value;
    memcpy(a + i, &v, 4);
    return i + 4;
}

size_t stores_emit64(uint8_t *a, size_t n, size_t i, size_t value) {
    (void)n;
    memcpy(a + i, &value, 8);
    return i + 8;
}

size_t stores_gap(uint8_t *a, size_t n, size_t i, size_t value) {
    (void)n;
    a[i] = (uint8_t)value;
    a[i + 2] = (uint8_t)(value >> 8);
    return i + 3;
}

size_t stores_header(uint8_t *a, size_t n, size_t value) {
    if (n < 4) return 0;
    uint32_t v = (uint32_t)value;
    memcpy(a, &v, 4);
    return 4;
}

size_t stores_send16(uint8_t *a, size_t n, size_t i, size_t value) {
    (void)n;
    uint16_t v = __builtin_bswap16((uint16_t)value);
    memcpy(a + i, &v, 2);
    return i + 2;
}

size_t stores_send32(uint8_t *a, size_t n, size_t i, size_t value) {
    (void)n;
    uint32_t v = __builtin_bswap32((uint32_t)value);
    memcpy(a + i, &v, 4);
    return i + 4;
}

size_t stores_send64(uint8_t *a, size_t n, size_t i, size_t value) {
    (void)n;
    uint64_t v = __builtin_bswap64(value);
    memcpy(a + i, &v, 8);
    return i + 8;
}

size_t stores_two(uint8_t *a, size_t n, size_t i, size_t x, size_t y) {
    (void)n;
    a[i] = (uint8_t)x;
    a[i + 1] = (uint8_t)(y >> 8);
    return i + 2;
}
