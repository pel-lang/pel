#include "packed.h"
#include <string.h>

size_t packed_gapped(const uint8_t *a, size_t n, size_t i) {
    (void)n;
    return a[i] * 256u + a[i + 2];
}

size_t packed_leading16(const uint8_t *a, size_t n) {
    if (n < 2) return 0;
    uint16_t value;
    memcpy(&value, a, 2);
    return __builtin_bswap16(value);
}

size_t packed_little16(const uint8_t *a, size_t n, size_t i) {
    (void)n;
    uint16_t value;
    memcpy(&value, a + i, 2);
    return value;
}

size_t packed_little32(const uint8_t *a, size_t n) {
    (void)n;
    uint32_t value;
    memcpy(&value, a + 1, 4);
    return value;
}

size_t packed_little64(const uint8_t *a, size_t n, size_t i) {
    (void)n;
    uint64_t value;
    memcpy(&value, a + i, 8);
    return value;
}

size_t packed_network32(size_t i, const uint8_t *a, size_t n) {
    (void)n;
    uint32_t value;
    memcpy(&value, a + i + 1, 4);
    return __builtin_bswap32(value);
}

size_t packed_network64(const uint8_t *a, size_t n, size_t i) {
    (void)n;
    uint64_t value;
    memcpy(&value, a + i, 8);
    return __builtin_bswap64(value);
}

size_t packed_split(const uint8_t *a, size_t n, const uint8_t *b, size_t m, size_t i) {
    (void)n;
    (void)m;
    return a[i] + 256u * b[i + 1];
}
