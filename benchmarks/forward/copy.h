#include <string.h>

#define ROW(PREFIX, BITS, SIZE) \
    size_t PREFIX##_get##BITS(const uint8_t *s, size_t n, size_t i, uint8_t *out, size_t len) { \
        (void)n; \
        (void)len; \
        memcpy(out, s + i * SIZE, SIZE); \
        return SIZE; \
    } \
    size_t PREFIX##_set##BITS(uint8_t *s, size_t n, size_t i, const uint8_t *value, size_t len) { \
        (void)n; \
        (void)len; \
        memcpy(s + i * SIZE, value, SIZE); \
        return SIZE; \
    } \
    size_t PREFIX##_push##BITS(uint8_t *s, size_t n, size_t i, const uint8_t *value, size_t len) { \
        (void)len; \
        if (n - i * SIZE < SIZE) return i; \
        memcpy(s + i * SIZE, value, SIZE); \
        return i + 1; \
    }
