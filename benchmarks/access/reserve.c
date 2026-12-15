#include "reserve.h"
#include <string.h>

size_t reserve_append8(uint8_t *s, size_t cap, size_t n, size_t k, const uint8_t *src, size_t count) {
    (void)k;
    size_t len = count < cap - n ? count : cap - n;
    memcpy(s + n, src, len * sizeof(*s));
    return n + len;
}

size_t reserve_extend8(uint8_t *s, size_t cap, size_t n, size_t k, size_t m, size_t value) {
    (void)cap;
    (void)k;
    memset(s + n, (uint8_t)value, m - n);
    return m;
}

size_t reserve_insert8(uint8_t *s, size_t cap, size_t n, size_t k, size_t m, size_t value) {
    (void)cap;
    (void)m;
    memcpy(s + (k + 1), s, n * sizeof(*s));
    s[k + 1 + n] = (uint8_t)value;
    return n + 1;
}

size_t reserve_reserve8(uint8_t *s, size_t cap, size_t n, size_t k, size_t m) {
    if (m <= k || m > cap - (k + 1)) return k;
    memcpy(s + (k + 1), s, n * sizeof(*s));
    return m;
}

size_t reserve_append64(uint64_t *s, size_t cap, size_t n, size_t k, const uint64_t *src, size_t count) {
    (void)k;
    size_t len = count < cap - n ? count : cap - n;
    memcpy(s + n, src, len * sizeof(*s));
    return n + len;
}

size_t reserve_extend64(uint64_t *s, size_t cap, size_t n, size_t k, size_t m, size_t value) {
    (void)cap;
    (void)k;
    for (size_t i = n; i < m; ++i) s[i] = value;
    return m;
}

size_t reserve_insert64(uint64_t *s, size_t cap, size_t n, size_t k, size_t m, size_t value) {
    (void)cap;
    (void)m;
    memcpy(s + (k + 1), s, n * sizeof(*s));
    s[k + 1 + n] = (uint64_t)value;
    return n + 1;
}

size_t reserve_reserve64(uint64_t *s, size_t cap, size_t n, size_t k, size_t m) {
    if (m <= k || m > cap - (k + 1)) return k;
    memcpy(s + (k + 1), s, n * sizeof(*s));
    return m;
}
