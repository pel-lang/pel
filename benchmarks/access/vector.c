#include "vector.h"
#include <string.h>

size_t vector_push8(uint8_t *s, size_t cap, size_t n, size_t k, size_t v) {
    (void)cap;
    if (n >= k) return n;
    s[n] = (uint8_t)v;
    return n + 1;
}

size_t vector_truncate8(uint8_t *s, size_t cap, size_t n, size_t k, size_t m) {
    (void)s;
    (void)cap;
    (void)k;
    return m <= n ? m : n;
}

size_t vector_reserve8(uint8_t *s, size_t cap, size_t n, size_t k, size_t m) {
    (void)s;
    return n <= m && m <= cap ? m : k;
}

size_t vector_relocate8(uint8_t *s, size_t cap, size_t n, size_t k) {
    if (k + 1 > cap - (k + 1)) return k;
    memcpy(s + k + 1, s, n * sizeof(*s));
    return k + 1;
}

size_t vector_extend8(uint8_t *s, size_t cap, size_t n, size_t k, size_t v) {
    if (k + 1 > cap - (k + 1)) return n;
    memcpy(s + k + 1, s, n * sizeof(*s));
    s[k + 1 + n] = (uint8_t)v;
    return n + 1;
}

size_t vector_push64(uint64_t *s, size_t cap, size_t n, size_t k, size_t v) {
    (void)cap;
    if (n >= k) return n;
    s[n] = (uint64_t)v;
    return n + 1;
}

size_t vector_truncate64(uint64_t *s, size_t cap, size_t n, size_t k, size_t m) {
    (void)s;
    (void)cap;
    (void)k;
    return m <= n ? m : n;
}

size_t vector_reserve64(uint64_t *s, size_t cap, size_t n, size_t k, size_t m) {
    (void)s;
    return n <= m && m <= cap ? m : k;
}

size_t vector_relocate64(uint64_t *s, size_t cap, size_t n, size_t k) {
    if (k + 1 > cap - (k + 1)) return k;
    memcpy(s + k + 1, s, n * sizeof(*s));
    return k + 1;
}

size_t vector_extend64(uint64_t *s, size_t cap, size_t n, size_t k, size_t v) {
    if (k + 1 > cap - (k + 1)) return n;
    memcpy(s + k + 1, s, n * sizeof(*s));
    s[k + 1 + n] = (uint64_t)v;
    return n + 1;
}
