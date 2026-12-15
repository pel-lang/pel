#include "resize.h"
#include <string.h>

size_t resize_adjust8(uint8_t *s, size_t cap, size_t n, size_t k) {
    if (k <= n) return k;
    if (k > cap - n - 1) return n;
    memcpy(s + n + 1, s, n * sizeof(*s));
    return k;
}

size_t resize_tail8(uint8_t *s, size_t cap, size_t p, size_t n, size_t k) {
    (void)s;
    return k <= cap - p ? k : n;
}

size_t resize_relocate8(uint8_t *s, size_t cap, size_t p, size_t n, size_t k) {
    (void)cap;
    memcpy(s, s + p, n * sizeof(*s));
    return k;
}

size_t resize_append8(uint8_t *s, size_t cap, size_t n, size_t v) {
    if (n + 1 > cap - n - 1) return n;
    memcpy(s + n + 1, s, n * sizeof(*s));
    s[n + 1 + n] = (uint8_t)v;
    return n + 1;
}

size_t resize_observe8(uint8_t *s, size_t cap, size_t n) {
    if (n + 1 > cap - n - 1) return s[0];
    memcpy(s + n + 1, s, n * sizeof(*s));
    return s[n + 1];
}

size_t resize_adjust64(uint64_t *s, size_t cap, size_t n, size_t k) {
    if (k <= n) return k;
    if (k > cap - n - 1) return n;
    memcpy(s + n + 1, s, n * sizeof(*s));
    return k;
}

size_t resize_tail64(uint64_t *s, size_t cap, size_t p, size_t n, size_t k) {
    (void)s;
    return k <= cap - p ? k : n;
}

size_t resize_relocate64(uint64_t *s, size_t cap, size_t p, size_t n, size_t k) {
    (void)cap;
    memcpy(s, s + p, n * sizeof(*s));
    return k;
}

size_t resize_append64(uint64_t *s, size_t cap, size_t n, size_t v) {
    if (n + 1 > cap - n - 1) return n;
    memcpy(s + n + 1, s, n * sizeof(*s));
    s[n + 1 + n] = (uint64_t)v;
    return n + 1;
}

size_t resize_observe64(uint64_t *s, size_t cap, size_t n) {
    if (n + 1 > cap - n - 1) return s[0];
    memcpy(s + n + 1, s, n * sizeof(*s));
    return s[n + 1];
}
