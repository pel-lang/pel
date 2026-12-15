#include "sequence.h"
#include <string.h>

size_t sequence_append8(uint8_t *s, size_t cap, size_t n, size_t k, const uint8_t *src, size_t count) {
    (void)cap;
    size_t len = count < k - n ? count : k - n;
    memcpy(s + n, src, len * sizeof(*s));
    return n + len;
}

size_t sequence_fill8(uint8_t *s, size_t cap, size_t n, size_t k, size_t value) {
    (void)cap;
    memset(s + n, (uint8_t)value, k - n);
    return k;
}

size_t sequence_replace8(uint8_t *s, size_t cap, size_t n, size_t k, size_t m, size_t value) {
    (void)cap;
    if (m > n || m >= k) return n;
    s[m] = (uint8_t)value;
    return m + 1;
}

size_t sequence_strip8(uint8_t *s, size_t cap, size_t n, size_t value) {
    (void)cap;
    while (n && s[n - 1] == value) --n;
    return n;
}

size_t sequence_append64(uint64_t *s, size_t cap, size_t n, size_t k, const uint64_t *src, size_t count) {
    (void)cap;
    size_t len = count < k - n ? count : k - n;
    memcpy(s + n, src, len * sizeof(*s));
    return n + len;
}

size_t sequence_fill64(uint64_t *s, size_t cap, size_t n, size_t k, size_t value) {
    (void)cap;
    for (size_t i = n; i < k; ++i) s[i] = value;
    return k;
}

size_t sequence_replace64(uint64_t *s, size_t cap, size_t n, size_t k, size_t m, size_t value) {
    (void)cap;
    if (m > n || m >= k) return n;
    s[m] = (uint64_t)value;
    return m + 1;
}

size_t sequence_strip64(uint64_t *s, size_t cap, size_t n, size_t value) {
    (void)cap;
    while (n && s[n - 1] == value) --n;
    return n;
}
