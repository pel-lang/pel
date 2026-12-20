#include "views.h"

size_t views_extract(const uint8_t *s, size_t len, size_t at, size_t count) {
    (void)len;
    const uint8_t *block = s + at;
    return block[count - 1];
}

size_t views_length(const uint8_t *s, size_t len, size_t start, size_t count) {
    (void)s;
    (void)len;
    (void)start;
    return count;
}

size_t views_limit(const uint8_t *s, size_t len, const uint8_t *key, size_t count) {
    (void)len;
    (void)key;
    return s[count - 1];
}

size_t views_patch(uint8_t *s, size_t len, size_t at, size_t count, size_t value) {
    (void)len;
    (void)count;
    uint8_t before = s[at];
    s[at] = (uint8_t)value;
    return before;
}

size_t views_put16(uint8_t *s, size_t len, size_t at, size_t value) {
    (void)len;
    s[at] = (uint8_t)value;
    s[at + 1] = (uint8_t)(value >> 8);
    return at + 2;
}

size_t views_replace(uint64_t *s, size_t len, size_t at, size_t value) {
    (void)len;
    uint64_t before = s[at];
    s[at] = value;
    return before;
}
