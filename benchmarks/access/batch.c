#include "batch.h"
#include <string.h>

size_t batch_join8(uint8_t *s, size_t cap, size_t n, const uint8_t *src, size_t length) {
    if (length > cap - n) return n;
    if (length) memcpy(s + n, src, length * sizeof(*s));
    return n + length;
}

size_t batch_join64(uint64_t *s, size_t cap, size_t n, const uint64_t *src, size_t length) {
    if (length > cap - n) return n;
    if (length) memcpy(s + n, src, length * sizeof(*s));
    return n + length;
}

size_t batch_push_all8(uint8_t *s, size_t cap, size_t n, const uint8_t *src, size_t length) {
    if (length > cap - n) return n;
    if (length) memcpy(s + n, src, length * sizeof(*s));
    return n + length;
}

size_t batch_push_all64(uint64_t *s, size_t cap, size_t n, const uint64_t *src, size_t length) {
    if (length > cap - n) return n;
    if (length) memcpy(s + n, src, length * sizeof(*s));
    return n + length;
}

size_t batch_gather8(uint8_t *s, size_t cap, size_t n, const uint8_t *src, size_t length, size_t start, size_t count) {
    if (start > length || count > length - start || count > cap - n) return n;
    if (count) memcpy(s + n, src + start, count * sizeof(*s));
    return n + count;
}

size_t batch_gather64(uint64_t *s, size_t cap, size_t n, const uint64_t *src, size_t length, size_t start, size_t count) {
    if (start > length || count > length - start || count > cap - n) return n;
    if (count) memcpy(s + n, src + start, count * sizeof(*s));
    return n + count;
}

size_t batch_window8(uint8_t *s, size_t cap, size_t n, const uint8_t *src, size_t length, size_t start, size_t count) {
    if (start > length || count > length - start || count > cap - n) return n;
    if (count) memcpy(s + n, src + start, count * sizeof(*s));
    return n + count;
}

size_t batch_window64(uint64_t *s, size_t cap, size_t n, const uint64_t *src, size_t length, size_t start, size_t count) {
    if (start > length || count > length - start || count > cap - n) return n;
    if (count) memcpy(s + n, src + start, count * sizeof(*s));
    return n + count;
}

size_t batch_grow_batch8(uint8_t *s, size_t cap, size_t n, const uint8_t *src, size_t length, size_t k) {
    (void)k;
    if (length > cap - n) return n;
    if (length) memcpy(s + n, src, length * sizeof(*s));
    return n + length;
}

size_t batch_grow_batch64(uint64_t *s, size_t cap, size_t n, const uint64_t *src, size_t length, size_t k) {
    (void)k;
    if (length > cap - n) return n;
    if (length) memcpy(s + n, src, length * sizeof(*s));
    return n + length;
}

size_t batch_replace_tail8(uint8_t *s, size_t cap, size_t n, const uint8_t *src, size_t length, size_t cut) {
    if (length > cap - cut) return n;
    if (length) memcpy(s + cut, src, length * sizeof(*s));
    return cut + length;
}

size_t batch_replace_tail64(uint64_t *s, size_t cap, size_t n, const uint64_t *src, size_t length, size_t cut) {
    if (length > cap - cut) return n;
    if (length) memcpy(s + cut, src, length * sizeof(*s));
    return cut + length;
}
