#include "vectors.h"
#include <string.h>

size_t vectors_push8(Bytes *v, size_t x) {
    if (v->len < v->cap) v->data[v->len++] = (uint8_t)x;
    return v->len;
}

size_t vectors_pop64(Words *v, uint64_t *value, size_t count) {
    (void)count;
    if (v->len) *value = v->data[--v->len];
    return v->len;
}

size_t vectors_set8(Bytes *v, size_t i, size_t x) {
    if (i < v->len) v->data[i] = (uint8_t)x;
    return v->len;
}

size_t vectors_get64(Words *v, size_t i, uint64_t *value, size_t count) {
    (void)count;
    if (i < v->len) *value = v->data[i];
    return v->len;
}

size_t vectors_extend8(Bytes *v, const uint8_t *src, size_t count) {
    if (count <= v->cap - v->len) {
        memcpy(v->data + v->len, src, count);
        v->len += count;
    }
    return v->len;
}

size_t vectors_extend64(Words *v, const uint64_t *src, size_t count) {
    if (count <= v->cap - v->len) {
        memcpy(v->data + v->len, src, sizeof(*src) * count);
        v->len += count;
    }
    return v->len;
}

static inline size_t resize(void *p, size_t *len, size_t cap, size_t width, size_t base,
                            size_t n, size_t k, size_t m) {
    if (m <= k) return k;
    size_t start = base + k == *len ? base : *len;
    if (m > cap - start) return k;
    uint8_t *data = p;
    if (start != base) memcpy(data + width * start, data + width * base, width * n);
    *len = start + m;
    return m;
}

size_t vectors_reserve8(Bytes *a, size_t base, size_t n, size_t k, size_t m) {
    return resize(a->data, &a->len, a->cap, 1, base, n, k, m);
}

size_t vectors_reserve64(Words *a, size_t base, size_t n, size_t k, size_t m) {
    return resize(a->data, &a->len, a->cap, 8, base, n, k, m);
}
