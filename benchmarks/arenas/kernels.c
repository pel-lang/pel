#include "arenas.h"
#include <string.h>

size_t arenas_take(Arena *a, size_t n, size_t k) {
    if (n > k || k > a->cap - a->len) return 0;
    a->len += k;
    return n + 1;
}

size_t arenas_grow(Arena *a, size_t n, size_t k, size_t m) {
    size_t room = a->cap - a->len;
    if (n > k || k > room) return 0;
    if (m > k && m <= room) k = m;
    a->len += k;
    return k;
}

size_t arenas_release_pair(Arena *a, size_t k) {
    return k < a->cap - a->len ? k + 1 : 0;
}

size_t arenas_rollback(Arena *a, size_t k) {
    return k <= a->cap - a->len ? a->len + k : 0;
}

static size_t relocate(void *data, size_t width, size_t *restrict used, size_t cap, size_t n, size_t m) {
    const size_t base = *used, next = base + n + 1;
    if (m <= n || m > cap - next) {
        *used = next;
        return n;
    }
    uint8_t *p = data;
    memcpy(p + next * width, p + base * width, n * width);
    *used = next + m;
    return m;
}

size_t arenas_relocate(Arena *a, size_t n, size_t m) {
    return relocate(a->data, sizeof(*a->data), &a->len, a->cap, n, m);
}

size_t arenas_relocate_words(Words *a, size_t n, size_t m) {
    return relocate(a->data, sizeof(*a->data), &a->len, a->cap, n, m);
}
