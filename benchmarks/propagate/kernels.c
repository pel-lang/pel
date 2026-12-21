#include "propagate.h"

size_t propagate_consume(uint8_t *restrict data, size_t len, size_t used, uint8_t *restrict stash, size_t scratch, size_t at) {
    (void)len;
    if (!scratch) return SIZE_MAX;
    if (at >= used) return at;
    data[at] = stash[0];
    stash[0] = 0;
    return used;
}

size_t propagate_pair64(uint64_t *s, size_t len, size_t used, size_t first, size_t last, size_t partial) {
    if (used == len) return 0;
    s[used++] = first;
    if (used == len) return partial;
    s[used++] = last;
    return used;
}

size_t propagate_pair8(uint8_t *s, size_t len, size_t used, size_t first, size_t last, size_t partial) {
    if (used == len) return 0;
    s[used++] = (uint8_t)first;
    if (used == len) return partial;
    s[used++] = (uint8_t)last;
    return used;
}
