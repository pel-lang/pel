#include "entries.h"
#include "../copy.h"

ROW(entries, item, 16)
ROW(entries, wire, 5)

size_t entries_keyitem(const uint8_t *s, size_t n, size_t at) {
    (void)n;
    uint32_t x;
    memcpy(&x, s + at + 4, sizeof(x));
    return x;
}

size_t entries_keywire(const uint8_t *s, size_t n, size_t at) {
    (void)n;
    uint32_t x;
    memcpy(&x, s + at + 1, sizeof(x));
    return __builtin_bswap32(x);
}
