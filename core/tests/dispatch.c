#include <stdint.h>
#include <stddef.h>

extern size_t inspect(const uint8_t *, size_t, size_t, size_t, uintptr_t, size_t, size_t, size_t);

size_t parse_index(const uint8_t *s, size_t n) {
    return inspect(s, n, 0, 0, 0, 0, 1, 0);
}

size_t read_be32(const uint8_t *s, size_t n) {
    return inspect(s, n, 1, 0, 0, 0, 1, 0);
}

size_t field_end(const uint8_t *s, size_t n, size_t start, size_t limit) {
    return inspect(s, n, start, limit, 0, 0, 1, 1);
}

size_t next_line(const uint8_t *s, size_t n, size_t start) {
    return inspect(s, n, start, 0, 1, 0, 1, 1);
}

size_t token_is(const uint8_t *s, size_t n, size_t start, size_t end,
                const uint8_t *key, size_t size) {
    return inspect(s, n, start, end, (uintptr_t)key, size, 0, 0);
}
