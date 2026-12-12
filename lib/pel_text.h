#ifndef PEL_TEXT_H
#define PEL_TEXT_H
#include <stdint.h>
#include <stddef.h>

static inline int pel_byte(const uint8_t *line, size_t n, size_t *pos, uint8_t *out) {
    if (*pos >= n || line[(*pos)++] != ' ') return 0;
    size_t start = *pos;
    unsigned x = 0;
    while (*pos < n && line[*pos] >= '0' && line[*pos] <= '9') {
        x = 10 * x + line[(*pos)++] - '0';
        if (x > 255 || *pos - start > 3) return 0;
    }
    *out = (uint8_t)x;
    return *pos != start;
}

static inline size_t pel_number(uint8_t *out, uint8_t x) {
    size_t i = 0;
    out[i++] = ' ';
    if (x >= 100) out[i++] = '0' + x / 100;
    if (x >= 10) out[i++] = '0' + x / 10 % 10;
    out[i++] = '0' + x % 10;
    return i;
}

static inline size_t pel_text(uint8_t *out, const char *s) {
    size_t n = 0;
    while (*s) out[n++] = (uint8_t)*s++;
    return n;
}

#endif
