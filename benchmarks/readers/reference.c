#include <stddef.h>
#include <stdint.h>
#include <string.h>

size_t c_lookup(const uint8_t *p, size_t n, size_t at, size_t reserved) {
    (void)n;
    (void)reserved;
    return p[at];
}

size_t c_prefix(const uint8_t *p, size_t n, size_t a, size_t b) {
    (void)a;
    (void)b;
    if (!n)
        return 0;
    if (p[0] > 1)
        return 2;
    if (n < 3)
        return 1;
    if (!p[0] && p[2])
        return 2;
    size_t size = 3 + p[1] + p[2];
    return n < size ? 1 : size;
}

size_t c_command(const uint8_t *p, size_t n, size_t a, size_t b) {
    (void)a;
    (void)b;
    if (n < 3 || p[0] > 2 || (p[0] != 1 && p[2]))
        return 0;
    if (n != 3u + p[1] + p[2])
        return 0;
    return p[0] == 2 ? 2 : 1;
}

size_t c_header(const uint8_t *p, size_t n, size_t a, size_t b) {
    (void)a;
    (void)b;
    return n >= 10 && !memcmp(p, "pel-hol-3\n", 10);
}

size_t c_find_from(const uint8_t *p, size_t n, size_t target, size_t start) {
    for (size_t i = start; i < n; i++) {
        if (p[i] == target)
            return i;
    }
    return n;
}

size_t c_line_end(const uint8_t *p, size_t n, size_t start, size_t b) {
    (void)b;
    for (size_t i = start; i < n; i++) {
        if (p[i] == 10 || p[i] == 13)
            return i;
    }
    return n;
}
