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

size_t c_journal(const uint8_t *p, size_t n, size_t a, size_t b) {
    (void)a;
    (void)b;
    size_t at = 0;
    while (n - at >= 4) {
        if (!memcmp(p + at, "DONE", 4)) {
            at += 4;
            continue;
        }
        if (n - at < 8 || memcmp(p + at, "DATA", 4))
            break;
        uint32_t length;
        memcpy(&length, p + at + 4, sizeof length);
        if (length > n - at - 8)
            break;
        at += 8 + (size_t)length;
    }
    return at;
}

size_t c_record_size(const uint8_t *p, size_t n, size_t at, size_t unused) {
    (void)unused;
    if (at > n || n - at < 4)
        return 0;
    uint32_t length = (uint32_t)p[at] | (uint32_t)p[at + 1] << 8 |
                      (uint32_t)p[at + 2] << 16 | (uint32_t)p[at + 3] << 24;
    size_t size = (size_t)length + 4;
    return size <= n - at ? size : 0;
}

size_t c_find_block(const uint8_t *p, size_t n, size_t start, size_t unused) {
    (void)unused;
    for (size_t i = start; i < n && n - i >= 7; ++i)
        if (!memcmp(p + i, "\nbegin\n", 7))
            return i;
    return n;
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

size_t c_next_line(const uint8_t *p, size_t n, size_t start, size_t b) {
    (void)b;
    for (size_t i = start; i < n; ++i) {
        if (p[i] == '\n')
            return i + 1;
    }
    return 0;
}

size_t c_field_end(const uint8_t *p, size_t n, size_t start, size_t limit) {
    (void)n;
    for (size_t i = start; i < limit; ++i) {
        if (p[i] == ' ')
            return i;
    }
    return limit;
}

size_t c_parse_index(const uint8_t *p, size_t n, size_t a, size_t b) {
    (void)a;
    (void)b;
    const size_t invalid = (size_t)INT64_MAX + 1;
    size_t value = 0;
    for (size_t i = 0; i < n; ++i) {
        unsigned digit = p[i] - '0';
        if (digit > 9 || value > INT64_MAX / 10 || (value == INT64_MAX / 10 && digit > 7))
            return invalid;
        value = value * 10 + digit;
    }
    return n ? value : invalid;
}

size_t c_read_be32(const uint8_t *p, size_t n, size_t a, size_t b) {
    (void)a;
    (void)b;
    size_t value = 0;
    for (size_t i = 0; i < n; ++i) {
        if (value > UINT32_MAX / 256)
            return (size_t)UINT32_MAX + 1;
        value = value * 256 + p[i];
    }
    return value;
}

size_t c_field_index(const uint8_t *p, size_t n, size_t sep, size_t b) {
    const uint8_t *stop = sep <= UINT8_MAX ? memchr(p, (int)sep, n) : NULL;
    return c_parse_index(p, stop ? (size_t)(stop - p) : n, 0, b);
}

size_t c_operand(const uint8_t *p, size_t n, size_t at, size_t b) {
    return c_field_index(p + at, n - at, ' ', b);
}

size_t c_read_size(const uint8_t *p, size_t n, size_t at, size_t b) {
    (void)n;
    (void)b;
    uint32_t value;
    memcpy(&value, p + at, sizeof value);
    return __builtin_bswap32(value);
}

size_t c_common(uint8_t *p, size_t n, const uint8_t *q, size_t m) {
    size_t i = 0;
    while (i < n && i < m && p[i] == q[i])
        ++i;
    return i;
}

size_t c_copy_bytes(uint8_t *dst, size_t capacity, const uint8_t *src, size_t n) {
    (void)capacity;
    memcpy(dst, src, n);
    return n;
}

uint8_t c_equal(const uint8_t *p, size_t n, const uint8_t *q, size_t m) {
    return n == m && memcmp(p, q, n) == 0;
}

size_t c_copy_value(uint8_t *dst, size_t capacity, const uint8_t *src, size_t n) {
    if (n > 255 || n > capacity)
        return 0;
    return c_copy_bytes(dst, capacity, src, n);
}

size_t c_try_encode(uint8_t *dst, size_t cap, const uint8_t *src, size_t n) {
    if (cap < 4 || n > cap - 4 || n > UINT32_MAX)
        return 0;
    memcpy(dst + 4, src, n);
    uint32_t size = (uint32_t)n;
    memcpy(dst, &size, sizeof size);
    return n + 4;
}

uint8_t c_field_is(const uint8_t *p, size_t n, const uint8_t *q, size_t m, size_t sep) {
    const uint8_t *stop = sep <= UINT8_MAX ? memchr(p, (int)sep, n) : NULL;
    size_t len = stop ? (size_t)(stop - p) : n;
    return len == m && memcmp(p, q, m) == 0;
}
