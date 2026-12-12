#include "slices.h"

enum { SPACE = 288 };

static uint64_t word(size_t i) {
    return UINT64_MAX - UINT64_C(0xceb8e902a2abc995) * i;
}

static uint8_t byte(size_t i) {
    return (uint8_t)(i * 57 + 81);
}

static size_t match(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    uint8_t present[256];
    for (size_t i = 0; i < 256; i++) present[i] = 0;
    for (size_t i = 0; i < m; i++) present[b[i]] = 1;
    for (size_t i = 0; i < n; i++) if (present[a[i]]) return i;
    return n;
}

static int check(uint8_t *buf, uint8_t *ref) {
    for (size_t i = 0; i < SPACE; i++) {
        if (buf[i] != ref[i]) return 0;
        buf[i] = ref[i] = byte(i + 19);
    }
    return 1;
}

static int pel_main(void) {
    uint8_t src[SPACE], buf[SPACE], ref[SPACE];
    uint64_t values[SPACE], record[SPACE];
    for (size_t k = 0; k < SPACE; k++) {
        src[k] = byte(k);
        ref[k] = buf[k] = byte(k + 19);
        values[k] = word(k);
    }
    for (size_t n = 0; n <= 128; n++) {
        for (size_t m = 0; m <= 128; m++) {
            size_t lo = 1 + (m + n * 13) % 16;
            size_t total = n + m;
            size_t cap = total + (m + n * 3) % 8;
            size_t width = total + 1;
            size_t block = m == 128 ? SIZE_MAX : m + 1;
            size_t tag = n == m ? SIZE_MAX : word(129 * n + m);
            const uint8_t *a = src + lo;
            const uint8_t *b = m % 3 ? src + (n * 71 + m * 11) % 153 : a;
            uint8_t *out = buf + lo;
            int repeated = m < n && m > 0;
            if (repeated) values[lo + m] = values[lo + m / 2];
            if (slices_first_repeat(values + lo, n) != (repeated ? m : n)) return 1;
            for (size_t i = 0; i < SPACE; i++) {
                uint64_t expected = word(repeated && i == lo + m ? lo + m / 2 : i);
                if (values[i] != expected) return 2;
                record[i] = word(i + 288);
            }
            values[lo + m] = word(lo + m);
            if (slices_first_of(a, n, b, m) != match(a, n, b, m)) return 3;
            if (slices_init_record(record + lo, n, tag) != n) return 4;
            for (size_t i = 0; i < SPACE; i++) {
                uint64_t v = i < lo || i >= lo + n ? word(i + 288) : i == lo ? tag : 0;
                if (record[i] != v) return 5;
            }
            for (size_t i = 0; i < total; i++) ref[lo + i] = i < n ? a[i] : b[i - n];
            if (slices_concat(a, n, b, m, out, cap) != total || !check(buf, ref)) return 6;
            for (size_t i = 0; i < cap; i++) ref[lo + i] = i < n ? a[i] : 0;
            if (slices_copy_pad(a, n, out, cap) != n || !check(buf, ref)) return 7;
            ref[lo] = (uint8_t)tag;
            for (size_t i = 0; i < total; i++) ref[lo + i + 1] = i < n ? a[i] : 0;
            if (slices_write_field(a, n, out, width, tag) != n + 1 || !check(buf, ref)) return 8;
            for (size_t i = 0; i < cap; i++) ref[lo + i] = 0;
            if (slices_clear_blocks(out, cap, block) != cap || !check(buf, ref)) return 9;
            for (size_t i = 0; i < SPACE; i++) if (src[i] != byte(i)) return 10;
        }
    }
    return 0;
}

#include "pel_main.h"
