#include "buffers.h"

enum { SPACE = 288 };

static int check(uint8_t *buf, const uint8_t *before, size_t offset, size_t length,
                 size_t wrote, size_t want, const uint8_t *src, uint8_t byte) {
    if (wrote != want || want > length) return 0;
    for (size_t i = 0; i < SPACE; i++) {
        uint8_t expected = before[i];
        if (i >= offset && i - offset < want) expected = src ? src[i - offset] : byte;
        if (buf[i] != expected) return 0;
        buf[i] = before[i];
    }
    return 1;
}

static int pel_main(void) {
    uint8_t input[SPACE], before[SPACE], buf[SPACE];
    for (size_t i = 0; i < SPACE; i++) {
        input[i] = (uint8_t)(73 * i + 17);
        before[i] = buf[i] = (uint8_t)(151 * i + 233);
    }
    for (size_t n = 0; n <= 256; n++) {
        for (size_t m = 0; m <= 256; m++) {
            size_t off = (n * 31 + m) % 16 + 1;
            uint8_t *out = buf + off;
            const uint8_t *src = input + (n + 5 * m) % 17;
            const uint8_t *prior = before + off;
            size_t take = n < m ? n : m;
            size_t stop = n % 5 == 0 ? SIZE_MAX : (m * 113 + n) % 257;
            size_t value = n * 256 + m;
            size_t count = m == 256 ? SIZE_MAX : m;
            size_t pos = 0, result;
            result = buffers_copy_prefix(src, m, out, n);
            if (!check(buf, before, off, n, result, take, src, 0)) return 1;
            if (m <= n) {
                result = buffers_copy(src, m, out, n);
                if (!check(buf, before, off, n, result, m, src, 0)) return 2;
                while (pos < m && src[pos] != stop) pos++;
                result = buffers_copy_until(src, m, out, n, stop);
                if (!check(buf, before, off, n, result, pos, src, 0)) return 3;
            }
            result = buffers_clear(out, n);
            if (!check(buf, before, off, n, result, n, 0, 0)) return 4;
            result = buffers_fill(out, n, value);
            if (!check(buf, before, off, n, result, n, 0, (uint8_t)value)) return 5;
            result = buffers_fill_prefix(out, n, value, count);
            if (!check(buf, before, off, n, result, take, 0, (uint8_t)value)) return 6;
            pos = 0;
            while (pos < n && prior[pos] != stop) pos++;
            result = buffers_clear_until(out, n, stop);
            if (!check(buf, before, off, n, result, pos, 0, 0)) return 7;
            result = buffers_drop_prefix(out, n, count);
            if (!check(buf, before, off, n, result, n - take, prior + take, 0)) return 8;
            for (size_t j = 0; j < SPACE; j++) {
                if (input[j] != (uint8_t)(73 * j + 17)) return 9;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
