#include "rangebuf.h"

static uint64_t word(size_t i, size_t n) {
    return (i + 3 * n + 1) * UINT64_C(0x94d049bb133111eb);
}

static int examine(size_t n, size_t used, size_t pos, size_t count) {
    uint8_t bytes[536];
    uint64_t words[536];
    size_t offset = 1 + (pos + count) % 16;
    size_t len = n + offset + 4;
    size_t value = count ? SIZE_MAX - pos : 0;
    for (size_t insert = 0; insert < 2; ++insert) {
        for (size_t k = 0; k < len; ++k) {
            words[k] = word(k, n);
            bytes[k] = (uint8_t)words[k];
        }
        size_t ok = count <= (insert ? n - used : used - pos);
        if (insert) {
            if (rangebuf_insert8(bytes + offset, n, used, pos, count, (uint8_t)value) != ok) return 1;
            if (rangebuf_insert64(words + offset, n, used, pos, count, value) != ok) return 2;
        } else {
            if (rangebuf_erase8(bytes + offset, n, used, pos, count) != ok) return 3;
            if (rangebuf_erase64(words + offset, n, used, pos, count) != ok) return 4;
        }
        for (size_t k = 0; k < len; ++k) {
            uint64_t want = word(k, n);
            if (ok && k >= offset + pos) {
                if (insert && k < offset + used + count)
                    want = k < offset + pos + count ? value : word(k - count, n);
                if (!insert && k < offset + used)
                    want = k < offset + used - count ? word(k + count, n) : 0;
            }
            if (words[k] != want || bytes[k] != (uint8_t)want) return 5;
        }
    }
    return 0;
}

static int pel_main(void) {
    for (size_t n = 0; n <= 12; ++n)
        for (size_t used = 0; used <= n; ++used)
            for (size_t pos = 0; pos <= used; ++pos) {
                for (size_t count = 0; count <= n + 1; ++count)
                    if (examine(n, used, pos, count)) return 1;
                if (examine(n, used, pos, SIZE_MAX)) return 2;
            }
    for (size_t power = 5; power <= 9; ++power)
        for (size_t n = (1u << power) - 1; n <= (1u << power) + 1; ++n) {
            size_t used = n * 2 / 3;
            size_t positions[] = {0, 1, used / 2, used - 1, used};
            for (size_t i = 0; i < 5; ++i) {
                size_t pos = positions[i];
                size_t counts[] = {0, 1, used - pos, used - pos + 1, n - used, n - used + 1, SIZE_MAX};
                for (size_t j = 0; j < 7; ++j)
                    if (examine(n, used, pos, counts[j])) return 3;
            }
        }
    return 0;
}

#include "pel_main.h"
