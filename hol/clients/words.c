#include "words.h"

static size_t edge(size_t i) {
    if (i < 6) return i;
    if (i < 9) return SIZE_MAX - (i - 6);
    return ((size_t)1 << (i == 9 ? 32 : 63));
}

static uint64_t word(size_t i) {
    return UINT64_C(0xd05f813aa7f4893d) * (i + 47);
}

static int trial(size_t n, size_t m, size_t b, size_t i) {
    uint64_t a[12], base[12];
    uint8_t mask[12];
    for (size_t k = 0; k < 12; k++) {
        a[k] = word(k);
        base[k] = word(144 + k);
        mask[k] = k % 2 ? 0 : 239;
    }
    size_t fallback = word(222);
    size_t value = word(n + 14 * m + 196 * b);
    size_t prior = i < n ? a[i + 1] : fallback;
    size_t other = i < b ? base[i + 1] : fallback;
    int hit = i < n && i < m && mask[i + 1] != 0;
    if (words_get(a + 1, n, i, fallback) != prior) return 3;
    if (words_lookup(i, mask + 1, m, a + 1, n, base + 1, b, fallback) != (hit ? prior : other)) return 4;
    if (words_lookup(i, mask + 1, m, a + 1, n, a + 1, n, fallback) != prior) return 5;
    int writable = i < n && i < m;
    if (words_put(a + 1, n, mask + 1, m, i, value) != (size_t)writable) return 6;
    if (words_lookup(i, mask + 1, m, a + 1, n, base + 1, b, fallback) != (writable ? value : other)) return 7;
    for (size_t k = 0; k < 12; k++) {
        int changed = writable && k == i + 1;
        if (a[k] != (changed ? value : word(k))) return 8;
        if (mask[k] != (changed ? 1 : k % 2 ? 0 : 239)) return 9;
        if (base[k] != word(144 + k)) return 10;
    }
    size_t prev = i >= n ? ~value : writable ? value : prior;
    if (words_exchange(a + 1, n, i, ~value) != prev) return 11;
    for (size_t k = 0; k < 12; k++) {
        if (a[k] != (i < n && k == i + 1 ? ~value : word(k))) return 12;
    }
    return 0;
}

static int pel_main(void) {
    if (sizeof(size_t) != words_width()) return 1;
    for (size_t a = 0; a < 11; a++) {
        for (size_t b = 0; b < 11; b++) {
            for (size_t c = 0; c < 11; c++) {
                size_t size = edge(a), offset = edge(b), request = edge(c);
                size_t available = offset < size ? size - offset : 0;
                size_t expected = request < available ? request : available;
                if (words_room(size, offset, request) != expected) return 2;
                for (size_t k = 0; k < 16; k++) {
                    int rc = trial(a, b, c, k <= 10 ? k : edge(k - 5));
                    if (rc) return rc;
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
