#include "search.h"

static int pel_main(void) {
    uint64_t words[148];
    uint8_t bytes[148];
    for (size_t j = 0; j < 148; j++) {
        words[j] = j * j;
        bytes[j] = (uint8_t)(j * 19 % 41);
    }
    for (size_t n = 0; n <= 128; n++) {
        for (size_t k = 0; k <= 130; k++) {
            size_t off = 1 + (n + k) % 16;
            size_t i = k == 130 ? SIZE_MAX : k;
            size_t fallback = SIZE_MAX - n;
            const uint8_t *b = bytes + off;
            const uint64_t *w = words + off;
            if (search_read_word(w, n, i, fallback) != (i < n ? w[i] : fallback)) return 1;
            if (search_read_byte(b, n, i, fallback) != (i < n ? b[i] : fallback)) return 2;
            size_t x = i < n ? w[i] : fallback;
            size_t y = i < n ? b[i] : fallback;
            size_t ix = 0, iy = 0;
            while (ix < n && w[ix] != x) ix++;
            while (iy < n && b[iy] != y) iy++;
            if (search_find_word(w, n, x) != ix) return 3;
            if (search_find_byte(b, n, y) != iy) return 4;
            if (n && search_head_sum(b, n, w, n) != b[0] + w[0]) return 5;
        }
    }
    for (size_t j = 0; j < 148; j++) {
        if (words[j] != j * j || bytes[j] != j * 19 % 41) return 6;
    }
    return 0;
}

#include "pel_main.h"
