#include "views.h"

static int pel_main(void) {
    uint8_t data[67];
    uint64_t words[67];
    for (size_t i = 0; i < 67; ++i) {
        data[i] = (uint8_t)(125 * i + 7);
        words[i] = UINT64_MAX - i;
    }
    for (size_t len = 0; len <= 64; ++len) {
        for (size_t pos = 0; pos <= len; ++pos) {
            for (size_t n = 0; n <= len - pos; ++n) {
                uint8_t *s = data + 1;
                if (views_length(s, len, pos, n) != n) return 1;
                if (n == 0) continue;
                if (views_extract(s, len, pos, n) != s[pos + n - 1]) return 2;
                if (views_limit(s, len, s + pos, n) != s[n - 1]) return 3;
                size_t v = SIZE_MAX - 997 * (pos + n) - 3 * len;
                uint8_t old = s[pos];
                if (views_patch(s, len, pos, n, v) != old || s[pos] != (uint8_t)v) return 4;
                s[pos] = old;
                if (views_replace(words + 1, len, pos, v) != UINT64_MAX - pos - 1 || words[pos + 1] != v) return 5;
                words[pos + 1] = UINT64_MAX - pos - 1;
                if (n >= 2) {
                    uint8_t next = s[pos + 1];
                    if (views_put16(s, len, pos, v) != pos + 2 || s[pos] != (uint8_t)v || s[pos + 1] != (uint8_t)(v >> 8)) return 6;
                    s[pos] = old;
                    s[pos + 1] = next;
                }
                for (size_t i = 0; i < 67; ++i) {
                    if (data[i] != (uint8_t)(125 * i + 7) || words[i] != UINT64_MAX - i) return 7;
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
