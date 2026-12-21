#include "rangelib.h"

static int pel_main(void) {
    const size_t edge[] = {0, 1, 2, 3, 4, 5, 6, UINT32_MAX, SIZE_MAX - 1, SIZE_MAX};
    uint8_t b[] = {0, 255, 33, 0, 255, 44};
    uint64_t w[] = {UINT64_MAX, 0, 1, UINT64_MAX, UINT32_MAX, 0};
    for (size_t len = 0; len <= 6; ++len) {
        for (size_t i = 0; i < sizeof(edge) / sizeof(*edge); ++i) {
            size_t k = edge[i], x = 0, y = 0;
            while (x < len && b[x] != k) ++x;
            while (y < len && w[y] != k) ++y;
            if (rangelib_find8(b, len, k) != x) return 1;
            if (rangelib_find64(w, len, k) != y) return 2;
            struct rangelib_result r = rangelib_lookup(b, len, k, ~k);
            if (r.tag != (k >= len) || r.payload != (k < len ? b[k] : ~k)) return 3;
            uint64_t target[6];
            for (size_t j = 0; j < 6; ++j) target[j] = w[j];
            struct rangelib_result peek = rangelib_peek(target, len, k);
            if (peek.tag != (k >= len) || peek.payload != (k < len ? w[k] : (k == len ? 2 : 1))) return 11;
            for (size_t j = 0; j < 6; ++j) if (target[j] != w[j]) return 12;
            uint64_t value = k < len ? ~w[k] : UINT64_MAX;
            if (rangelib_store(target, len, k, value) != (k >= len)) return 13;
            for (size_t j = 0; j < 6; ++j) {
                if (target[j] != (k < len && j == k ? value : w[j])) return 14;
            }
            for (size_t at = 0; at <= len; ++at) {
                size_t expect = len && at < len ? w[at] : k;
                if (rangelib_first(b, len, w, len, at, k) != expect) return 4;
                uint8_t save[6];
                uint64_t large[6];
                for (size_t j = 0; j < 6; ++j) { save[j] = b[j]; large[j] = w[j]; }
                int edit = at < len && k;
                if (rangelib_change8(b, len, at, k, 51) != (edit ? save[at] : 0)) return 5;
                if (rangelib_change64(w, len, at, k, ~k) != (edit ? large[at] : 0)) return 6;
                for (size_t j = 0; j < 6; ++j) {
                    if (b[j] != (edit && j == at ? 51 : save[j])) return 7;
                    if (w[j] != (edit && j == at ? ~k : large[j])) return 8;
                    b[j] = save[j];
                    w[j] = large[j];
                }
                size_t end = at;
                while (end < len && b[end] != k) ++end;
                if (rangelib_replace(b, len, at, k, 128) != end - at) return 9;
                for (size_t j = 0; j < 6; ++j) {
                    if (b[j] != (end < len && j == end ? 128 : save[j])) return 10;
                    b[j] = save[j];
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
