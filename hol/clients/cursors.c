#include "cursors.h"

enum { N = 17 };

static int pel_main(void) {
    for (size_t p = 1; p < N; ++p) {
        for (size_t width = 1; width <= N - p; ++width) {
            for (size_t used = 0; used <= width; ++used) {
                uint64_t tags[N], v[] = {p, width, 13, used};
                uint8_t data[N];
                for (size_t j = 0; j < N; ++j) {
                    tags[j] = j == 0 ? 15 : p <= j && j < p + width ? 13 : 9;
                    data[j] = (uint8_t)(j * 7 + 5);
                }
                for (size_t j = 0; j < N; ++j) {
                    size_t want = p <= j && j < p + used ? j - p : used;
                    if (cursors_position8(v, 4, tags, N, data, N, data[j]) != want) return 1;
                    if (cursors_index8(v, 4, tags, N, data, N, j, SIZE_MAX) != (j < used ? (size_t)data[p + j] : SIZE_MAX)) return 2;
                }
                if (cursors_position8(v, 4, tags, N, data, N, SIZE_MAX) != used) return 3;
                if (cursors_index8(v, 4, tags, N, data, N, SIZE_MAX, 1000) != 1000) return 4;
                if (!cursors_overwrite8(v, 4, tags, N, data, N, 231)) return 5;
                if (cursors_position8(v, 4, tags, N, data, N, 231) != 0) return 6;
                if (cursors_drain8(v, 4, tags, N, data, N, 777) != (used ? 231 : 777)) return 7;
                for (size_t j = 0; j < 4; ++j) if (v[j]) return 8;
                for (size_t j = 0; j < N; ++j) {
                    if (tags[j] != (j == 0 ? 15u : p <= j && j < p + width ? 0u : 9u)) return 9;
                    if (data[j] != (p <= j && j < p + used ? 231u : j * 7 + 5)) return 10;
                }
            }
        }
    }
    uint64_t v[] = {1, 2, 8, 2}, tags[] = {8, 8, 8, 8}, words[] = {0, SIZE_MAX, 1, 2};
    if (cursors_index64(v, 4, tags, 4, words, 4, 0, 0)) return 11;
    if (cursors_overwrite64(v, 4, tags, 4, words, 4, 67)) return 12;
    if (cursors_drain64(v, 4, tags, 4, words, 4, 0) || v[0] != 1 || tags[1] != 8) return 13;
    tags[3] = 0;
    if (cursors_position64(v, 4, tags, 4, words, 4, SIZE_MAX)) return 14;
    if (cursors_drain64(v, 4, tags, 4, words, 4, 0) != SIZE_MAX) return 15;
    return 0;
}

#include "pel_main.h"
