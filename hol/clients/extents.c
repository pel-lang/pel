#include "extents.h"

enum { SLOTS = 9, N = SLOTS + 1 };

static size_t search(unsigned mask, size_t want) {
    if (!want || want > SLOTS) return 0;
    for (size_t i = 0; i <= SLOTS - want; ++i) {
        if (!((mask >> i) & ((1U << want) - 1))) return i + 1;
    }
    return 0;
}

static int pel_main(void) {
    uint64_t tags[N];
    for (unsigned mask = 0; mask < 1U << SLOTS; ++mask) {
        for (size_t words = 0; words < 2; ++words) {
            size_t scale = words ? 8 : 64;
            for (size_t b = 0; b <= SLOTS + 1; ++b) {
                for (size_t edge = 0; edge < 3; ++edge) {
                    size_t size = b * scale + edge - 1;
                    size_t units = size / scale + (size % scale != 0);
                    if ((words ? extents_span64(size) : extents_span8(size)) != units) return 1;
                    size_t p = search(mask, units);
                    tags[0] = UINT64_MAX - 1;
                    for (size_t i = 1; i < N; ++i) tags[i] = (mask >> (i - 1)) & 1;
                    if ((words ? extents_allocate64(tags, N, size) : extents_allocate8(tags, N, size)) != p) return 2;
                    if (tags[0] != UINT64_MAX - (p == 0)) return 3;
                    if (p) {
                        if (extents_allocate8(tags, N, 1) || extents_allocate64(tags, N, 1)) return 4;
                        if ((words ? extents_check64(tags, N, p, size, UINT64_MAX) :
                                     extents_check8(tags, N, p, size, UINT64_MAX)) != 1) return 5;
                        for (size_t i = p; i < p + units; ++i)
                            if (tags[i] != UINT64_MAX) return 6;
                        if ((words ? extents_release64(tags, N, p, size, UINT64_MAX) :
                                     extents_release8(tags, N, p, size, UINT64_MAX)) != 1) return 7;
                    }
                    for (size_t i = 1; i < N; ++i)
                        if (tags[i] != ((mask >> (i - 1)) & 1)) return 8;
                }
            }
        }
    }
    uint64_t m[] = {7, 0, 7, 7, 0};
    _Alignas(64) uint8_t bytes[256];
    for (size_t i = 0; i < 256; ++i) bytes[i] = (uint8_t)i;
    if (extents_resize8(m, 5, bytes, 256, 2, 89, 7, 129) != 1) return 9;
    for (size_t i = 0; i < 256; ++i) if (bytes[i] != (i < 89 ? i + 64 : i)) return 10;
    if (extents_read8(m, 5, bytes, 256, 7, 88, SIZE_MAX) != SIZE_MAX) return 11;
    if (!extents_write8(m, 5, bytes, 256, 8, 88, 99) || bytes[88] != 99) return 12;
    if (extents_write8(m, 5, bytes, 256, 8, 192, 2)) return 13;
    if (extents_read8(m, 5, bytes, 88, 8, 88, SIZE_MAX) != SIZE_MAX) return 14;
    _Alignas(64) uint64_t words[32];
    for (size_t i = 0; i < 32; ++i) words[i] = UINT64_MAX - i;
    if (extents_resize64(m, 5, words, 32, 1, 22, 8, 33)) return 15;
    if (m[0] != 8 || m[1] != 8 || m[2] != 8 || m[3] != 8 || m[4] != 0) return 16;
    if (extents_resize64(m, 5, words, 32, 1, 22, 8, 3) != 1) return 17;
    if (extents_read64(m, 5, words, 32, 9, 2, 0) != UINT64_MAX - 2) return 18;
    if (extents_write64(m, 5, words, 32, 8, 2, 0)) return 19;
    if (!extents_write64(m, 5, words, 32, 9, 0, 13) || words[0] != 13) return 20;
    if (extents_read64(m, 5, words, 32, 9, SIZE_MAX, 42) != 42) return 21;
    return 0;
}

#include "pel_main.h"
