#include "utext.h"

#ifndef PEL_HIGH
#define PEL_HIGH 0
#endif

enum { N = 13, FIVE = PEL_HIGH ? 8 : 5, SIX = PEL_HIGH ? 7 : 5, SEVEN = PEL_HIGH ? 6 : 5 };

static int pel_main(void) {
    uint64_t tags[N] = {2, 1, 1, 2, 2}, v[4] = {1, 2, 1, 2}, stale[4] = {1, 2, 1, 2};
    uint8_t data[N] = {255, 0xc2, 0xa3, 0xd8, 0xff};
    const uint8_t add[] = {0xed, 0x95, 0x9c, 0xf0, 0x9f, 0x98, 0x80};
    const uint8_t bad[] = {0xed, 0xa0, 0x80};
    if (utext_step(add, 7, 0) != 3 || utext_step(add, 7, 3) != 4 || utext_step(add, 7, SIZE_MAX)) return 1;
    if (utext_validated(bad, 3, 0, 3) || !utext_validated(data, N, 1, 2)) return 2;
    if (utext_join(v, 4, tags, N, data, N, bad, 3) || v[3] != 2 || tags[0] != 2) return 3;
    if (utext_join(v, 4, tags, N, data, N, add, 7) || v[0] != 1 || tags[0] != 2) return 4;
    if (utext_join(v, 4, tags, N, data, N, add, 3) != FIVE) return 5;
    if (v[1] != 5 || v[2] != 3 || v[3] != 5 || tags[1] || tags[2] || data[4] != 255) return 6;
    if (utext_join(stale, 4, tags, N, data, N, add, 0) || utext_truncate(stale, 4, tags, N, data, N, 0)) return 7;
    if (utext_truncate(v, 4, tags, N, data, N, 3) || v[3] != 5) return 8;
    if (!utext_truncate(v, 4, tags, N, data, N, 2) || utext_join(v, 4, tags, N, data, N, add + 3, 4) != SIX) return 9;
    if (v[1] != 6 || v[2] != 4 || data[SIX + 1] != 0xa3 || data[SIX + 5] != 0x80) return 10;
    if (!utext_append8(v, 4, tags, N, data, N, bad, 1) || v[3] != 7) return 11;
    if (utext_join(v, 4, tags, N, data, N, add, 0) || !utext_truncate(v, 4, tags, N, data, N, 6)) return 12;
    if (!utext_validated(data, N, SEVEN, 6) || !utext_truncate(v, 4, tags, N, data, N, 0)) return 13;
    uint64_t words[N] = {0}, pair[] = {SIZE_MAX, 42};
    if (utext_append64(v, 4, tags, N, words, N, pair, 2) != SEVEN || v[3] != 2) return 14;
    if (words[SEVEN] != SIZE_MAX || words[SEVEN + 1] != 42 || tags[0] != 5) return 15;
    return 0;
}

#include "pel_main.h"
