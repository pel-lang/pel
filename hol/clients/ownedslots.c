#include "ownedslots.h"

enum { BLOCKS = 8, N = BLOCKS + 1 };

typedef size_t (*acquire)(uint64_t *, size_t, uint64_t *, size_t, size_t);
typedef size_t (*transfer)(uint64_t *, size_t, uint64_t *, size_t, uint64_t *, size_t);
typedef size_t (*release)(uint64_t *, size_t, uint64_t *, size_t);
typedef size_t (*shift)(uint64_t *, size_t, uint64_t *, size_t, size_t, size_t);

static int exercise(size_t scale, acquire open, transfer give, release close, shift move) {
    for (unsigned mask = 0; mask < 1U << BLOCKS; ++mask) {
        for (size_t n = 0; n <= 2 * BLOCKS + 2; ++n) {
            size_t count = n * (scale / 2);
            size_t need = (n + 1) / 2;
            uint64_t tags[N] = {BLOCKS}, book[11] = {0, 0, 25, 26, 88, 89, 0, 31, 32, 19, 51};
            size_t run = 0, first = 0;
            for (size_t i = 1; i < N; ++i) {
                tags[i] = mask & (1U << (i - 1)) ? i : 0;
                run = tags[i] ? 0 : run + 1;
                if (need && run >= need && !first) first = i + 1 - need;
            }
            if (open(book + 1, 3, tags, N, count) != first) return 1;
            if (!first) {
                if (book[1] || book[2] != 25 || book[3] != 26 || tags[0] != BLOCKS) return 2;
            } else {
                uint64_t stale[3] = {first, count, BLOCKS + 1};
                if (book[1] != first || book[2] != count || book[3] != tags[0]) return 3;
                if (give(book + 1, 3, book + 6, 3, tags, N)) return 4;
                if (book[1] || book[2] || book[3] || book[6] != first || book[7] != count || book[8] != BLOCKS + 2) return 5;
                if (close(stale, 3, tags, N) || give(stale, 3, book + 1, 3, tags, N) != 2) return 6;
                if (stale[0] != first || stale[1] != count || stale[2] != BLOCKS + 1) return 7;
                if (move(book, 11, tags, N, 6, 1) || move(book, 11, tags, N, 1, 6)) return 8;
                if (book[4] != 88 || book[5] != 89 || book[9] != 19 || book[10] != 51) return 9;
                if (book[8] != BLOCKS + 4 || tags[0] != book[8] || !close(book + 6, 3, tags, N)) return 10;
                if (close(book + 6, 3, tags, N) || book[6] || book[7] || book[8]) return 11;
                if (open(book + 1, 3, tags, N, count) != first || book[3] != BLOCKS + 5) return 12;
                if (close(stale, 3, tags, N) || !close(book + 1, 3, tags, N)) return 13;
            }
            for (size_t i = 1; i < N; ++i) {
                if (tags[i] != (mask & (1U << (i - 1)) ? i : 0)) return 14;
            }
        }
    }
    uint64_t tags[] = {UINT64_MAX - 1, 1, 1, 0, 2}, v[] = {1, 2 * scale, 1}, w[] = {4, 1, 2};
    if (give(v, 3, w, 3, tags, 5) != 1 || w[0] != 4 || w[1] != 1 || w[2] != 2 || v[2] != 1) return 15;
    if (!close(w, 3, tags, 5) || give(v, 3, w, 3, tags, 5)) return 16;
    if (give(w, 3, v, 3, tags, 5) != 2 || w[2] != UINT64_MAX || v[0]) return 17;
    if (open(v, 3, tags, 5, 1) || !close(w, 3, tags, 5) || tags[1] || tags[2]) return 18;
    if (open(v, 3, tags, 5, SIZE_MAX)) return 19;
    return 0;
}

static int pel_main(void) {
    int rc = exercise(64, ownedslots_open_slot8, ownedslots_transfer8, ownedslots_close_slot8, ownedslots_move_slot8);
    if (rc) return rc;
    rc = exercise(8, ownedslots_open_slot64, ownedslots_transfer64, ownedslots_close_slot64, ownedslots_move_slot64);
    if (rc) return rc + 20;
    uint64_t tags[4] = {5, 0, 5, 0}, v[3] = {2, 1, 5};
    uint8_t data[192] = {0};
    uint64_t words[24] = {0};
    if (!ownedslots_write_slot8(v, 3, tags, 4, data, 192, 0, 123) || data[64] != 123) return 41;
    if (!ownedslots_write_slot64(v, 3, tags, 4, words, 24, 0, SIZE_MAX) || words[8] != SIZE_MAX) return 42;
    if (ownedslots_write_slot8(v, 3, tags, 4, data, 192, 1, 111) || data[65]) return 43;
    if (ownedslots_write_slot64(v, 3, tags, 4, words, 24, SIZE_MAX, 345)) return 44;
    if (ownedslots_refresh(tags, 4, 2, 1, 5) != 6 || ownedslots_refresh(tags, 4, 2, 1, 5)) return 45;
    if (ownedslots_read_slot8(v, 3, tags, 4, data, 192, 0, 777) != 777) return 46;
    if (ownedslots_read_slot64(v, 3, tags, 4, words, 24, 0, 777) != 777) return 47;
    v[2] = 6;
    if (ownedslots_read_slot8(v, 3, tags, 4, data, 192, 0, 777) != 123) return 48;
    if (ownedslots_read_slot64(v, 3, tags, 4, words, 24, 0, 777) != SIZE_MAX) return 49;
    return 0;
}

#include "pel_main.h"
