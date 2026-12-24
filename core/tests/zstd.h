#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct { uint64_t code, at; } Reply;
enum { OK, MORE, DRAIN, HEADER, WINDOW, BLOCK, SUM, SIZE, BOOK, FULL };
enum { CELLS = 8704, LITERALS = 131200 };

uint64_t zstd_open(uint64_t *t, uint64_t words, uint64_t bound);
Reply zstd_read(uint64_t *t, uint64_t words, uint8_t *room, uint64_t m, uint8_t *out, uint64_t n,
                const uint8_t *src, uint64_t size);
uint64_t zstd_book(uint64_t *t, uint64_t words, uint8_t *out, uint64_t n, const uint8_t *book, uint64_t size);
uint64_t zstd_drop(uint64_t *t, uint64_t words, uint8_t *out, uint64_t n);
Reply zstd_decompress(uint64_t *t, uint64_t words, uint8_t *room, uint64_t m, uint8_t *out,
                      uint64_t n, const uint8_t *src, uint64_t size);

static uint64_t seed;
static uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return n ? (seed * 0x9e3779b97f4a7c15u >> 20) % n : 0;
}

typedef struct { uint8_t *from, *to; } Area;
static Area edge(size_t size) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE), whole = (size + page - 1) / page * page;
    uint8_t *p = mmap(0, whole + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, whole, PROT_READ | PROT_WRITE)) exit(2);
    return (Area){p + page, p + page + whole};
}

static Area state, room, in, out;

static void need(int fine, const char *what, const char *name, uint64_t at) {
    if (fine) return;
    printf("%s: %s, %llu\n", name, what, (unsigned long long)at);
    exit(1);
}

static void tables(const uint64_t *t) {
    static const int shift[] = {55, 32, 49};
    for (uint64_t k = 0; k < 3; k++) {
        uint64_t to = t[19 + k], size = 1u << t[23 + k];
        for (uint64_t i = 0; to && i < size; i++) {
            uint64_t e = t[to + i], next = e >> 15 & 8191, spare = e >> shift[k] & 511;
            need(next >= to && next + spare < to + size, "state leaves its table", "tables", i);
            need((e & 63) == ((85 - (e >> 8 & 127)) & 63), "bits of a state", "tables", i);
        }
    }
    const uint64_t *h = t + t[22];
    uint64_t width = t[22] == 5408 ? 11 : 64 - t[8200];
    if (t[22]) need(width >= 1 && width <= 11, "width of the codes", "tables", width);
    for (uint64_t i = 0; t[22] && i < 1u << width; i++) {
        uint64_t bits = h[i] >> 32 & 15, all = h[i] >> 58, first = i >> (width - bits) << (width - bits);
        need(bits && bits <= width && all >= bits && all <= 11, "length of a code", "tables", i);
        need(((h[first] ^ h[i]) & 0xf000000ff) == 0, "cells of a code", "tables", i);
    }
}

static void sound(const uint64_t *t, uint64_t size, const char *name) {
    enum { AT, MOST = 4, FLOOR, HASHED, PHASE = 2, DICT = 15, TREE = 22, OWN = 2080, BOOKED = 5408 };
    int fine = t[FLOOR] <= t[HASHED] && t[HASHED] <= t[AT] && t[AT] <= size && t[DICT] <= t[AT];
    fine = fine && t[MOST] <= 131072 && t[PHASE] <= 3 && (!t[TREE] || t[TREE] == OWN || t[TREE] == BOOKED);
    need(fine, "sound does not hold", name, t[AT]);
    for (uint64_t k = 0; k < 4096; k++) {
        uint64_t e = t[k < 2048 ? OWN + k : BOOKED + k - 2048];
        need(e >> 58 <= 11 && (e >> 40 & 262143) <= 4, "light does not hold", name, k);
    }
}

static Reply pieces(const uint8_t *s, size_t size, size_t space, size_t most, uint8_t *text,
                    size_t length, size_t *made) {
    uint64_t *t = (uint64_t *)state.from;
    size_t i = 0, have = 0;
    *made = 0;
    for (;;) {
        size_t was = t[0];
        uint8_t *from = in.to - (have - i);
        memcpy(from, s + i, have - i);
        Reply r = zstd_read(t, CELLS, room.from, LITERALS, out.to - space, space, from, have - i);
        need(t[0] <= space && t[0] >= was && r.at <= have - i, "place", "pieces", i);
        sound(t, space, "read");
        if (r.code == MORE && !draw(8)) tables(t);
        if (*made + t[0] - was > length) return (Reply){FULL, 0};
        if (t[0] > was) memcpy(text + *made, out.to - space + was, t[0] - was);
        *made += t[0] - was;
        i += r.at;
        if (r.code == DRAIN) {
            size_t before = t[0];
            zstd_drop(t, CELLS, out.to - space, space);
            need(t[0] < before, "drop", "pieces", i);
            sound(t, space, "drop");
            continue;
        }
        if (r.code != MORE) return (Reply){r.code, i};
        if (have == size) return (Reply){t[2] || i < size ? MORE : OK, *made};
        size_t step = 1 + draw(most);
        if (have - i + step < t[1]) step = t[1] - (have - i);
        have = step < size - have ? have + step : size;
    }
}
