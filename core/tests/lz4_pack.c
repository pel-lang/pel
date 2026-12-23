#include "lz4.h"
#ifdef REFERENCE
#include <lz4.h>
#endif

#ifndef PACK
#define PACK lz4_pack
#endif
#ifndef SLOTS
#define SLOTS 8192
#endif
uint64_t PACK(uint16_t *t, uint64_t slots, uint8_t *out, uint64_t room, const uint8_t *src,
              uint64_t size, uint64_t start);

static size_t bound(size_t n) { return n + n / 255 + 16; }

static uint8_t *left, *right, *back, *copy;
static uint16_t *table;
static size_t blocks, small;
#ifndef PREPARE
#define PREPARE
#endif

static void fill(uint8_t *s, size_t n) {
    size_t kind = draw(8), unit = 1 + draw(draw(2) ? 20 : 70000), i = 0;
    uint8_t byte = (uint8_t)draw(256);
    if (kind == 0) for (; i < n; i++) s[i] = (uint8_t)draw(256);
    if (kind == 1) for (; i < n; i++) s[i] = byte;
    if (kind == 2) for (; i < n; i++) s[i] = i < unit ? (uint8_t)draw(256) : s[i - unit];
    if (kind == 3) for (; i < n; i++) s[i] = i < unit || !draw(200) ? (uint8_t)draw(256) : s[i - unit];
    if (kind == 4) for (; i < n; i++) s[i] = (uint8_t)draw(3);
    while (i < n) {
        size_t run = length(300), far = i ? 1 + draw(i < 70000 ? i : 70000) : 0;
        int fresh = !i || draw(2);
        while (run-- && i < n) s[i] = fresh ? (uint8_t)draw(kind == 5 ? 256 : 20) : s[i - far], i++;
    }
}

static void check(size_t n, size_t start) {
    uint8_t *s = left + SPACE - n;
    size_t whole = bound(n - start), size = 0;
    memcpy(copy, s, n);
    for (int k = 0; k < 4; k++) {
        size_t room = k == 0 ? whole : k == 1 ? size : draw(size + 40);
        if (room > whole) room = whole;
        uint8_t *out = right + SPACE - room;
        PREPARE;
        uint64_t got = PACK(table, SLOTS, out, room, s, n, start);
        if (memcmp(copy, s, n) || got > room || (!got && k == 0)) exit(printf("size %zu\n", n));
        if (k == 0) size = got;
        if (!got) { small++; continue; }
        memcpy(back, s, start);
        Reply r = model(back, n, start, out, got);
        if (r.code != OK || r.at != n || memcmp(back, s, n) || (ended && (begun + 12 > n || ended + 5 > n)))
            exit(printf("%zu bytes, start %zu, room %zu: %zu at %zu\n", n, start, room, (size_t)r.code,
                        (size_t)r.at));
#ifdef REFERENCE
        memset(back + start, 0, n - start);
        int made = LZ4_decompress_safe_usingDict((char *)out, (char *)back + start, (int)got,
                                                 (int)(n - start), (char *)back, (int)start);
        if (made != (int)(n - start) || memcmp(back, s, n)) exit(printf("reference: %zu bytes\n", n));
#endif
        blocks++;
    }
}

int main(int argc, char **argv) {
    size_t rounds = argc > 1 ? strtoull(argv[1], 0, 10) : 2500;
    seed = argc > 2 ? strtoull(argv[2], 0, 10) : 88172645463325252u;
    size_t page = (size_t)sysconf(_SC_PAGESIZE), wide = (SLOTS * 2 + page - 1) / page * page;
    left = edge(SPACE), right = edge(SPACE * 2) + SPACE, back = malloc(SPACE), copy = malloc(SPACE);
    table = (uint16_t *)(edge(wide) + wide) - SLOTS;
    for (size_t r = 0; r < rounds; r++) {
        size_t n = r < 600 ? r / 3 : draw(4) ? draw(3000) : draw(draw(8) ? 80000 : SPACE - 5000);
        size_t start = draw(3) ? 0 : draw(n + 1);
        fill(left + SPACE - n, n);
        size_t kind = draw(3);
        for (size_t k = 0; k < SLOTS; k++)
            table[k] = kind == 0 ? 0 : kind == 1 ? (uint16_t)draw(n + 9) : (uint16_t)draw(65536);
        check(n, start);
    }
    for (size_t far = 1; far < 65600; far += far < 300 || far > 65500 ? 1 : 97) {
        size_t n = far + 20 + draw(2000);
        uint8_t *s = left + SPACE - n;
        for (size_t i = 0; i < n; i++) s[i] = i < far ? (uint8_t)draw(256) : s[i - far];
        memset(table, 0, SLOTS * 2);
        check(n, draw(2) ? 0 : far);
    }
    printf("%zu blocks, %zu did not fit\n", blocks, small);
    return 0;
}
