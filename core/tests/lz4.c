#include "lz4.h"
#ifdef REFERENCE
#include <lz4.h>
#endif

Reply lz4_block(uint8_t *out, uint64_t room, uint64_t start, const uint8_t *src, uint64_t size);

static uint8_t *left, *right, *expected, *packed, *before;
static size_t counts[3];
#ifdef REFERENCE
static uint8_t source[SPACE];
static size_t differs[3];
#endif

static Reply check(const uint8_t *block, size_t n, size_t room, size_t start, int low) {
    uint8_t *s = low ? left : left + SPACE - n;
    uint8_t *out = low ? right : right + SPACE - room;
    memcpy(s, block, n);
    memcpy(out, before, start);
    memcpy(expected, before, start);
    Reply want = model(expected, room, start, s, n);
    Reply got = lz4_block(out, room, start, s, n);
    if (got.code != want.code || got.at != want.at || memcmp(s, block, n) ||
        memcmp(out, expected, got.code == OK ? got.at : start)) {
        printf("block of %zu bytes, room %zu, start %zu, low %d: %zu %zu, expected %zu %zu\n", n,
               room, start, low, (size_t)got.code, (size_t)got.at, (size_t)want.code,
               (size_t)want.at);
        exit(1);
    }
    counts[got.code]++;
#ifdef REFERENCE
    if (!start) {
        int size = LZ4_decompress_safe((const char *)s, (char *)source, (int)n, (int)room);
        if (size >= 0 && (got.code != OK || (size_t)size != got.at || memcmp(source, out, got.at)))
            differs[!zero]++;
        if (size < 0 && got.code == OK) differs[2]++;
    }
#endif
    return want;
}

int main(int argc, char **argv) {
    size_t rounds = argc > 1 ? strtoull(argv[1], 0, 10) : 20000;
    seed = argc > 2 ? strtoull(argv[2], 0, 10) : 88172645463325252u;
    left = edge(SPACE), right = edge(SPACE);
    expected = malloc(SPACE), packed = malloc(SPACE), before = malloc(SPACE);
    for (size_t i = 0; i < SPACE; i++) before[i] = (uint8_t)draw(256);
    check((const uint8_t *)"", 0, 0, 0, 0);
    check((const uint8_t *)"\0", 1, 0, 0, 0);
    check((const uint8_t *)"\0", 1, 100, 0, 0);
    for (size_t r = 0; r < rounds; r++) {
        size_t start = draw(3) ? 0 : draw(2) ? draw(100) : draw(70000);
        size_t n = produce(packed, start, draw(draw(2) ? 4 : 60), draw(20) ? 300 : 3000);
        Reply whole = check(packed, n, SPACE, start, 1);
        if (whole.code != OK) exit(3);
        for (int low = 0; low < 2; low++) {
            check(packed, n, whole.at, start, low);
            check(packed, n, whole.at + draw(80), start, low);
            if (whole.at > start) check(packed, n, start + draw(whole.at - start), start, low);
            check(packed, draw(n + 1), whole.at + draw(80), start, low);
        }
        for (int k = 0; k < 6; k++) {
            size_t at = draw(n), was = packed[at];
            packed[at] = draw(2) ? (uint8_t)(was ^ 1u << draw(8)) : draw(2) ? 255 : 0;
            check(packed, n, whole.at + draw(80), start, (int)draw(2));
            if (draw(2)) packed[at] = (uint8_t)was;
        }
    }
    for (size_t r = 0; r < rounds; r++) {
        size_t n = draw(100);
        for (size_t i = 0; i < n; i++) packed[i] = draw(3) ? (uint8_t)draw(256) : (uint8_t)draw(20);
        size_t start = draw(300);
        check(packed, n, start + draw(2000), start, (int)draw(2));
    }
    printf("%zu valid, %zu invalid, %zu too large\n", counts[OK], counts[INVALID], counts[FULL]);
#ifdef REFERENCE
    printf("%zu zero offsets refused, %zu blocks only accepted here\n", differs[0], differs[2]);
    if (differs[1]) return printf("%zu results differ\n", differs[1]), 1;
#endif
    return 0;
}
