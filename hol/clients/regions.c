#include "pel_io.h"
#include "pel_region.h"

extern pel_region_fn pel_regiontouch;
extern pel_region_fn pel_regionfill;
extern pel_region_fn pel_regioncopy;
extern pel_region_fn pel_regionarena;

static int zero(const pel_region *s) {
    return s->data == NULL && s->capacity == 0;
}

static int uniform(const pel_region *s, size_t begin, size_t end, uint8_t value) {
    if (!s->data || begin > end || end > s->capacity) return 0;
    for (size_t i = begin; i < end; ++i) {
        if (s->data[i] != value) return 0;
    }
    return 1;
}

static int refused(pel_region *s, size_t request) {
    uint8_t *before = s->data;
    size_t n = s->capacity;
    return pel_regiontouch(s, request, 0) == PEL_REGION_ERROR && before == s->data && n == s->capacity;
}

static int pel_main(void) {
    const size_t block = PEL_REGION_BLOCK;
    const size_t limit = 128 * 1024 * 1024;
    const uint64_t limits[] = {limit, limit};
    if (pel_io_call(261, 0, 9, (long)limits, 0, 0, 0)) return 1;
    pel_region a = PEL_REGION_EMPTY;
    pel_region b = PEL_REGION_EMPTY;
    if (pel_regioncopy(&a, 0, 0) || !zero(&a)) return 2;
    if (!refused(&a, PEL_REGION_LIMIT) || !refused(&a, UINTPTR_MAX) || !refused(&a, 2 * limit)) return 3;
    if (pel_regiontouch(&a, 1, 121) || !a.data || a.capacity != block || (uintptr_t)a.data % 4096) return 4;
    if (a.data[0] != 121 || !uniform(&a, 1, block, 0)) return 5;
    uint8_t *first = a.data;
    if (pel_regiontouch(&a, block, 254) || a.data != first || a.capacity != block) return 6;
    if (pel_regionfill(&b, 19, 67) != block || b.data == a.data || !uniform(&b, 0, block, 67)) return 7;
    if (pel_regiontouch(&a, block + 1, 1024) || a.capacity != block * 2) return 8;
    if (!uniform(&a, block + 1, block * 2, 0) || a.data[block] != 255 || a.data[block - 1] != 254) return 9;
    if (a.data[0] != 121 || !uniform(&a, 1, block - 1, 0)) return 10;
    if (pel_regioncopy(&a, block, block) != block) return 11;
    for (size_t i = 0; i < block; ++i) {
        if (a.data[i] != a.data[block + i]) return 12;
    }
    if (pel_regioncopy(&a, block + 1, block) != 0 || pel_regioncopy(&a, 9, 10) != 0) return 13;
    if (!refused(&a, 2 * limit) || !refused(&a, PEL_REGION_LIMIT - 1) || !refused(&a, PEL_REGION_LIMIT)) return 14;
    if (a.data[0] != 121 || a.data[block] != 121 || a.data[block - 1] != 254 || a.data[2 * block - 1] != 254 ||
        !uniform(&a, 1, block - 1, 0) || !uniform(&a, block + 1, 2 * block - 1, 0)) return 15;
    if (pel_regionfill(&a, 32 * block + 1, 73) != 31 * block || a.capacity != 33 * block) return 16;
    if (!uniform(&a, 2 * block, a.capacity, 73) || a.data[0] != 121 || a.data[2 * block - 1] != 254) return 17;
    if (pel_regionfill(&a, 2, 0) || !uniform(&a, 2 * block, a.capacity, 73)) return 18;
    if (pel_regiontouch(&a, 0, 1) || !zero(&a) || !uniform(&b, 0, block, 67)) return 19;
    if (pel_regionfill(&b, 0, 3) || !zero(&b)) return 20;
    if (pel_regiontouch(&a, block, 0) || !uniform(&a, 0, block, 0)) return 21;
    if (pel_regiontouch(&a, 0, 0) || !zero(&a) || pel_regionfill(&a, 0, 0) || !zero(&a)) return 22;
    if (pel_regionarena(&a, 0, 1) || !zero(&a)) return 23;
    if (pel_regionarena(&a, 1, block - 1) != block || a.capacity != block) return 24;
    if (a.data[0] || a.data[1] != 37 || !uniform(&a, 2, block, 0)) return 25;
    if (pel_regionarena(&a, 2, UINTPTR_MAX) || pel_regionarena(&a, 2, block - 1)) return 26;
    if (pel_regionarena(&a, block, 1) || pel_regionarena(&a, 2, 0)) return 27;
    if (a.data[0] || a.data[1] != 37 || !uniform(&a, 2, block, 0)) return 28;
    if (pel_regionarena(&a, block + 1, 2) != block + 3 || a.capacity != 2 * block) return 29;
    if (a.data[0] || a.data[1] != 37 || !uniform(&a, 2, block + 1, 0) || a.data[block + 1] != 37 ||
        !uniform(&a, block + 2, 2 * block, 0)) return 30;
    if (pel_regionarena(&a, 0, 0) || !zero(&a)) return 31;
    return 0;
}

#include "pel_main.h"
