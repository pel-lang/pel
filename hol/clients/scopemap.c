#include "pel_io.h"
#include "pel_region.h"

extern pel_scope_fn pel_scoperead;
extern pel_scope_fn pel_scopewrite;

static int matches(pel_scope_result r, uintptr_t value, uintptr_t cleanup) {
    return r.value == value && r.cleanup == cleanup;
}

static int empty(const pel_region *s) {
    return !s->data && !s->capacity;
}

static long reject_one_block_release(void) {
    enum { get = 32, equal = 21, finish = 6, munmap_nr = 215, allow = 0x7fff0000, no_memory = 0x5000c };
    struct filter { uint16_t code; uint8_t yes; uint8_t no; uint32_t value; };
    const struct filter rules[] = {
        {get, 0, 0, 0}, {equal, 0, 3, munmap_nr},
        {get, 0, 0, 24}, {equal, 0, 1, PEL_REGION_BLOCK},
        {finish, 0, 0, no_memory}, {finish, 0, 0, allow}
    };
    const struct { uint16_t count; const struct filter *rules; } program = {6, rules};
    if (pel_io_call(167, 38, 1, 0, 0, 0, 0)) return -1;
    return pel_io_call(167, 22, 2, (long)&program, 0, 0, 0);
}

static int pel_main(void) {
    const size_t block = PEL_REGION_BLOCK, bad = PEL_REGION_ERROR, limit = 128 * 1024 * 1024;
    const uint64_t limits[] = {limit, limit};
    if (pel_io_call(261, 0, 9, (long)limits, 0, 0, 0)) return 1;
    pel_region a = PEL_REGION_EMPTY;
    if (!matches(pel_scoperead(&a, 0, 0), 0, 0) || !empty(&a)) return 2;
    if (!matches(pel_scoperead(&a, 3, 0), 4294967296, 0) || !empty(&a)) return 3;
    if (!matches(pel_scoperead(&a, 4, 0), 0, 0) || !empty(&a)) return 4;
    if (!matches(pel_scoperead(&a, 4, bad), 4294967296, 0) || !empty(&a)) return 5;
    if (!matches(pel_scopewrite(&a, block, 71), block + 71, 0) || !empty(&a)) return 6;
    if (!matches(pel_scopewrite(&a, 8, UINT32_MAX), 4294967299, 0) || !empty(&a)) return 7;
    if (!matches(pel_scopewrite(&a, 9, bad), 4294967298, 0) || !empty(&a)) return 8;
    if (!matches(pel_scopewrite(&a, PEL_REGION_LIMIT, 1), bad, 0) || !empty(&a)) return 9;
    if (!matches(pel_scoperead(&a, 2 * limit, 1), bad, 0) || !empty(&a)) return 10;
    if (reject_one_block_release()) return 11;
    if (!matches(pel_scopewrite(&a, 1, 12), 13, bad) || a.capacity != block || !a.data || a.data[0] != 13) return 12;
    uint8_t *old = a.data;
    if (!matches(pel_scoperead(&a, 4, 0), 13U << 24, bad) || a.data != old || a.capacity != block) return 13;
    if (!matches(pel_scopewrite(&a, 17, bad), 4294967298, bad) || a.data != old || a.data[0] != 13) return 14;
    if (!matches(pel_scoperead(&a, 0, 0), bad, 0) || a.data != old || a.capacity != block) return 15;
    if (!matches(pel_scopewrite(&a, 2 * limit, 4), bad, 0) || a.data != old || a.data[0] != 13) return 16;
    if (!matches(pel_scopewrite(&a, bad, 4), bad, 0) || a.data != old || a.data[0] != 13) return 17;
    if (!matches(pel_scoperead(&a, block + 1, 0), 13U << 24, 0) || !empty(&a)) return 18;
    return 0;
}

#include "pel_main.h"
