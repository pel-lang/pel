#include "pel_region.h"
#include "pel_io.h"

extern pel_region_fn pel_mapqueue;
extern pel_region_fn pel_mapoffer;
extern pel_region_fn pel_mappoll;

static uint64_t *cells(pel_region *s) {
    return (uint64_t *)s->data;
}

static uint64_t value(size_t i) {
    return UINT64_MAX - i * UINT64_C(0x9e3779b97f4a7c15);
}

static int pel_main(void) {
    const size_t step = PEL_REGION_BLOCK;
    const size_t size = step / sizeof(uint64_t) - 4;
    const size_t take = size / 2 + 19;
    const size_t limit = 128 * 1024 * 1024;
    const uint64_t limits[] = {limit, limit};
    if (pel_io_call(261, 0, 9, (long)limits, 0, 0, 0)) return 1;
    pel_region q = PEL_REGION_EMPTY;
    if (pel_mapqueue(&q, 2 * limit, 0) != PEL_REGION_ERROR || q.data || q.capacity) return 2;
    if (pel_mapqueue(&q, 1, 0) != 1 || q.capacity != step || !q.data) return 3;
    if (cells(&q)[0] || cells(&q)[1] || cells(&q)[2] != size || cells(&q)[3]) return 4;
    if (pel_mappoll(&q, 1, 0) != 0) return 5;
    for (size_t i = 0; i < size; ++i)
        if (pel_mapoffer(&q, 1, value(i)) != 1) return 6;
    if (pel_mapoffer(&q, 1, 0) != 0 || cells(&q)[1] != size) return 7;
    for (size_t i = 0; i < take; ++i)
        if (pel_mappoll(&q, 1, 0) != 1 || cells(&q)[3] != value(i)) return 8;
    for (size_t i = 0; i < take; ++i)
        if (pel_mapoffer(&q, 1, value(size + i)) != 1) return 9;
    if (pel_mapqueue(&q, step, 0) != 1 || cells(&q)[0] != take || cells(&q)[1] != size) return 10;
    uintptr_t before = (uintptr_t)q.data;
    if (pel_mapqueue(&q, 2 * limit, 0) != PEL_REGION_ERROR) return 11;
    if (pel_mapoffer(&q, PEL_REGION_LIMIT, 0) != PEL_REGION_ERROR) return 12;
    if (pel_mappoll(&q, PEL_REGION_LIMIT, 0) != PEL_REGION_ERROR) return 13;
    if (before != (uintptr_t)q.data || q.capacity != step) return 14;
    for (size_t i = 0; i < size; ++i)
        if (cells(&q)[4 + (i + take) % size] != value(i + take)) return 15;
    long guard = pel_io_call(222, (long)(before + step), step, 0, 34, -1, 0);
    if (guard < 0) return 16;
    if (pel_mapqueue(&q, step + 1, 0) != 1 || q.capacity != 2 * step || before == (uintptr_t)q.data) return 17;
    if (pel_io_call(215, guard, step, 0, 0, 0, 0)) return 18;
    if (cells(&q)[0] != take + step / 8 || cells(&q)[1] != size || cells(&q)[2] != 2 * step / 8 - 4) return 19;
    for (size_t i = take; i < take + size; ++i)
        if (pel_mappoll(&q, 1, 0) != 1 || cells(&q)[3] != value(i)) return 20;
    if (pel_mappoll(&q, 1, 0) || cells(&q)[3] != value(take + size - 1)) return 21;
    uint64_t head = cells(&q)[0];
    cells(&q)[0] = cells(&q)[2];
    if (pel_mapoffer(&q, 1, 7) != 2 || pel_mappoll(&q, 1, 0) != 2 || pel_mapqueue(&q, 1, 0) != 2) return 22;
    if (cells(&q)[0] != cells(&q)[2] || cells(&q)[1]) return 23;
    cells(&q)[0] = head;
    cells(&q)[1] = UINT64_MAX;
    if (pel_mapoffer(&q, 1, 7) != 2 || pel_mappoll(&q, 1, 0) != 2 || pel_mapqueue(&q, 1, 0) != 2) return 24;
    if (cells(&q)[0] != head || cells(&q)[1] != UINT64_MAX) return 25;
    cells(&q)[1] = 0;
    if (pel_mapoffer(&q, 1, UINT64_MAX) != 1 || pel_mapoffer(&q, 3 * step, 0) != 2) return 26;
    if (pel_mappoll(&q, 1, 0) != 2 || cells(&q)[1] != 1) return 27;
    if (pel_mapqueue(&q, 1, 0) != 1 || pel_mappoll(&q, 1, 0) != 1 || cells(&q)[3] != UINT64_MAX) return 28;
    if (pel_mapqueue(&q, 0, 0) || q.capacity || q.data) return 29;
    if (pel_mapqueue(&q, 1, 0) != 1 || pel_mappoll(&q, 1, 0)) return 30;
    if (pel_mapqueue(&q, 0, 0) || q.capacity || q.data) return 31;
    return 0;
}

#include "pel_main.h"
