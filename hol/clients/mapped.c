#include "pel_region.h"
#include "pel_io.h"

extern pel_region_fn pel_mapped;
extern pel_region_fn pel_retireid;
extern pel_region_fn pel_wordregion;
extern pel_region_fn pel_heapmap;
extern pel_region_fn pel_dropmap;
extern pel_region_fn pel_mapspan;
extern pel_region_fn pel_unspan;

static uint64_t *cells(pel_region *s) {
    return (uint64_t *)s->data;
}

static int pel_main(void) {
    const size_t step = PEL_REGION_BLOCK;
    const size_t count = step / sizeof(uint64_t);
    const size_t limit = 128 * 1024 * 1024;
    const uint64_t limits[] = {limit, limit};
    if (pel_io_call(261, 0, 9, (long)limits, 0, 0, 0)) return 1;
    pel_region tags = PEL_REGION_EMPTY;
    pel_region data = PEL_REGION_EMPTY;
    if (pel_mapped(&tags, 2 * limit, 1) != PEL_REGION_ERROR || tags.data || tags.capacity) return 2;
    if (pel_wordregion(&data, 1, 29) != count || cells(&data)[0] != 29) return 3;
    if (pel_mapped(&tags, 7, 3) != 1 || tags.capacity != step || (uintptr_t)tags.data % 4096) return 4;
    if (pel_mapped(&tags, 8, count - 4) != 4 || cells(&tags)[count - 1] != 2) return 5;
    if (pel_mapped(&tags, step, 1) || cells(&tags)[0] != 2) return 6;
    for (size_t i = 1; i < count; ++i) cells(&data)[i] = 17 * i;
    uintptr_t before = (uintptr_t)tags.data;
    if (pel_mapped(&tags, 2 * limit, 11) != PEL_REGION_ERROR) return 7;
    if (pel_retireid(&tags, PEL_REGION_LIMIT, 1) != PEL_REGION_ERROR) return 8;
    if ((uintptr_t)tags.data != before || tags.capacity != step || cells(&tags)[0] != 2) return 9;
    for (size_t i = 1; i < count; ++i)
        if (cells(&tags)[i] != (i <= 3 ? 1u : 2u)) return 10;
    if (pel_wordregion(&data, step + 1, 30) != 2 * count) return 11;
    long guard = pel_io_call(222, (long)(before + step), step, 0, 34, -1, 0);
    if (guard < 0) return 12;
    if (pel_mapped(&tags, step + 1, 1) != count || tags.capacity != 2 * step) return 13;
    if ((uintptr_t)tags.data == before || cells(&tags)[count] != 3 || cells(&tags)[0] != 3) return 14;
    if (pel_io_call(215, guard, step, 0, 0, 0, 0)) return 15;
    for (size_t i = 1; i < count; ++i)
        if (cells(&data)[i] != i * 17) return 16;
    for (size_t i = count; i < 2 * count; ++i)
        if (cells(&data)[i] || (i > count && cells(&tags)[i])) return 17;
    if (pel_retireid(&tags, 1, 1) != 1 || pel_retireid(&tags, 1, 1)) return 18;
    if (pel_mapped(&tags, 1, 4) != count + 1 || pel_mapped(&tags, 1, 3) != 1) return 19;
    if (cells(&tags)[1] != 5 || pel_retireid(&tags, 1, 1)) return 20;
    if (pel_retireid(&tags, 1, 2) != 4 || pel_retireid(&tags, 1, 3) != count) return 21;
    if (pel_mapped(&tags, 1, count - 3) != 4 || cells(&tags)[count] != 6) return 22;
    if (pel_mapped(&tags, 0, 0) || tags.data || tags.capacity) return 23;
    if (pel_wordregion(&data, 0, 0) || data.data || data.capacity) return 24;
    if (pel_mapped(&tags, 0, 1) || pel_wordregion(&data, 0, 12)) return 25;
    pel_region area = PEL_REGION_EMPTY;
    const size_t base = 3 * step / 16;
    const size_t grown = 4 * step / 16;
    if (pel_heapmap(&area, 3 * step, base - 1) != 1 || area.capacity != base * 16) return 26;
    for (size_t i = 0; i < base; ++i) cells(&area)[base + i] = i + 17;
    before = (uintptr_t)area.data;
    if (pel_heapmap(&area, 2 * limit, 1) != PEL_REGION_ERROR || (uintptr_t)area.data != before ||
        area.capacity != base * 16) return 27;
    if (pel_dropmap(&area, 3 * step + 1, 0) || area.capacity != grown * 16) return 28;
    for (size_t i = 0; i < base; ++i)
        if (cells(&area)[i] != 1 || cells(&area)[grown + i] != i + 17) return 29;
    for (size_t i = base; i < grown; ++i)
        if (cells(&area)[i] || cells(&area)[grown + i]) return 30;
    if (pel_heapmap(&area, 1, grown - base) != base || cells(&area)[0] != 2) return 31;
    if (pel_dropmap(&area, 1, 1) != 1 || pel_dropmap(&area, 1, 1)) return 32;
    if (pel_heapmap(&area, 1, base - 1) != 1 || cells(&area)[0] != 3) return 33;
    if (pel_dropmap(&area, 1, 1) || pel_dropmap(&area, 1, 2) != base) return 34;
    cells(&area)[0] = UINT64_MAX;
    if (pel_heapmap(&area, 1, 1) || cells(&area)[0] != UINT64_MAX || cells(&area)[base]) return 35;
    if (pel_dropmap(&area, 1, 3) != 1 || pel_dropmap(&area, 0, 0)) return 36;
    if (area.data || area.capacity) return 37;
    const size_t n = (step / 576) * 8;
    const size_t m = (2 * step / 576) * 8;
    if (pel_mapspan(&area, 2 * limit, 1) != PEL_REGION_ERROR || area.data || area.capacity) return 38;
    if (pel_mapspan(&area, 1, 1) != 1 || area.capacity != step || cells(&area)[0] != 1) return 39;
    if ((uintptr_t)(cells(&area) + n) % 64) return 40;
    if (pel_mapspan(&area, 1, 9) != 2 || cells(&area)[3] != 2) return 41;
    if (pel_mapspan(&area, 1, (n - 4) * 8) != 4 || cells(&area)[n - 1] != 3) return 42;
    for (size_t i = 0; i < n * 8; ++i) cells(&area)[n + i] = i + 17;
    if (pel_mapspan(&area, 1, 1) || pel_mapspan(&area, 1, SIZE_MAX) || cells(&area)[0] != 3) return 43;
    if (pel_unspan(&area, 1, 2) != 2 || pel_unspan(&area, 1, 2)) return 44;
    if (pel_mapspan(&area, 1, 17) || pel_mapspan(&area, 1, 16) != 2 || cells(&area)[3] != 4) return 45;
    before = (uintptr_t)area.data;
    if (pel_unspan(&area, 2 * limit, 4) != PEL_REGION_ERROR || (uintptr_t)area.data != before ||
        area.capacity != step || cells(&area)[3] != 4) return 46;
    guard = pel_io_call(222, (long)(before + step), step, 0, 34, -1, 0);
    if (guard < 0) return 47;
    if (pel_unspan(&area, step + 1, 2) || area.capacity != 2 * step || (uintptr_t)area.data == before) return 48;
    if (pel_io_call(215, guard, step, 0, 0, 0, 0)) return 49;
    if ((uintptr_t)(cells(&area) + m) % 64) return 50;
    for (size_t i = 0; i < n * 8; ++i) if (cells(&area)[m + i] != i + 17) return 51;
    for (size_t i = n * 8; i < m * 8; ++i) if (cells(&area)[m + i]) return 52;
    for (size_t i = n; i < m; ++i) if (cells(&area)[i]) return 53;
    if (pel_mapspan(&area, 1, 8) != n || cells(&area)[n] != 5) return 54;
    if (pel_unspan(&area, 1, 4) != 2 || pel_unspan(&area, 1, 1) != 1) return 55;
    if (pel_mapspan(&area, 1, 24) != 1 || cells(&area)[3] != 6) return 56;
    cells(&area)[0] = UINT64_MAX;
    if (pel_mapspan(&area, 1, 1) || cells(&area)[0] != UINT64_MAX || cells(&area)[n + 1]) return 57;
    if (pel_mapspan(&area, 0, 0) || area.data || area.capacity) return 58;
    return 0;
}

#include "pel_main.h"
