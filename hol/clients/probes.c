#define _DARWIN_C_SOURCE
#include "probes.h"
#ifndef PEL_FREESTANDING
#include <sys/mman.h>
#include <unistd.h>
#endif

static int compare(uint8_t *a, uint8_t *b, size_t n) {
    for (size_t j = 0; j < n; ++j) a[j] = b[j] = (uint8_t)(j | 1);
    for (size_t stop = 0; stop <= n; ++stop) {
        if (stop < n) a[stop] = 0;
        if (probes_first_zero(a, n) != stop) return 1;
        if (probes_common_prefix(a, n, b, n) != stop) return 2;
        if (probes_common_prefix(b, n, a, n) != stop) return 3;
        if (probes_common_prefix(a, n, a, n) != n) return 4;
        if (probes_common_nonzero(a, n, a, n) != stop) return 11;
        if (probes_common_nonzero(a, n, b, n) != stop) return 12;
        if (probes_common_nonzero(b, n, a, n) != stop) return 13;
        if (probes_first_zero_from(a, n, stop / 2) != stop) return 14;
        if (probes_first_zero_from(a, n, stop + 1) != n) return 15;
        if (probes_first_zero_from(a, n, SIZE_MAX) != n) return 16;
        if (stop < n) a[stop] = b[stop];
        if (probes_common_prefix(a, n, b, stop) != stop) return 5;
        if (probes_common_prefix(a, stop, b, n) != stop) return 6;
    }
    return 0;
}

static int pel_main(void) {
    uint8_t a[128], b[128];
    for (size_t offset = 0; offset < 16; ++offset) {
        for (size_t n = 0; n <= 112; ++n) {
            int status = compare(a + offset, b + 15 - offset, n);
            if (status) return status;
        }
    }
#ifndef PEL_FREESTANDING
    long count = sysconf(_SC_PAGESIZE);
    if (count < 128) return 7;
    size_t page = (size_t)count;
    uint8_t *area = mmap(NULL, 4 * page, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (area == MAP_FAILED) return 8;
    if (mprotect(area + page, page, PROT_NONE) || mprotect(area + 3 * page, page, PROT_NONE)) return 9;
    for (size_t n = 1; n <= 128; ++n) {
        int status = compare(area + page - n, area + 3 * page - n, n);
        if (status) return status;
    }
    if (munmap(area, 4 * page)) return 10;
#endif
    return 0;
}

#include "pel_main.h"
