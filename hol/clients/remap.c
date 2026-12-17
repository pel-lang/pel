#define _DARWIN_C_SOURCE
#include "remap.h"
#ifndef PEL_FREESTANDING
#include <sys/mman.h>
#include <unistd.h>
#endif

static uint8_t byte_at(size_t j, size_t seed) {
    return (uint8_t)(j * 197 + seed);
}

static int check(uint8_t *a, uint8_t *b, size_t n, size_t size, size_t seed) {
    size_t cap = seed & 255;
    for (size_t j = 0; j < n; ++j) a[j] = byte_at(j, seed);
    for (int k = 0; k < 4; ++k) {
        for (size_t j = 0; j < size; ++j) b[j] = (uint8_t)(j + 83);
        size_t r;
        switch (k) {
            case 0: r = remap_upper(a, n, b, size); break;
            case 1: r = remap_scale(a, n, b, size); break;
            case 2: r = remap_mark(a, n, b, size); break;
            default: r = remap_clip(a, n, b, size, cap); break;
        }
        if (r != n) return 1;
        for (size_t j = 0; j < n; ++j) {
            size_t x = byte_at(j, seed);
            if (a[j] != x) return 2;
            if (k == 0 && 'a' <= x && x <= 'z') x -= 32;
            if (k == 1 && 5 <= x && x <= 62) x += 40;
            if (k == 2 && x == 0) x = 255;
            if (k == 3 && x > cap) x = cap;
            if (b[j] != x) return 3 + k;
        }
        for (size_t j = n; j < size; ++j) if (b[j] != (uint8_t)(j + 83)) return 7;
    }
    return 0;
}

static int pel_main(void) {
    uint8_t a[320], b[320];
    for (size_t start = 0; start < 16; ++start) {
        for (size_t n = 0; n <= 271; ++n) {
            int result = check(a + start, b + 15 - start, n, n + 17, start * 31 + n);
            if (result) return result;
        }
    }
    for (size_t k = 0; k < 256; ++k) {
        int result = check(a + (k & 15), b + (k >> 4), 256, 256, k);
        if (result) return result;
    }
#ifndef PEL_FREESTANDING
    long count = sysconf(_SC_PAGESIZE);
    if (count < 272) return 8;
    size_t page = (size_t)count;
    uint8_t *area = mmap(NULL, 5 * page, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (area == MAP_FAILED) return 9;
    for (size_t j = 0; j < 5; j += 2) if (mprotect(area + j * page, page, PROT_NONE)) return 10;
    for (size_t n = 0; n <= 271; ++n) {
        for (size_t side = 0; side < 2; ++side) {
            size_t at = side ? page - n : 0;
            int result = check(area + page + at, area + 3 * page + at, n, n, n * 137);
            if (result) return result;
        }
    }
    if (munmap(area, 5 * page)) return 11;
#endif
    return 0;
}

#include "pel_main.h"
