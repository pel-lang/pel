#include "bloblib.h"

enum { SLOTS = 6, COUNT = SLOTS + 1, CAP = SLOTS * 64 };

static int pel_main(void) {
    uint8_t input[CAP + 1], data[CAP], out[CAP];
    for (size_t j = 0; j <= CAP; ++j) input[j] = (uint8_t)(17 + 139 * j);
    for (unsigned mask = 0; mask < 1U << SLOTS; ++mask) {
        for (size_t n = 0; n <= CAP + 1; ++n) {
            uint64_t tags[COUNT], slot[3] = {0, 0, 0};
            tags[0] = SLOTS;
            size_t units = (n + 63) / 64;
            size_t available = 0, expected = 0;
            for (size_t i = 1; i <= SLOTS; ++i) {
                tags[i] = (mask >> (i - 1)) & 1 ? i : 0;
                available = tags[i] ? 0 : available + 1;
                if (n && !expected && available == units) expected = i + 1 - units;
            }
            for (size_t j = 0; j < CAP; ++j) data[j] = 119;
            size_t p = bloblib_save8(slot, 3, tags, COUNT, data, CAP, input, n);
            if (p != expected || slot[0] != p || tags[0] != SLOTS + (p != 0)) return 1;
            if (slot[1] != (p ? n : 0) || slot[2] != (p ? tags[0] : 0)) return 2;
            for (size_t i = 1; i <= SLOTS; ++i) {
                uint64_t old = (mask >> (i - 1)) & 1 ? i : 0;
                if (tags[i] != (p && p <= i && i < p + units ? tags[0] : old)) return 3;
            }
            size_t start = p ? (p - 1) * 64 : CAP;
            for (size_t j = 0; j < CAP; ++j) {
                if (data[j] != (start <= j && j < start + n ? input[j - start] : 119)) return 4;
                out[j] = 142;
            }
            if (!p) continue;
            if (bloblib_take8(slot, 3, tags, COUNT, data, CAP, out, n - 1)) return 5;
            if (slot[0] != p || tags[p] != slot[2]) return 6;
            for (size_t j = 0; j < CAP; ++j) if (out[j] != 142) return 7;
            if (bloblib_load8(slot, 3, tags, COUNT, data, CAP, out, CAP) != n) return 8;
            for (size_t j = 0; j < CAP; ++j) {
                if (out[j] != (j < n ? input[j] : 142)) return 9;
                out[j] = 245;
            }
            if (bloblib_take8(slot, 3, tags, COUNT, data, CAP, out, n) != n) return 10;
            if (slot[0] || slot[1] || slot[2] || bloblib_erase8(slot, 3, tags, COUNT)) return 11;
            for (size_t j = 0; j < CAP; ++j) if (out[j] != (j < n ? input[j] : 245)) return 12;
            for (size_t i = 1; i <= SLOTS; ++i) {
                if (tags[i] != ((mask >> (i - 1)) & 1 ? i : 0)) return 13;
            }
        }
    }
    uint64_t tags[4] = {UINT64_MAX - 2, 0, 0, 0};
    uint64_t slot[6] = {0};
    uint64_t words[24] = {0};
    uint64_t values[] = {UINT64_MAX, 87, 22, 4, 15, 16, 23, 42, 9007199254740993};
    if (bloblib_shift8(slot, 6, tags, 4, 0, 3) != 2) return 21;
    if (bloblib_save64(slot, 3, tags, 4, words, 24, values, 9) != 1) return 14;
    uint64_t copy[10] = {0};
    if (bloblib_load64(slot, 3, tags, 4, words, 24, copy, 10) != 9) return 22;
    for (size_t i = 0; i < 9; ++i) if (copy[i] != values[i]) return 23;
    if (copy[9] != 0) return 24;
    uint64_t stale[3] = {slot[0], slot[1], slot[2]};
    if (bloblib_shift64(slot, 6, tags, 4, 0, 3) || tags[0] != UINT64_MAX) return 15;
    if (bloblib_save64(stale, 3, tags, 4, words, 24, values, 2)) return 16;
    if (bloblib_erase64(stale, 3, tags, 4) || bloblib_take64(stale, 3, tags, 4, words, 24, values, 9)) return 17;
    if (bloblib_save64(slot + 3, 3, tags, 4, words, 24, values, 1)) return 18;
    for (size_t j = 0; j < 9; ++j) values[j] = 0;
    if (bloblib_take64(slot + 3, 3, tags, 4, words, 24, values, 9) != 9) return 19;
    if (values[0] != UINT64_MAX || values[8] != 9007199254740993 || tags[1] || tags[2]) return 20;
    return 0;
}

#include "pel_main.h"
