#include "scoped.h"

static int pel_main(void) {
    uint8_t data[20];
    uint64_t words[20];
    for (size_t cap = 0; cap <= 16; ++cap) {
        for (size_t len = 0; len <= cap; ++len) {
            size_t room = cap - len;
            for (size_t k = 0; k <= 18; ++k) {
                for (size_t i = 0; i <= 18; ++i) {
                    size_t index = i == 18 ? SIZE_MAX : i;
                    size_t count = k == 18 ? SIZE_MAX : k;
                    for (size_t j = 0; j < 20; ++j) {
                        data[j] = (uint8_t)(121 * j + 7);
                        words[j] = SIZE_MAX - j * 421;
                    }
                    Pel_scoped_Record_PelArenaU8 a = {{data + 1, len, cap}};
                    Pel_scoped_Record_PelArenaU64 b = {{words + 1, len, cap}};
                    if (scoped_pair(&a, count) != (count < room ? count + 1 : 0)) return 1;
                    if (a.field_storage.len != len) return 2;
                    uint64_t peek = count <= room && index < count ? words[len + 1 + index] : 0;
                    if (scoped_peek64(&b, count, index) != peek) return 3;
                    if (b.field_storage.len != len || b.field_storage.cap != cap || b.field_storage.data != words + 1) return 4;
                    if (scoped_repeat(&a, k, index) != (room == 0 ? 0 : k < index ? k : index)) return 5;
                    if (a.field_storage.len != len) return 6;
                    if (scoped_dispatch(&a, index, k) != (room == 0 ? 0 : index == 0 ? k : index)) return 7;
                    if (a.field_storage.len != len || a.field_storage.cap != cap || a.field_storage.data != data + 1) return 8;
                    for (size_t j = 0; j < 20; ++j) {
                        uint8_t want = (uint8_t)(121 * j + 7);
                        if (room && index == 0 && j == len + 1) want = (uint8_t)k;
                        if (data[j] != want || words[j] != SIZE_MAX - j * 421) return 9;
                    }
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
