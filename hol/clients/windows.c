#include "windows.h"

static int pel_main(void) {
    for (size_t cap = 0; cap <= 12; ++cap) {
        for (size_t n = 0; n <= cap; ++n) {
            for (size_t i = 0; i <= 14; ++i) {
                uint64_t data[14], out = UINT64_MAX;
                for (size_t j = 0; j < 14; ++j) data[j] = UINT64_MAX - (j + n);
                Pel_windows_Record_Cells cells = { { data + 1, n, cap } };
                if (windows_read(&cells, i, &out, 1) != n) return 1;
                if (out != (i < n ? UINT64_MAX - (i + 1 + n) : UINT64_MAX)) return 2;
                if (windows_write(&cells, i, 17 + i) != n) return 3;
                if (cells.field_items.data != data + 1 || cells.field_items.len != n || cells.field_items.cap != cap) return 4;
                for (size_t j = 0; j < 14; ++j) {
                    uint64_t x = i < n && j == i + 1 ? 17 + i : UINT64_MAX - (j + n);
                    if (data[j] != x) return 5;
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
