#include "wordvalues.h"

typedef Pel_wordvalues_Value_Window Window;
typedef Pel_wordvalues_Value_Reply Reply;

static int pel_main(void) {
    uint8_t data[23] = {0}, before[23];
    if (Pel_wordvalues_Callback_Read_get(2) || Pel_wordvalues_Callback_Write_get(SIZE_MAX)) return 1;
    for (size_t k = 0; k < 2; ++k) {
        Pel_wordvalues_Callback_Read volatile read = Pel_wordvalues_Callback_Read_get(k);
        Pel_wordvalues_Callback_Write volatile write = Pel_wordvalues_Callback_Write_get(k);
        if (!read || !write) return 2;
        for (size_t n = 0; n <= 20; ++n) {
            for (size_t i = 0; i <= n + 2; ++i) {
                for (size_t j = 0; j <= n + 2; ++j) {
                    size_t a = i > n + 1 ? SIZE_MAX : i;
                    size_t b = j > n + 1 ? SIZE_MAX : j;
                    Window w = {a, b};
                    Window end = {n, n};
                    if (wordvalues_fits(data + 1, n, w, end) != (size_t)(a <= b && b <= n)) return 3;
                    for (size_t p = 0; p < 23; ++p) data[p] = before[p] = (uint8_t)(p * 147 + n);
                    int valid = b <= n && a <= b && b - a >= 2;
                    size_t expect = valid ? (size_t)data[1 + a + k] * 256 + data[2 + a - k] : 0;
                    Reply x = read(data + 1, n, w);
                    if (x.field_status != (uint32_t)!valid || x.field_value != expect) return 4;
                    Reply fail = write(data + 1, n, w, SIZE_MAX);
                    if (fail.field_status != 2 || fail.field_value != 0) return 5;
                    for (size_t p = 0; p < 23; ++p) if (data[p] != before[p]) return 6;
                    Reply y = write(data + 1, n, w, 0x41fd);
                    if (y.field_status != (uint32_t)!valid || y.field_value != (valid ? 2u : 0u)) return 7;
                    if (valid) {
                        before[1 + a + k] = 0x41;
                        before[2 + a - k] = 0xfd;
                    }
                    for (size_t p = 0; p < 23; ++p) if (data[p] != before[p]) return 8;
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
