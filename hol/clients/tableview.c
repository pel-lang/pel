#include "tableview.h"

static int pel_main(void) {
    uint8_t bytes[288], before[288];
    for (size_t shift = 0; shift < 8; ++shift) {
        for (size_t j = 0; j < 288; ++j) before[j] = bytes[j] = (uint8_t)(149 * j + 53);
        uint8_t *s = bytes + shift;
        for (size_t i = 0; i < 16; ++i) {
            size_t row = i * 16, wire = i * 5;
            if (tableview_countitem(s, 256, row, 256) != 16 - i) return 1;
            if (tableview_countwire(s, 80, wire, 80) != 16 - i) return 2;
            uint32_t little = 0, big = 0;
            for (size_t j = 0; j < 4; ++j) {
                little |= (uint32_t)s[row + 4 + j] << (8 * j);
                big = (big << 8) | s[wire + 1 + j];
            }
            if (tableview_keyitem(s, 256, i) != little || tableview_nested(s, 256, row) != little) return 3;
            if (tableview_keywire(s, 80, i) != big) return 4;
            if (tableview_scratch(little) != (uint8_t)little) return 5;
            if (tableview_swapitem(s, 256, i, big) != little) return 6;
            for (size_t j = 0; j < 4; ++j) before[shift + row + 4 + j] = (uint8_t)(big >> (8 * j));
            if (tableview_swapwire(s, 80, i, little) != big) return 7;
            for (size_t j = 0; j < 4; ++j) before[shift + wire + 1 + j] = (uint8_t)(little >> (24 - 8 * j));
            for (size_t j = 0; j < 288; ++j) if (bytes[j] != before[j]) return 8;
            for (size_t j = 0; j < 16; ++j) {
                if (tableview_byteitem(s, 256, i, j, 255) != before[shift + row + j]) return 9;
                before[shift + row + j] = 255;
            }
            for (size_t j = 0; j < 5; ++j) {
                if (tableview_bytewire(s, 80, i, j, 0) != before[shift + wire + j]) return 10;
                before[shift + wire + j] = 0;
            }
            size_t x = i == 0 ? 65535 : 277 * i;
            if (tableview_select(s, 128, i, x) != x) return 11;
            before[shift + 8 * i] = 7;
            before[shift + 8 * i + 4] = (uint8_t)x;
            before[shift + 8 * i + 5] = (uint8_t)(x >> 8);
            for (size_t j = 0; j < 288; ++j) if (bytes[j] != before[j]) return 12;
        }
        if (tableview_countitem(s, 0, 0, 0) || tableview_countwire(s, 0, 0, 0)) return 13;
    }
    return 0;
}

#include "pel_main.h"
