#include "fieldviews.h"

static int pel_main(void) {
    uint8_t data[69], bytes[69];
    uint64_t keys[69], values[69];
    for (size_t size = 2; size <= 64; ++size) {
        for (size_t at = 0; at < size; ++at) {
            for (size_t i = 0; i < 69; ++i) {
                data[i] = bytes[i] = (uint8_t)(i * 23 + at);
                keys[i] = values[i] = UINT64_MAX - i * (size + 1);
            }
            Pel_fieldviews_Record_Table table = {{keys + 1, size, 67}, {data + 2, size + 1, 66}};
            Pel_fieldviews_Record_Buffer buffer = {table.field_data};
            size_t value = (at * size) & 255;
            if (fieldviews_write(&buffer, at, value) != bytes[at + 2]) return 1;
            bytes[at + 2] = (uint8_t)value;
            if (fieldviews_key(&table, at) != values[at + 1]) return 2;
            if (fieldviews_pair(&table, at, value ^ 127) != values[at + 1]) return 3;
            values[at + 1] = value ^ 127;
            bytes[at + 2] = (uint8_t)(value ^ 127);
            if (fieldviews_rotate(&buffer) != bytes[2]) return 4;
            uint8_t tmp = bytes[2];
            bytes[2] = bytes[3];
            bytes[3] = tmp;
            if (buffer.field_data.len != size + 1 || buffer.field_data.cap != 66 || buffer.field_data.data != data + 2) return 5;
            if (table.field_keys.len != size || table.field_keys.cap != 67 || table.field_keys.data != keys + 1) return 6;
            if (table.field_data.len != size + 1 || table.field_data.cap != 66 || table.field_data.data != data + 2) return 7;
            for (size_t i = 0; i < 69; ++i) {
                if (keys[i] != values[i] || data[i] != bytes[i]) return 8;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
