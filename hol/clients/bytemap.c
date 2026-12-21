#include "bytemap.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int malformed(void) {
    static const uint8_t cases[][4] = {
        {0xff, 0xff, 0, 0},
        {0xff, 0x0f, 0, 0},
        {1, 0, 0, 0},
        {2, 0, 1, 0},
        {3, 0, 0, 2},
        {4, 0, 255, 255},
    };
    uint8_t page[4096], before[4096], key[1] = {0}, value[1] = {1}, out[256];
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        memset(page, 0, sizeof(page));
        memcpy(page, cases[i], sizeof(cases[i]));
        memcpy(before, page, sizeof(page));
        memset(out, 0xa5, sizeof(out));
        if (bytemap_map_read(page, sizeof(page), key, 1, out, sizeof(out)) != 3) return 1;
        for (size_t j = 0; j < sizeof(out); j++) if (out[j] != 0xa5) return 2;
        if (memcmp(before, page, sizeof(page))) return 3;
        if (bytemap_map_delete(page, sizeof(page), key, 1) != 3 || memcmp(before, page, sizeof(page))) return 4;
        if (bytemap_map_put(page, sizeof(page), key, 1, value, 1) != 3 || memcmp(before, page, sizeof(page))) return 5;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 1) return malformed();
    uint8_t table[65536] = {0}, before[sizeof(table)];
    uint8_t header[3], key[255], value[255], out[256];
    size_t capacity = argc == 2 ? strtoul(argv[1], NULL, 10) : 0;
    if (capacity < 4096 || capacity > sizeof(table)) return 1;
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        size_t k = header[1], v = header[2], status, count = 0;
        if (fread(key, 1, k, stdin) != k || fread(value, 1, v, stdin) != v) return 2;
        memcpy(before, table, sizeof(table));
        memset(out, 0xa5, sizeof(out));
        switch (header[0]) {
            case 0:
                status = bytemap_map_delete(table, capacity, key, k);
                break;
            case 1:
                status = bytemap_map_put(table, capacity, key, k, value, v);
                break;
            case 2:
                status = bytemap_map_read(table, capacity, key, k, out, sizeof(out));
                if (status == 0) count = out[0];
                for (size_t j = status ? 0 : count + 1; j < sizeof(out); j++)
                    if (out[j] != 0xa5) return 3;
                break;
            default:
                return 4;
        }
        if (status > 3) return 5;
        if ((status || header[0] == 2) && memcmp(before, table, sizeof(table))) return 6;
        if (memcmp(before + capacity, table + capacity, sizeof(table) - capacity)) return 7;
        if (putchar((int)status) == EOF || putchar((int)count) == EOF ||
            fwrite(out + 1, 1, count, stdout) != count) return 8;
    }
    return ferror(stdin) || fflush(stdout) ? 9 : 0;
}
