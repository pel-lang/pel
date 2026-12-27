#include <stdint.h>
#include <string.h>

uint64_t last_window(const uint8_t *, uint64_t, uint64_t);
uint64_t step(const uint8_t *, uint64_t, uint8_t *, uint64_t, uint8_t *, uint64_t, uint64_t);
uint64_t change_tail(const uint8_t *, uint64_t, uint8_t *, uint64_t, uint64_t);

int main(int argc, char **argv) {
    uint8_t data[7] = {2, 4, 3, 37, 8, 0, 6}, pos = 0, out[8] = {0}, expected[8];
    if (argc == 2) {
        if (strcmp(argv[1], "index") == 0) return (int)step(data, 7, &pos, 1, out, 8, 7);
        if (strcmp(argv[1], "limit") == 0) return (int)step(data, 7, &pos, 1, out, 8, 1);
        if (strcmp(argv[1], "alias") == 0) return (int)change_tail(data, 7, out, 8, 5);
        return 1;
    }
    for (uint64_t k = 0; k < 6; ++k) {
        if (last_window(data, 7, k) != data[k + 1]) return 2;
    }
    for (int i = 0; i < 256; ++i) {
        memset(out, i, sizeof out);
        memcpy(expected, out, sizeof out);
        pos = (uint8_t)i;
        expected[1] = (uint8_t)(data[3] + 6 + 3 * i);
        if (step(data, 7, &pos, 1, out, 8, 2) != 4u + expected[1]) return 3;
        if (pos != 5 || memcmp(out, expected, sizeof out)) return 4;
        expected[5] = data[0];
        if (change_tail(data, 7, out, 8, 4) != (uint64_t)i) return 5;
        if (memcmp(out, expected, sizeof out)) return 6;
    }
    return 0;
}
