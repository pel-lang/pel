#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t double_text(uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t);

int main(void) {
    static uint64_t room[256];
    uint8_t line[40];
    uint64_t bits, back;
    while (fread(&bits, 8, 1, stdin) == 1) {
        memset(room, 0xa5, sizeof room);
        memset(line, 0x5a, sizeof line);
        uint64_t end = double_text(line, 36, 4, bits, room, 256);
        if (end < 5 || end > 29 || line[3] != 0x5a || line[end] != 0x5a) return 1;
        line[end] = 0;
        double v = strtod((char *)line + 4, NULL);
        memcpy(&back, &v, 8);
        if (back != bits && bits != 1ull << 63) return 2;
        puts((char *)line + 4);
    }
    return 0;
}
