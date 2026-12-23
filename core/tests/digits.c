#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t double_text(uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t);

int main(void) {
    static uint64_t room[256];
    uint64_t bits, back, page = (uint64_t)sysconf(_SC_PAGESIZE);
    uint8_t *three = mmap(NULL, 3 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (three == MAP_FAILED) return 3;
    if (mprotect(three, page, PROT_NONE) || mprotect(three + 2 * page, page, PROT_NONE)) return 3;
    uint8_t *first = three + page, *last = three + 2 * page - 32;
    char line[33];
    while (fread(&bits, 8, 1, stdin) == 1) {
        memset(room, 0xa5, sizeof room);
        memset(first, 0x5a, 33);
        memset(last - 4, 0x5a, 36);
        uint64_t end = double_text(first, 32, 0, bits, room, 256);
        if (end < 1 || end > 25 || first[end] != 0x5a) return 1;
        if (double_text(last - 4, 36, 4, bits, room, 256) != end + 4) return 1;
        if (memcmp(first, last, end) || last[-1] != 0x5a || last[end] != 0x5a) return 1;
        memcpy(line, first, end);
        line[end] = 0;
        double v = strtod(line, NULL);
        memcpy(&back, &v, 8);
        if (back != bits && bits != 1ull << 63) return 2;
        puts(line);
    }
    return 0;
}
