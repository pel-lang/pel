#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t (*get64)(const uint8_t *, uint64_t, uint64_t);

int main(void) {
    static const uint8_t code[5] = {72, 139, 4, 23, 195};
    uint8_t *page = mmap(0, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (page == MAP_FAILED) return 2;
    memcpy(page, code, 5);
    uint8_t buf[256];
    uint64_t x = 88172645463325252ull;
    int bad = 0, n = 0;
    for (int round = 0; round < 1000; round++) {
        for (int i = 0; i < 256; i++) {
            x ^= x << 13; x ^= x >> 7; x ^= x << 17;
            buf[i] = (uint8_t)x;
        }
        for (uint64_t i = 0; i + 8 <= 256; i += 1 + (x & 7)) {
            uint64_t want = 0;
            for (int j = 7; j >= 0; j--) want = want * 256 + buf[i + j];
            bad += ((get64)page)(buf, 256, i) != want;
            n++;
        }
    }
    printf("%d calls of the 5 proved bytes on x86-64, %d differences\n", n, bad);
    return bad != 0;
}
