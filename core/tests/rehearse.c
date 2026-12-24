#include <stdint.h>
#include <stdio.h>

uint64_t rehearse(uint8_t *, uint64_t, const uint8_t *, uint64_t, uint64_t, uint64_t);

int main(void) {
    static uint8_t t[8896], text[4096];
    size_t ends[2], n = 0;
    unsigned x;
    for (int i = 0; i < 2; i++)
        if (scanf("%zu", &ends[i]) != 1) return 2;
    while (n < sizeof text && scanf("%2x", &x) == 1) text[n++] = (uint8_t)x;
    if (rehearse(t, sizeof t, text, n, ends[0], ends[1])) return 2;
    for (int i = 0; i < 192; i++) printf("%02x%s", t[640 + i], i % 32 == 31 ? "\n" : "");
    return 0;
}
