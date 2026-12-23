#include <stdint.h>
#include <stdio.h>

typedef struct { uint64_t mixed, index; } Pair;
Pair kept(uint64_t *t, uint64_t size, uint64_t a);

static const uint64_t words[] = {29885889, 956578280, 30583044616, 919009, 29640961, 185357143537700009, 1002282412384743, 7};

static uint64_t model(uint64_t x) {
    for (int i = 0; i < 40; i++) {
        switch (x & 15) {
        case 0: x = (x + 21) & 65535; break;
        case 1: x >>= 1; break;
        case 2: x ^= (x >> 4 & 7) + 1; break;
        case 3: x ^= 9; break;
        case 4: return x;
        case 5: x ^= 65; break;
        case 6: x = (x & 4095) | 1; break;
        case 7: x = (x + 3) & 65535; break;
        case 9: x ^= 515; break;
        default: x = (x + 5) & 65535;
        }
    }
    return x;
}

int main(void) {
    for (uint64_t a = 0; a < 70000; a++) {
        uint64_t t[18];
        for (int i = 0; i < 18; i++) t[i] = i * 1000003;
        Pair r = kept(t, 16, a);
        uint64_t want = model(a & 65535), text = a < 8 ? words[a] : 0;
        if (r.mixed != want || r.index != (a < 8 ? a : 9) || t[0] != (text ^ want)) return printf("kept %llu\n", (unsigned long long)a), 1;
        for (int i = 1; i < 18; i++) if (t[i] != (uint64_t)i * 1000003) return 2;
    }
    Pair far = kept((uint64_t[16]){0}, 16, (1ull << 61) + 3);
    if (far.index != 9) return 3;
    puts("choices agree");
}
