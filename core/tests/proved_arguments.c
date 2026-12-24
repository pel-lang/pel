#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t u64;
typedef const uint8_t *bytes;
typedef const uint64_t *in;
u64 nine(u64, u64, u64, u64, u64, u64, u64, u64, u64);
u64 fill(bytes, u64, bytes, u64, bytes, u64, u64, u64 *, u64, u64);
u64 far(bytes, u64, bytes, u64, bytes, u64, bytes, u64, bytes, u64, bytes, u64, u64 *, u64, u64);
u64 table(bytes, u64, bytes, u64, bytes, u64, u64, uint8_t *, u64, u64);
u64 wide(bytes, u64, bytes, u64, bytes, u64, u64, uint8_t *, u64, u64);
u64 twenty(in, u64, in, u64, in, u64, in, u64, in, u64, in, u64, in, u64, u64, in, u64, u64);
u64 array(in, u64, in, u64, u64 *, u64, u64, u64, u64, u64);

static void check(int good, const char *what) {
    if (good) return;
    printf("wrong: %s\n", what);
    exit(1);
}

int main(void) {
    static const u64 primes[] = {2, 3, 5}, more[] = {3, 5, 7, 11};
    uint8_t text[8] = "abcdefg", own[8] = {0};
    u64 a[4] = {1, 2, 3, 4}, two[2] = {7, 301}, out[4] = {0};
    check(nine(1, 2, 3, 4, 5, 6, 7, 8, 9) == 9 && nine(1, 2, 3, 4, 5, 6, 7, 8, 0) == 8, "nine");
    for (u64 i = 0; i < 4; i++) {
        check(fill(text, 1, text, 2, text, 3, 77 + i, out, 4, i) == i && out[i] == 77 + i, "fill");
        check(table(text, 1, text, 2, text, 3, i, own, 8, i + 4) == more[i] && own[i + 4] == more[i], "table");
        if (i < 3) check(wide(text, 1, text, 2, text, 3, i, own, 8, i) == primes[i] && own[i] == 1, "wide");
        out[0] = out[1] = 0;
        check(array(a, i, a, 4, out, 4, i, 300, 9, 8) == 8 && out[1] == 9, "array");
        check(out[0] == i * (i + 1) / 2, "local array");
    }
    u64 big[8] = {0};
    check(far(text, 6, text, 1, text, 2, text, 3, text, 4, text, 5, big, 8, 7) == 7 && big[7] == 6, "far");
    check(twenty(a, 4, a, 1, a, 2, a, 3, a, 4, a, 1, a, 2, 13, two, 2, 5) == 5, "twenty");
    return 0;
}
