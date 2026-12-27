#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t W;
W combine(const W *, W, const W *, W, W *, W);

#ifndef PEL_LINKED
#include <signal.h>
#include <stdlib.h>

W zip_xor(const W *a, W n, const W *b, W m, W *out, W size) {
    if (m < n || size < n) _Exit(23);
    for (W i = 0; i < n; ++i) out[i] = a[i] ^ b[i];
    return n;
}

static void caught(int sig) {
    _Exit(sig == SIGTRAP || sig == SIGILL ? 0 : 1);
}
#endif

int main(int argc, char **argv) {
    W data[320], actual[160], want[160];
    for (W i = 0; i < 320; ++i) data[i] = (i * UINT64_C(0xfae8d6ed24e0145b)) ^ i;
#ifndef PEL_LINKED
    if (argc == 2) {
        signal(SIGTRAP, caught);
        signal(SIGILL, caught);
        int left = !strcmp(argv[1], "left");
        combine(data, 10, data + 6, left ? 9 : 10, actual, left ? 10 : 9);
        return 2;
    }
#else
    (void)argc;
    (void)argv;
#endif
    W cases = 0;
    for (W n = 0; n <= 128; ++n) {
        for (W delta = 0; delta < 16; ++delta) {
            for (W i = 0; i < 160; ++i) actual[i] = want[i] = i + 1;
            for (W i = 0; i < n; ++i) want[2+i] = data[i] ^ data[delta+i];
            if (combine(data, n, data + delta, n + delta, actual + 2, n + delta) != n) return 3;
            if (memcmp(actual, want, sizeof(want))) return 4;
            ++cases;
        }
    }
    printf("passed %llu imported writes\n", (unsigned long long)cases);
    return 0;
}
