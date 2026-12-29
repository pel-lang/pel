#ifdef __linux__
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { size_t x, step, width; } Case;
_Static_assert(sizeof(size_t) == 8 && sizeof(Case) == 24, "expected 64-bit words");

size_t TASK(size_t, size_t, size_t);
enum { PASSES = 32 };

static uint64_t now(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t)) exit(3);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

__attribute__((noinline)) static void batch(const Case *a, size_t *dest, size_t n) {
    for (size_t i = 0; i < n; i++)
        dest[i] = TASK(a[i].x, a[i].step, a[i].width);
}

__attribute__((noinline)) static void chain(const Case *a, size_t *dest, size_t n) {
    size_t x = a[0].x;
    for (size_t i = 0; i < n; i++) {
        x = TASK(x, a[i].step, a[i].width);
        dest[i] = x;
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    size_t n;
    if (fread(&n, sizeof n, 1, stdin) != 1 || n > (1 << 20) || !n) return 2;
    Case *a = malloc(n * sizeof *a);
    size_t *out = malloc(n * sizeof *out);
    size_t *expected = malloc(n * sizeof *expected);
    if (!a || !out || !expected) return 3;
    if (fread(a, sizeof *a, n, stdin) != n || fread(expected, sizeof *expected, n, stdin) != n
        || fgetc(stdin) != EOF || ferror(stdin)) return 2;
    const int dependent = !strcmp(argv[1], "chain");
    uint64_t wall = 0, cpu = 0;
    for (int i = 0; i <= PASSES; i++) {
        uint64_t u = now(CLOCK_PROCESS_CPUTIME_ID);
        uint64_t t = now(CLOCK_MONOTONIC_RAW);
        if (dependent) chain(a, out, n);
        else batch(a, out, n);
        uint64_t dt = now(CLOCK_MONOTONIC_RAW) - t;
        uint64_t du = now(CLOCK_PROCESS_CPUTIME_ID) - u;
        if (memcmp(out, expected, n * sizeof *out)) return 4;
        if (i) {
            wall += dt;
            cpu += du;
        }
    }
    printf("%zu %zu %.8f %.8f\n", n, n * PASSES, (double)wall / (n * PASSES),
           (double)cpu / (n * PASSES));
    free(out);
    free(a);
    free(expected);
    return 0;
}
