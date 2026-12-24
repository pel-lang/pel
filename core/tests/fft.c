#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "beyond.h"

enum { OK, SIZE, TABLE, RANGE };
enum { ROOM = 1 << 20, LIMIT = 1 << 30 };

typedef struct {
    int32_t re, im;
} Complex;

typedef struct {
    int64_t re, im;
} Turn;

uint64_t fft_prepare(Turn *, uint64_t);
uint64_t fft_transform(Complex *, uint64_t, const Turn *, uint64_t, uint64_t);

static uint64_t seed = 88172645463325252u;
static uint8_t *areas[2];
static double cosine[2048], sine[2048];

static uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed % n;
}

static uint8_t *edge(void) {
    size_t page = (size_t)getpagesize();
    uint8_t *p = mmap(0, ROOM + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, ROOM, PROT_READ | PROT_WRITE)) exit(2);
    return p + page;
}

static void *place(int area, size_t bytes) {
    if (bytes > ROOM) exit(3);
    return draw(2) ? areas[area] : areas[area] + ROOM - bytes;
}

static void waves(size_t n) {
    for (size_t k = 0; k < n; k++) {
        double x = 6.283185307179586476925 * (double)k / (double)n, c = 0, s = 0, t = 1;
        for (int i = 0; i < 40; i++) {
            if (i % 2 == 0) c += i % 4 ? -t : t;
            else s += i % 4 == 3 ? -t : t;
            t *= x / (i + 1);
        }
        cosine[k] = c, sine[k] = s;
    }
}

static double distance(double a, double b) { return a > b ? a - b : b - a; }

static void check(size_t n, size_t h, double bound, int kind) {
    Turn *t = place(1, 3 * h * sizeof *t);
    if (fft_prepare(t, 3 * h) != OK) exit(4);
    Complex *a = place(0, n * sizeof *a), *x = malloc(n * sizeof *x);
    size_t tone = draw(n);
    for (size_t i = 0; i < n; i++) {
        x[i].re = (int32_t)((int64_t)draw(2 * (uint64_t)LIMIT + 1) - LIMIT);
        x[i].im = (int32_t)((int64_t)draw(2 * (uint64_t)LIMIT + 1) - LIMIT);
        if (kind == 1) x[i].re = draw(2) ? LIMIT : -LIMIT, x[i].im = draw(2) ? LIMIT : -LIMIT;
        if (kind == 2) x[i].re = -LIMIT, x[i].im = LIMIT;
        if (kind == 3) x[i].re = (int32_t)(cosine[i * tone % n] * LIMIT), x[i].im = (int32_t)(sine[i * tone % n] * LIMIT);
    }
    for (uint64_t back = 0; back < 2; back++) {
        memcpy(a, x, n * sizeof *a);
        uint64_t code = fft_transform(a, n, t, 3 * h, back);
        double worst = 0;
        for (size_t k = 0; k < n; k++) {
            double re = 0, im = 0;
            for (size_t j = 0; j < n; j++) {
                double c = cosine[j * k % n], s = back ? sine[j * k % n] : -sine[j * k % n];
                re += x[j].re * c - x[j].im * s;
                im += x[j].re * s + x[j].im * c;
            }
            re = distance(re / (double)n, a[k].re), im = distance(im / (double)n, a[k].im);
            if (re > worst) worst = re;
            if (im > worst) worst = im;
        }
        if (code != OK || worst > bound) {
            printf("size %zu, table %zu, input %d, back %d: code %d, error %f\n", n, h, kind, (int)back, (int)code, worst);
            exit(1);
        }
    }
    free(x);
}

static void refuse(size_t n, size_t turns, Complex odd, uint64_t want) {
    Turn *t = (Turn *)areas[1];
    if (fft_prepare(t, 12) != OK) exit(4);
    Complex *a = (Complex *)areas[0], old[16];
    for (size_t i = 0; i < 16; i++) a[i] = (Complex){(int32_t)i, -(int32_t)i};
    a[n && n < 16 ? n - 1 : 0] = odd;
    memcpy(old, a, sizeof old);
    if (beyond(n, sizeof *a)) {
        if (STOPS(fft_transform(a, n, t, turns, 0))) return;
        printf("no stop: size %zu\n", n);
        exit(1);
    }
    uint64_t code = fft_transform(a, n, t, turns, 0);
    if (code != want || memcmp(a, old, sizeof old)) {
        printf("refusal: size %zu, table %zu, code %d\n", n, turns, (int)code);
        exit(1);
    }
}

int main(void) {
    areas[0] = edge(), areas[1] = edge();
    double bound = 1;
    for (size_t n = 1; n <= 1024; n *= 2, bound += 1) {
        waves(n);
        for (int round = 0; round < (n < 100 ? 40 : 4); round++)
            for (size_t h = n < 4 ? 1 : n / 4; h <= n + 4; h *= 2) check(n, h, bound, round % 4);
    }
    Complex fine = {0, 0};
    refuse(0, 12, fine, SIZE);
    refuse(3, 12, fine, SIZE);
    refuse(12, 12, fine, SIZE);
    refuse(1ull << 27, 12, fine, SIZE);
    refuse(1ull << 63, 12, fine, SIZE);
    refuse(~0ull, 12, fine, SIZE);
    refuse(8, 0, fine, TABLE);
    refuse(8, 11, fine, TABLE);
    refuse(8, 9, fine, TABLE);
    refuse(32, 12, fine, TABLE);
    refuse(16, 6, fine, TABLE);
    refuse(8, 12, (Complex){LIMIT + 1, 0}, RANGE);
    refuse(8, 12, (Complex){0, LIMIT + 1}, RANGE);
    refuse(8, 12, (Complex){-LIMIT - 1, 0}, RANGE);
    refuse(8, 12, (Complex){0, INT32_MIN}, RANGE);
    for (size_t n = 0; n < 24; n++)
        if (n != 3 && n != 6 && n != 12 && fft_prepare((Turn *)areas[1], n) != SIZE) {
            printf("table of %zu accepted\n", n);
            exit(1);
        }
    puts("ok");
    return 0;
}
