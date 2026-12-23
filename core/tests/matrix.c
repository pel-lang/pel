#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

enum { OK, SHAPE, SPACE };

typedef struct {
    uint64_t rows, columns, stride;
} View;

typedef uint64_t (*Multiply)(uint32_t *, uint64_t, const uint32_t *, uint64_t, const uint32_t *,
                             uint64_t, const View *, uint64_t);

uint64_t matrix_plain(uint32_t *, uint64_t, const uint32_t *, uint64_t, const uint32_t *, uint64_t,
                      const View *, uint64_t);
uint64_t matrix_multiply(uint32_t *, uint64_t, const uint32_t *, uint64_t, const uint32_t *,
                         uint64_t, const View *, uint64_t);

static const Multiply programs[] = {matrix_plain, matrix_multiply};
static const char *names[] = {"matrix_plain", "matrix_multiply"};

enum { ROOM = 1 << 22 };
static uint64_t seed = 88172645463325252u;
static uint8_t *areas[4];
static uint32_t *before, *expected;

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

static void *place(int area, size_t bytes, int low) {
    if (bytes > ROOM) exit(3);
    return low ? areas[area] : areas[area] + ROOM - bytes;
}

static size_t length(View v) {
    return v.rows && v.columns ? (v.rows - 1) * v.stride + v.columns : 0;
}

static void fill(uint32_t *p, size_t n) {
    uint64_t kind = draw(4);
    for (size_t i = 0; i < n; i++)
        p[i] = kind == 0 ? UINT32_MAX : kind == 1 ? (uint32_t)draw(3) - 1 : (uint32_t)seed + (uint32_t)draw(1ull << 32);
}

static void model(uint32_t *out, const uint32_t *a, const uint32_t *b, const View *v) {
    for (size_t i = 0; i < v[0].rows; i++)
        for (size_t j = 0; j < v[0].columns; j++) {
            uint32_t sum = 0;
            for (size_t k = 0; k < v[1].columns; k++)
                sum += a[i * v[1].stride + k] * b[k * v[2].stride + j];
            out[i * v[0].stride + j] = sum;
        }
}

static void fail(int which, const View *v, const char *what) {
    printf("%s: %s, %zu x %zu x %zu, strides %zu %zu %zu\n", names[which], what, (size_t)v[0].rows,
           (size_t)v[1].columns, (size_t)v[0].columns, (size_t)v[0].stride, (size_t)v[1].stride,
           (size_t)v[2].stride);
    exit(1);
}

static void refuse(int which, const View *v, uint64_t views, size_t n, size_t m, size_t k,
                   uint64_t want) {
    uint32_t *out = place(0, n * 4, 0), *a = place(1, m * 4, 0), *b = place(2, k * 4, 0);
    View *w = place(3, views * sizeof *w, 0);
    memcpy(w, v, views * sizeof *w);
    memcpy(out, before, n * 4);
    uint64_t got = programs[which](out, n, a, m, b, k, w, views);
    if (got != want || memcmp(out, before, n * 4)) fail(which, v, "wrong refusal");
}

static void check(size_t rows, size_t inner, size_t columns, size_t x, size_t y, size_t z, int low) {
    View v[3] = {{rows, columns, columns + x}, {rows, inner, inner + y}, {inner, columns, columns + z}};
    size_t n = length(v[0]), m = length(v[1]), k = length(v[2]);
    uint32_t *out = place(0, n * 4, low), *a = place(1, m * 4, low), *b = place(2, k * 4, low);
    View *w = place(3, sizeof v, 0);
    memcpy(w, v, sizeof v);
    fill(a, m);
    fill(b, k);
    memcpy(expected, before, n * 4);
    model(expected, a, b, v);
    for (int which = 0; which < 2; which++) {
        memcpy(out, before, n * 4);
        if (programs[which](out, n, a, m, b, k, w, 3) != OK) fail(which, v, "refused");
        if (memcmp(out, expected, n * 4)) fail(which, v, "wrong product");
        if (!low && draw(8) == 0) {
            if (n) refuse(which, v, 3, n - 1, m, k, SPACE);
            if (m) refuse(which, v, 3, n, m - 1, k, SPACE);
            if (k) refuse(which, v, 3, n, m, k - 1, SPACE);
        }
    }
}

static void empty(void) {
    static const uint64_t huge[] = {1ull << 40, 1ull << 60, ~0ull};
    for (int which = 0; which < 2; which++)
        for (size_t h = 0; h < 3; h++)
            for (uint64_t inner = 0; inner < 3; inner++) {
                uint64_t g = huge[h];
                View narrow[3] = {{g, 0, 5}, {g, inner, inner}, {inner, 0, g}};
                View flat[3] = {{0, 2, g}, {0, inner, g}, {inner, 2, 2}};
                uint64_t rows = inner ? 20 : 0;
                refuse(which, narrow, 3, 20, inner ? 20 : 20, 20, inner ? SPACE : OK);
                refuse(which, flat, 3, 20, rows, 20, OK);
            }
}

static void wrong(void) {
    static const uint64_t huge[] = {1ull << 31, 1ull << 32, 1ull << 61, 1ull << 62, 1ull << 63, ~0ull};
    View good[3] = {{4, 6, 7}, {4, 5, 5}, {5, 6, 9}};
    for (int which = 0; which < 2; which++) {
        refuse(which, good, 0, 27, 20, 42, SHAPE);
        refuse(which, good, 2, 27, 20, 42, SHAPE);
        for (int k = 0; k < 9; k++) {
            View v[3];
            memcpy(v, good, sizeof v);
            uint64_t *field = (uint64_t *)v + k;
            if (k % 3 < 2) {
                *field += 1;
                refuse(which, v, 3, 27, 20, 42, SHAPE);
                *field -= 2;
                refuse(which, v, 3, 27, 20, 42, SHAPE);
            } else {
                *field = v[k / 3].columns - 1;
                refuse(which, v, 3, 27, 20, 42, SHAPE);
                *field = 0;
                refuse(which, v, 3, 27, 20, 42, SHAPE);
                for (size_t h = 0; h < sizeof huge / sizeof *huge; h++) {
                    *field = huge[h];
                    refuse(which, v, 3, 27, 20, 42, SPACE);
                }
            }
        }
        for (size_t h = 0; h < sizeof huge / sizeof *huge; h++) {
            uint64_t g = huge[h];
            View tall[3] = {{g, 6, 6}, {g, 5, 5}, {5, 6, 9}};
            View deep[3] = {{4, 6, 7}, {4, g, g}, {g, 6, 9}};
            View wide[3] = {{4, g, g}, {4, 5, 5}, {5, g, g}};
            View all[3] = {{g, g, g}, {g, g, g}, {g, g, g}};
            View none[3] = {{g, 0, 0}, {g, g, g}, {g, 0, g}};
            refuse(which, tall, 3, 27, 20, 42, SPACE);
            refuse(which, deep, 3, 27, 20, 42, SPACE);
            refuse(which, wide, 3, 27, 20, 42, SPACE);
            refuse(which, all, 3, 27, 20, 42, SPACE);
            refuse(which, none, 3, 27, 20, 42, SPACE);
        }
    }
}

static void shared(void) {
    for (size_t n = 1; n < 40; n++) {
        View v[3] = {{n, n, n}, {n, n, n + 1}, {n, n, n + 2}};
        size_t room = length(v[2]) + 1;
        uint32_t *a = place(1, room * 4, 0), *out = place(0, n * n * 4, 0);
        View *w = place(3, sizeof v, 0);
        memcpy(w, v, sizeof v);
        fill(a, room);
        for (size_t shift = 0; shift < 2; shift++) {
            model(expected, a, a + shift, v);
            for (int which = 0; which < 2; which++) {
                programs[which](out, n * n, a, room, a + shift, room - shift, w, 3);
                if (memcmp(out, expected, n * n * 4)) fail(which, v, "wrong with shared input");
            }
        }
    }
}

int main(int argc, char **argv) {
    size_t rounds = argc > 1 ? strtoull(argv[1], 0, 10) : 300;
    static const size_t sizes[] = {0, 1, 2, 3, 5, 8, 31, 127, 128, 129, 130, 239, 240, 241, 243, 480, 481};
    size_t many = sizeof sizes / sizeof *sizes;
    for (int k = 0; k < 4; k++) areas[k] = edge();
    before = malloc(ROOM), expected = malloc(ROOM);
    for (size_t i = 0; i < ROOM / 4; i++) before[i] = (uint32_t)draw(1ull << 32);
    wrong();
    empty();
    for (size_t rows = 0; rows < 8; rows++)
        for (size_t inner = 0; inner < 8; inner++)
            for (size_t columns = 0; columns < 10; columns++)
                for (int s = 0; s < 8; s++)
                    for (int low = 0; low < 2; low++)
                        check(rows, inner, columns, s & 1, s >> 1 & 1, (s >> 2) * 3, low);
    for (size_t r = 0; r < rounds; r++) {
        size_t rows = draw(2) ? sizes[draw(many)] : draw(60);
        size_t inner = draw(2) ? sizes[draw(many)] : draw(60);
        size_t columns = draw(3) ? draw(20) : sizes[draw(many)];
        check(rows, inner, columns, draw(5), draw(5), draw(5), (int)draw(2));
    }
    shared();
    puts("ok");
    return 0;
}
