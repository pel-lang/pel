#define _DARWIN_C_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef size_t Reader(const uint8_t *, size_t, size_t, size_t);
#define DECL(lang)                                                                                 \
    extern Reader lang##_lookup, lang##_prefix, lang##_command, lang##_header, lang##_find_from,   \
        lang##_line_end
DECL(c);
DECL(rust);
DECL(pel);

enum { LOOKUP, PREFIX, COMMAND, HEADER, SHORT, LONG, LINES, COUNT };
enum { BATCH = 256, SIZE = 4096 };
#define ROW(lang)                                                                                  \
    {lang##_lookup,    lang##_prefix,    lang##_command, lang##_header,                            \
     lang##_find_from, lang##_find_from, lang##_line_end}
static Reader *const functions[][COUNT] = {ROW(c), ROW(rust), ROW(pel)};
static const char *names[] = {"lookup", "prefix", "command", "header", "short", "long", "lines"};
static uint8_t data[BATCH][SIZE];
struct input {
    size_t len, a, b;
};
static struct input args[BATCH];
static uint32_t seed;
static uint32_t pick(void) {
    seed = seed * 1664525u + 1013904223u;
    return seed >> 8;
}

static uint64_t inputs(unsigned which) {
    seed = 809 + which;
    uint64_t total = 0;
    for (unsigned k = 0; k < BATCH; ++k) {
        uint8_t *p = data[k];
        for (size_t j = 0; j < SIZE; ++j)
            p[j] = pick() & 255;
        size_t n = SIZE, a = 0, b = 0;
        switch (which) {
        case LOOKUP:
            a = pick() % n;
            break;
        case PREFIX:
        case COMMAND:
            p[0] = pick() % (which == PREFIX ? 2 : 3);
            if (p[0] != 1)
                p[2] = 0;
            n = 3 + p[1] + p[2];
            switch (k % 8) {
            case 0:
                n = pick() % 3;
                break;
            case 1:
                p[0] = 254;
                break;
            case 2:
                --n;
                break;
            }
            break;
        case HEADER:
            memcpy(p, "pel-hol-3\n", 10);
            if (k % 8 == 0)
                n = pick() % 10;
            if (k % 3 == 0)
                p[pick() % 10] = 255;
            break;
        case SHORT:
            n = pick() % 65;
            b = pick() % (n + 3);
            a = (k % 2 && b < n) ? p[b + pick() % (n - b)] : pick() % 257;
            break;
        case LONG:
            n = 512 + pick() % (SIZE - 512);
            a = pick() & 255;
            b = pick() % 18;
            for (size_t j = b; j < n; ++j)
                if (p[j] == a)
                    p[j] ^= 1;
            if (k % 2)
                p[b + pick() % (n - b)] = (uint8_t)a;
            break;
        case LINES:
            n = 1 + pick() % 512;
            a = pick() % 12;
            if (k % 2 && a < n)
                p[a + pick() % (n - a)] = k % 4 == 1 ? 10 : 13;
            break;
        }
        args[k] = (struct input){n, a, b};
        size_t expected = functions[0][which](p, n, a, b);
        for (size_t i = 1; i < 3; ++i) {
            if (functions[i][which](p, n, a, b) != expected) {
                fprintf(stderr, "reader %zu, case %s, sample %d\n", i, names[which], k);
                exit(2);
            }
        }
        if (which >= SHORT) {
            size_t start = which == LINES ? a : b;
            if (start < n)
                total += expected - start + (expected < n);
        } else
            total++;
    }
    return total;
}

static uint64_t ns(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t))
        exit(3);
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

__attribute__((noinline)) static uint64_t run(Reader *reader, size_t count) {
    size_t sum = 0;
    for (size_t i = 0; i < count; ++i) {
        for (size_t k = 0; k < BATCH; ++k) {
            sum += reader(data[k], args[k].len, args[k].a, args[k].b);
        }
    }
    return sum;
}

int main(int argc, char **argv) {
    if (argc != 4)
        return 1;
    size_t who = strtoul(argv[1], NULL, 10), round = strtoul(argv[2], NULL, 10),
           factor = strtoul(argv[3], NULL, 10);
    if (who >= 3 || factor > 128)
        return 1;
    size_t loops[] = {1800, 800, 800, 900, 260, 9, 65};
    for (size_t i = 0; i < COUNT; ++i) {
        unsigned which = (round + i) % COUNT;
        uint64_t through = inputs(which);
        Reader *read = functions[who][which];
        size_t n = factor * loops[which];
        volatile uint64_t warm = run(read, loops[which]);
        uint64_t cpu = ns(CLOCK_PROCESS_CPUTIME_ID);
        uint64_t first = ns(CLOCK_MONOTONIC);
        uint64_t sum = run(read, n);
        uint64_t elapsed = ns(CLOCK_MONOTONIC) - first;
        cpu = ns(CLOCK_PROCESS_CPUTIME_ID) - cpu;
        if (sum != warm * factor)
            return 4;
        printf("%s %zu %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", names[which], n * BATCH,
               n * through, elapsed, cpu, sum);
    }
    return 0;
}
