#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { uint64_t first, second; } Answer;
typedef Answer (*Code)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern const Code codes[];
extern const int code_count;

typedef struct { uint64_t kind, value, bytes; uint8_t *kept, *used; } Word;
typedef struct { uint64_t count, words[8]; Word parts[8]; } Case;

static Case *cases;
static uint64_t case_count;
static volatile uint64_t sink;

static void take(void *to, size_t size, FILE *file) {
    if (size && fread(to, size, 1, file) != 1) exit(3);
}

static void load(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file) exit(3);
    take(&case_count, 8, file);
    cases = calloc(case_count + 1, sizeof *cases);
    for (uint64_t i = 0; i < case_count; i++) {
        Case *c = cases + i;
        take(&c->count, 8, file);
        int at = 0;
        for (uint64_t k = 0; k < c->count; k++) {
            Word *w = c->parts + k;
            take(w, 24, file);
            if (w->kind) {
                size_t room = (w->bytes + 191) / 64 * 64;
                w->kept = aligned_alloc(64, room);
                w->used = aligned_alloc(64, room);
                if (!w->kept || !w->used) exit(3);
                take(w->kept, w->bytes, file);
                memcpy(w->used, w->kept, w->bytes);
                c->words[at++] = (uint64_t)(uintptr_t)w->used;
            }
            c->words[at++] = w->value;
        }
    }
    fclose(file);
}

static void restore(const Case *c) {
    for (uint64_t k = 0; k < c->count; k++)
        if (c->parts[k].kind == 2) memcpy(c->parts[k].used, c->parts[k].kept, c->parts[k].bytes);
}

static Answer call(Code code, const Case *c) {
    const uint64_t *w = c->words;
    return code(w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]);
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static double round_of(Code code, const Case *c, uint64_t times) {
    double start = now();
    for (uint64_t i = 0; i < times; i++) {
        restore(c);
        sink += call(code, c).first;
    }
    return (now() - start) / (double)times;
}

int main(int count, char **args) {
    if (count != 4) return 3;
    load(args[1]);
    int number = atoi(args[3]);
    if (!strcmp(args[2], "once")) {
        for (uint64_t i = 0; i < case_count; i++) call(codes[number], cases + i);
        return 0;
    }
    for (uint64_t i = 0; i < case_count; i++) {
        const Case *c = cases + i;
        uint64_t times = 1;
        while (times < 1u << 24 && round_of(codes[0], c, times) * (double)times < 1e5) times *= 2;
        double *least = malloc(sizeof *least * (size_t)code_count);
        for (int k = 0; k < code_count; k++) least[k] = 1e300;
        for (int r = 0; r < number; r++)
            for (int k = 0; k < code_count; k++) {
                double took = round_of(codes[k], c, times);
                if (took < least[k]) least[k] = took;
            }
        for (int k = 0; k < code_count; k++) printf("%.3f%c", least[k], k + 1 < code_count ? '\t' : '\n');
    }
    return 0;
}
