#ifndef COLUMN_H
#define COLUMN_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

enum { OK, PLAN, SPACE, FULL, OVERFLOW, DAMAGED };

enum {
    COLUMN, STORE, SCAN, WALK, SORT, RANGE, MATCH, LOAD, PACK, FIXED, MATH, COMPARE, AND, OR, NOT,
    MISSING, WHERE, TAKE, EMIT, KEEP, FETCH, TOTAL, PROBE, GROUP, SUM, COUNT, LEAST, MOST, INTERN
};

enum { I8, I16, I32, I64, U8, U16, U32, TEXT };
enum { ADD, SUBTRACT, MULTIPLY };
enum { EQUAL, DIFFERENT, PREFIX, LESS, AT_MOST, GREATER, AT_LEAST };
enum { INNER, SEMI, ANTI };
enum { DESCENDING = 1, NULLS_FIRST = 2 };

typedef struct {
    uint64_t op, to, a, b, c, d;
} Step;

typedef struct {
    uint64_t answer, value;
} Result;

Result column_run(uint64_t *out, uint64_t outs, uint8_t *work, uint64_t works, const uint8_t *data,
                  uint64_t datas, const uint64_t *plan, uint64_t words);

#define column_run(out, outs, work, works, data, datas, plan, steps) \
    column_run(out, outs, work, works, data, datas, (const uint64_t *)(plan), 6 * (steps))

typedef struct {
    Step steps[256];
    size_t n, columns;
} Plan;

static inline size_t put(Plan *p, uint64_t op, uint64_t to, uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
    p->steps[p->n] = (Step){op, to, a, b, c, d};
    return p->n++;
}

#define LIST1(a) ((uint64_t)(a))
#define LIST2(a, b) (LIST1(a) | (uint64_t)(b) << 8)
#define LIST3(a, b, c) (LIST2(a, b) | (uint64_t)(c) << 16)
#define LIST4(a, b, c, d) (LIST3(a, b, c) | (uint64_t)(d) << 24)

static inline uint64_t work_size(const Plan *p) {
    uint64_t used = 0, size = 116736;
    for (size_t i = 0; i < p->n; i++) {
        const Step *s = p->steps + i;
        int writes = (s->op >= LOAD && s->op <= MISSING) || s->op == TAKE || s->op == FETCH ||
                     s->op == TOTAL || s->op == INTERN;
        if (writes && s->to < 32 && s->to >= used) used = s->to + 1;
        if (s->op != STORE) continue;
        uint64_t rows = s->a;
        for (size_t k = i; k < p->n; k++) if (p->steps[k].op == GROUP && p->steps[k].a == s->to) { rows += 1024; break; }
        size += (8ull << (s->c & 255)) + rows * (8 * s->b + 8) + (s->d ? (s->a + 1) / 2 * 48 : 0);
    }
    return size + used * 16384;
}

static inline uint8_t *guarded(size_t bytes) {
    size_t page = (size_t)getpagesize(), whole = (bytes + page - 1) / page * page + page;
    uint8_t *p = mmap(0, whole + page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, whole - page, PROT_READ | PROT_WRITE)) exit(2);
    return p + whole;
}

static inline void drop_guarded(uint8_t *end, size_t bytes) {
    size_t page = (size_t)getpagesize(), whole = (bytes + page - 1) / page * page + page;
    munmap(end - whole, whole + page);
}

#endif
