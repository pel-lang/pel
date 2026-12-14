#ifndef PEL_ACCESS_H
#define PEL_ACCESS_H
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

enum { STRIDE = 16, PAD = 128 };

typedef struct {
    const char *name;
    size_t width;
    size_t offset;
} operation;

typedef struct {
    uint8_t *a, *b;
    size_t *values;
    size_t n;
} inputs;

extern const operation jobs[];
extern const size_t job_count;
extern size_t bench_floor(size_t, size_t, size_t);
size_t reference(size_t, inputs *, size_t);
size_t execute(size_t, const inputs *, size_t);

#define REPEAT(expr)                                                          \
    do {                                                                      \
        size_t total = 0;                                                     \
        for (size_t pass = 0; pass < passes; ++pass)                          \
            for (size_t i = 0; i < n; i += STRIDE) total += (expr);           \
        return total;                                                         \
    } while (0)
#endif
