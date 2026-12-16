#ifndef PEL_COMPARE_FIELDS_H
#define PEL_COMPARE_FIELDS_H
#include <stddef.h>
#include <stdint.h>

#ifdef REGISTER_ABI
size_t fields_line_extend(uint8_t *, size_t, size_t, const uint8_t *, size_t);
size_t fields_history_extend(uint64_t *, size_t, size_t, const uint64_t *, size_t);
#else
typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Buffer8;

typedef struct {
    uint64_t *data;
    size_t len;
    size_t cap;
} Buffer64;

typedef struct {
    Buffer8 text;
    size_t cut;
} Line;

typedef struct {
    uint64_t cut;
    Buffer64 text;
} History;

_Static_assert(sizeof(Line) == 32 && offsetof(Line, text) == 0 && offsetof(Line, cut) == 24, "Line");
_Static_assert(sizeof(History) == 32 && offsetof(History, cut) == 0 && offsetof(History, text) == 8, "History");
size_t fields_line_extend(Line *restrict, const uint8_t *restrict, size_t);
size_t fields_history_extend(History *restrict, const uint64_t *restrict, size_t);
#endif
#endif
