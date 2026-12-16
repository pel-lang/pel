#ifndef PEL_COMPARE_ARENAS_H
#define PEL_COMPARE_ARENAS_H
#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Arena;

typedef struct {
    uint64_t *data;
    size_t len;
    size_t cap;
} Words;

size_t arenas_take(Arena *, size_t, size_t);
size_t arenas_grow(Arena *, size_t, size_t, size_t);
size_t arenas_release_pair(Arena *, size_t);
size_t arenas_rollback(Arena *, size_t);
size_t arenas_relocate(Arena *, size_t, size_t);
size_t arenas_relocate_words(Words *, size_t, size_t);
#endif
