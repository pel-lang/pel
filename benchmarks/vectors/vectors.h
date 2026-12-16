#ifndef VECTORS_H
#define VECTORS_H
#include <stdint.h>
#include <stddef.h>

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Bytes;

typedef struct {
    uint64_t *data;
    size_t len;
    size_t cap;
} Words;

size_t vectors_push8(Bytes *, size_t);
size_t vectors_pop64(Words *, uint64_t *, size_t);
size_t vectors_set8(Bytes *, size_t, size_t);
size_t vectors_get64(Words *, size_t, uint64_t *, size_t);
size_t vectors_extend8(Bytes *, const uint8_t *, size_t);
size_t vectors_extend64(Words *, const uint64_t *, size_t);
size_t vectors_reserve8(Bytes *, size_t, size_t, size_t, size_t);
size_t vectors_reserve64(Words *, size_t, size_t, size_t, size_t);

#endif
