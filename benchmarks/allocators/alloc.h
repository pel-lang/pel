#ifndef PEL_ALLOC_H
#define PEL_ALLOC_H
#include <stdint.h>
#include <stddef.h>

typedef size_t allocate_fn(uint64_t *, size_t, size_t);
typedef size_t release_fn(uint64_t *, size_t, size_t, size_t, size_t);
typedef size_t resize_fn(uint64_t *, size_t, uint8_t *, size_t, size_t, size_t, size_t, size_t);

extern allocate_fn *const acquire;
extern release_fn *const retire;
extern resize_fn *const relocate;
extern const size_t unit_bytes;
#endif
