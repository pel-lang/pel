#ifndef PEL_REGION_H
#define PEL_REGION_H
#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint8_t *data;
    size_t capacity;
} pel_region;

_Static_assert(sizeof(pel_region) == 16 && offsetof(pel_region, capacity) == 8, "Pel region ABI");

typedef uintptr_t pel_region_fn(pel_region *, size_t, uintptr_t);

#define PEL_REGION_EMPTY { NULL, 0 }
#define PEL_REGION_ERROR UINTPTR_MAX
#define PEL_REGION_LIMIT (UINT64_C(1) << 48)
#define PEL_REGION_BLOCK UINT64_C(65536)

#endif
