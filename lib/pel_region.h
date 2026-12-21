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

typedef struct {
    uintptr_t value;
    uintptr_t cleanup;
} pel_scope_result;

_Static_assert(sizeof(pel_scope_result) == 16 && offsetof(pel_scope_result, cleanup) == 8, "Pel scoped region ABI");

typedef pel_scope_result pel_scope_fn(pel_region *, size_t, uintptr_t);

#define PEL_REGION_EMPTY { NULL, 0 }
#define PEL_REGION_ERROR UINTPTR_MAX
#define PEL_REGION_LIMIT (UINT64_C(1) << 48)
#define PEL_REGION_BLOCK UINT64_C(65536)

#endif
