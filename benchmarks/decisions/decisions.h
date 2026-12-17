#ifndef PEL_DECISIONS_H
#define PEL_DECISIONS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t decisions_after(size_t a0, size_t a1);
size_t decisions_bucket(size_t a0, size_t a1);
size_t decisions_bump(size_t a0, size_t a1);
size_t decisions_clamped(size_t a0, size_t a1);
size_t decisions_different(size_t a0, size_t a1);
size_t decisions_equal(size_t a0, size_t a1);
size_t decisions_fixed(size_t a0);
size_t decisions_index(size_t a0, size_t a1);
size_t decisions_index_edge(size_t a0, size_t a1);
size_t decisions_lower(size_t a0, size_t a1);
size_t decisions_nonzero(size_t a0, size_t a1);
size_t decisions_region(size_t a0);
size_t decisions_region_edge(size_t a0);
size_t decisions_sorted(size_t a0, size_t a1, size_t a2);
size_t decisions_within(size_t a0, size_t a1);
size_t decisions_within_edge(size_t a0, size_t a1);
#ifdef __cplusplus
}
#endif
#endif
