#ifndef PEL_COMPOSE_H
#define PEL_COMPOSE_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t compose_blend(size_t a0, size_t a1, size_t a2, size_t a3);
size_t compose_difference(size_t a0, size_t a1, size_t a2);
size_t compose_longest(size_t a0, size_t a1);
size_t compose_pair_scale(size_t a0, size_t a1, size_t a2);
size_t compose_remaining(size_t a0, size_t a1, size_t a2);
size_t compose_row_at(size_t a0, size_t a1, size_t a2);
#ifdef __cplusplus
}
#endif
#endif
