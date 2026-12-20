#ifndef PEL_PROPAGATE_H
#define PEL_PROPAGATE_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t propagate_consume(uint8_t *a0, size_t n0, size_t a1, uint8_t *a2, size_t n2, size_t a3);
size_t propagate_pair64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t propagate_pair8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
#ifdef __cplusplus
}
#endif
#endif
