#ifndef PEL_VECTOR_H
#define PEL_VECTOR_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t vector_extend64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t vector_extend8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t vector_push64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t vector_push8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t vector_relocate64(uint64_t *a0, size_t n0, size_t a1, size_t a2);
size_t vector_relocate8(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t vector_reserve64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t vector_reserve8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t vector_truncate64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t vector_truncate8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
#ifdef __cplusplus
}
#endif
#endif
