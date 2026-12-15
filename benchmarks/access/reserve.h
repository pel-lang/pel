#ifndef PEL_RESERVE_H
#define PEL_RESERVE_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t reserve_append64(uint64_t *a0, size_t n0, size_t a1, size_t a2, const uint64_t *a3, size_t n3);
size_t reserve_append8(uint8_t *a0, size_t n0, size_t a1, size_t a2, const uint8_t *a3, size_t n3);
size_t reserve_extend64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t reserve_extend8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t reserve_insert64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t reserve_insert8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t reserve_reserve64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t reserve_reserve8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
#ifdef __cplusplus
}
#endif
#endif
