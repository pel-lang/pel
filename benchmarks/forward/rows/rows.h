#ifndef PEL_ROWS_H
#define PEL_ROWS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t rows_get16(const uint8_t *a0, size_t n0, size_t a1, uint8_t *a2, size_t n2);
size_t rows_get32(const uint8_t *a0, size_t n0, size_t a1, uint8_t *a2, size_t n2);
size_t rows_push16(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t rows_push32(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t rows_set16(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t rows_set32(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
#ifdef __cplusplus
}
#endif
#endif
