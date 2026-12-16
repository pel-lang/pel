#ifndef PEL_VARIANTS_H
#define PEL_VARIANTS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t variants_assign(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t variants_code(const uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t variants_count(const uint8_t *a0, size_t n0, size_t a1);
size_t variants_select(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t variants_set_count(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t variants_status(const uint8_t *a0, size_t n0, size_t a1);
#ifdef __cplusplus
}
#endif
#endif
