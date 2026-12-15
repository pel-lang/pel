#ifndef PEL_STORES_H
#define PEL_STORES_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t stores_emit16(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t stores_emit32(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t stores_emit64(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t stores_gap(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t stores_header(uint8_t *a0, size_t n0, size_t a1);
size_t stores_send16(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t stores_send32(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t stores_send64(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t stores_two(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
#ifdef __cplusplus
}
#endif
#endif
