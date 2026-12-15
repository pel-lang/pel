#ifndef PEL_RESIZE_H
#define PEL_RESIZE_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t resize_adjust64(uint64_t *a0, size_t n0, size_t a1, size_t a2);
size_t resize_adjust8(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t resize_append64(uint64_t *a0, size_t n0, size_t a1, size_t a2);
size_t resize_append8(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t resize_observe64(uint64_t *a0, size_t n0, size_t a1);
size_t resize_observe8(uint8_t *a0, size_t n0, size_t a1);
size_t resize_relocate64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t resize_relocate8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t resize_tail64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t resize_tail8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
#ifdef __cplusplus
}
#endif
#endif
