#ifndef PEL_RANGES_H
#define PEL_RANGES_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t ranges_fill64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t ranges_fill8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t ranges_from64(const uint64_t *a0, size_t n0, size_t a1, uint64_t *a2, size_t n2, size_t a3, size_t a4);
size_t ranges_from8(const uint8_t *a0, size_t n0, size_t a1, uint8_t *a2, size_t n2, size_t a3, size_t a4);
size_t ranges_within64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t ranges_within8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
#ifdef __cplusplus
}
#endif
#endif
