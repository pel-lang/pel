#ifndef PEL_REMAP_H
#define PEL_REMAP_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t remap_clip(const uint8_t *a0, size_t n0, uint8_t *a1, size_t n1, size_t a2);
size_t remap_mark(const uint8_t *input, size_t length, uint8_t *out, size_t capacity);
size_t remap_scale(const uint8_t *input, size_t length, uint8_t *out, size_t capacity);
size_t remap_upper(const uint8_t *input, size_t length, uint8_t *out, size_t capacity);
#ifdef __cplusplus
}
#endif
#endif
