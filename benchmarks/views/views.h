#ifndef PEL_VIEWS_H
#define PEL_VIEWS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t views_extract(const uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t views_length(const uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t views_limit(const uint8_t *a0, size_t n0, const uint8_t *a1, size_t n1);
size_t views_patch(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t views_put16(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t views_replace(uint64_t *a0, size_t n0, size_t a1, size_t a2);
#ifdef __cplusplus
}
#endif
#endif
