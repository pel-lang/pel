#ifndef PEL_SEQUENCE_H
#define PEL_SEQUENCE_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t sequence_append64(uint64_t *a0, size_t n0, size_t a1, size_t a2, const uint64_t *a3, size_t n3);
size_t sequence_append8(uint8_t *a0, size_t n0, size_t a1, size_t a2, const uint8_t *a3, size_t n3);
size_t sequence_fill64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t sequence_fill8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t sequence_replace64(uint64_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t sequence_replace8(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t sequence_strip64(uint64_t *a0, size_t n0, size_t a1, size_t a2);
size_t sequence_strip8(uint8_t *a0, size_t n0, size_t a1, size_t a2);
#ifdef __cplusplus
}
#endif
#endif
