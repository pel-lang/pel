#ifndef PEL_PACKED_H
#define PEL_PACKED_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t packed_gapped(const uint8_t *a0, size_t n0, size_t a1);
size_t packed_leading16(const uint8_t *a0, size_t n0);
size_t packed_little16(const uint8_t *a0, size_t n0, size_t a1);
size_t packed_little32(const uint8_t *a0, size_t n0);
size_t packed_little64(const uint8_t *a0, size_t n0, size_t a1);
size_t packed_network32(size_t a0, const uint8_t *a1, size_t n1);
size_t packed_network64(const uint8_t *a0, size_t n0, size_t a1);
size_t packed_split(const uint8_t *a0, size_t n0, const uint8_t *a1, size_t n1, size_t a2);
#ifdef __cplusplus
}
#endif
#endif
