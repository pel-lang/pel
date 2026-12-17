#ifndef PEL_PROBES_H
#define PEL_PROBES_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t probes_common_nonzero(const uint8_t *a0, size_t n0, const uint8_t *a1, size_t n1);
size_t probes_common_prefix(const uint8_t *a0, size_t n0, const uint8_t *a1, size_t n1);
size_t probes_first_zero(const uint8_t *a0, size_t n0);
size_t probes_first_zero_from(const uint8_t *a0, size_t n0, size_t a1);
#ifdef __cplusplus
}
#endif
#endif
