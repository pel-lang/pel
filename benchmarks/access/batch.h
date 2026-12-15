#ifndef PEL_BATCH_H
#define PEL_BATCH_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t batch_gather64(uint64_t *a0, size_t n0, size_t a1, const uint64_t *a2, size_t n2, size_t a3, size_t a4);
size_t batch_gather8(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2, size_t a3, size_t a4);
size_t batch_grow_batch64(uint64_t *a0, size_t n0, size_t a1, const uint64_t *a2, size_t n2, size_t a3);
size_t batch_grow_batch8(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2, size_t a3);
size_t batch_join64(uint64_t *a0, size_t n0, size_t a1, const uint64_t *a2, size_t n2);
size_t batch_join8(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t batch_push_all64(uint64_t *a0, size_t n0, size_t a1, const uint64_t *a2, size_t n2);
size_t batch_push_all8(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t batch_replace_tail64(uint64_t *a0, size_t n0, size_t a1, const uint64_t *a2, size_t n2, size_t a3);
size_t batch_replace_tail8(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2, size_t a3);
size_t batch_window64(uint64_t *a0, size_t n0, size_t a1, const uint64_t *a2, size_t n2, size_t a3, size_t a4);
size_t batch_window8(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2, size_t a3, size_t a4);
#ifdef __cplusplus
}
#endif
#endif
