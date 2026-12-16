#ifndef PEL_NESTED_H
#define PEL_NESTED_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t nested_get_id(const uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t nested_get_kind(const uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t nested_get_value(const uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t nested_set_id(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t nested_set_kind(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
size_t nested_set_value(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, size_t a4);
#ifdef __cplusplus
}
#endif
#endif
