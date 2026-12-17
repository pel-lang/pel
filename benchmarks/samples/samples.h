#ifndef PEL_SAMPLES_H
#define PEL_SAMPLES_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
int32_t samples_get_code(const uint8_t *a0, size_t n0, size_t a1);
int32_t samples_get_delta(const uint8_t *a0, size_t n0, size_t a1);
int32_t samples_get_shift(const uint8_t *a0, size_t n0, size_t a1);
int32_t samples_get_temp(const uint8_t *a0, size_t n0, size_t a1);
int32_t samples_get_tick(const uint8_t *a0, size_t n0, size_t a1, size_t a2);
int32_t samples_get_value(const uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t samples_set_code(uint8_t *a0, size_t n0, size_t a1, int32_t a2);
size_t samples_set_delta(uint8_t *a0, size_t n0, size_t a1, int32_t a2);
size_t samples_set_shift(uint8_t *a0, size_t n0, size_t a1, int32_t a2);
size_t samples_set_temp(uint8_t *a0, size_t n0, size_t a1, int32_t a2);
size_t samples_set_tick(uint8_t *a0, size_t n0, size_t a1, size_t a2, int32_t a3);
size_t samples_set_value(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3, int32_t a4);
size_t samples_wrap_code(uint8_t *a0, size_t n0, size_t a1, int32_t a2);
size_t samples_wrap_temp(uint8_t *a0, size_t n0, size_t a1, int32_t a2);
#ifdef __cplusplus
}
#endif
#endif
