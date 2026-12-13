#ifndef PEL_BENCH_H
#define PEL_BENCH_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t bench_common_prefix(const uint8_t *a0, size_t n0, const uint8_t *a1, size_t n1);
size_t bench_copy(const uint8_t *input, size_t length, uint8_t *out, size_t capacity);
size_t bench_fill(uint64_t *a0, size_t n0, size_t a1);
size_t bench_find_byte(const uint8_t *a0, size_t n0, size_t a1);
size_t bench_madd(size_t a0, size_t a1, size_t a2);
size_t bench_read32(const uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t bench_reverse(uint64_t *a0, size_t n0);
size_t bench_smax(size_t a0, size_t a1);
size_t bench_sum_bytes(const uint8_t *a0, size_t n0);
size_t bench_sum_six(size_t a0, size_t a1, size_t a2, size_t a3, size_t a4, size_t a5);
size_t bench_upper(const uint8_t *input, size_t length, uint8_t *out, size_t capacity);
#ifdef __cplusplus
}
#endif
#endif
