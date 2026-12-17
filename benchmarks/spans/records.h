#ifndef PEL_RECORDS_H
#define PEL_RECORDS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t records_read_count(const uint8_t *a0, size_t n0, size_t a1);
size_t records_read_sample(const uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t records_read_stamp(const uint8_t *a0, size_t n0, size_t a1);
size_t records_write_count(uint8_t *a0, size_t n0, size_t a1, size_t a2);
size_t records_write_sample(uint8_t *a0, size_t n0, size_t a1, size_t a2, size_t a3);
size_t records_write_stamp(uint8_t *a0, size_t n0, size_t a1, size_t a2);
#ifdef __cplusplus
}
#endif
#endif
