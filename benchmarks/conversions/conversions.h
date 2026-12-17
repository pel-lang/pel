#ifndef PEL_CONVERSIONS_H
#define PEL_CONVERSIONS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t conversions_bits16(size_t a0);
size_t conversions_bits8(size_t a0);
int32_t conversions_bump16(int32_t a0);
int32_t conversions_bump8(int32_t a0);
int32_t conversions_checked16(int32_t a0);
int32_t conversions_checked8(int32_t a0);
int32_t conversions_extend16(size_t a0);
int32_t conversions_extend8(size_t a0);
size_t conversions_low16(int32_t a0);
size_t conversions_low8(int32_t a0);
int32_t conversions_minus16(size_t a0);
int32_t conversions_next8(size_t a0);
int32_t conversions_plus8(size_t a0);
int32_t conversions_prev16(size_t a0);
#ifdef __cplusplus
}
#endif
#endif
