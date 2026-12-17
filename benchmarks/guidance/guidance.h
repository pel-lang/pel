#ifndef PEL_GUIDANCE_H
#define PEL_GUIDANCE_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t guidance_bucket(size_t a0);
size_t guidance_edge(size_t a0);
size_t guidance_narrow(size_t a0);
size_t guidance_offset(size_t a0, size_t a1);
size_t guidance_ordered(size_t a0, size_t a1, size_t a2);
size_t guidance_quotient(size_t a0, size_t a1);
size_t guidance_select(size_t a0, size_t a1, size_t a2);
size_t guidance_split(size_t a0);
size_t guidance_stride(size_t a0, size_t a1);
#ifdef __cplusplus
}
#endif
#endif
