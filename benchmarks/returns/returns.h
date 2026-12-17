#ifndef PEL_RETURNS_H
#define PEL_RETURNS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t returns_bucket(size_t a0);
size_t returns_narrow(size_t a0);
size_t returns_pair(size_t a0, size_t a1);
size_t returns_reduce(size_t a0);
#ifdef __cplusplus
}
#endif
#endif
