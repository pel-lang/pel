#ifndef PEL_ENTRIES_H
#define PEL_ENTRIES_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
size_t entries_getitem(const uint8_t *a0, size_t n0, size_t a1, uint8_t *a2, size_t n2);
size_t entries_getwire(const uint8_t *a0, size_t n0, size_t a1, uint8_t *a2, size_t n2);
size_t entries_keyitem(const uint8_t *a0, size_t n0, size_t a1);
size_t entries_keywire(const uint8_t *a0, size_t n0, size_t a1);
size_t entries_pushitem(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t entries_pushwire(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t entries_setitem(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
size_t entries_setwire(uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2);
#ifdef __cplusplus
}
#endif
#endif
