#ifndef PEL_ATOMIC_H
#define PEL_ATOMIC_H
#include <stdint.h>
#include <stdatomic.h>

typedef _Atomic(uint64_t) pel_atomic_word;
typedef uintptr_t pel_atomic_fn(pel_atomic_word *, uintptr_t, uintptr_t);

_Static_assert(sizeof(pel_atomic_word) == 8 && _Alignof(pel_atomic_word) == 8 && sizeof(uintptr_t) == 8, "Pel shared word ABI");

#endif
