#include <stdint.h>
#include <stdlib.h>

size_t TASK(size_t pos, size_t delta, size_t size) {
    if (pos >= size || delta > size || size > ((size_t)1 << 63)) {
#ifdef ASSUME
        __builtin_unreachable();
#else
        abort();
#endif
    }
    size_t total = pos + delta;
#ifdef REMAINDER
#ifdef DIRECT
    return total >= size ? total - size : total;
#else
    return total % size;
#endif
#else
#ifdef DIRECT
    return total >= size;
#else
    return total / size;
#endif
#endif
}
