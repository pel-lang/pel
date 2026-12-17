#include "probes.h"

size_t probes_first_zero(const uint8_t *data, size_t n) {
    size_t i = 0;
    while (i < n && data[i]) ++i;
    return i;
}

size_t probes_common_prefix(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    const size_t end = n < m ? n : m;
    size_t i = 0;
    while (i < end && a[i] == b[i]) ++i;
    return i;
}

size_t probes_first_zero_from(const uint8_t *data, size_t n, size_t start) {
    if (start >= n) return n;
    size_t i = start;
    while (i < n && data[i]) ++i;
    return i;
}

size_t probes_common_nonzero(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    const size_t end = n < m ? n : m;
    size_t i = 0;
    while (i < end && a[i] && a[i] == b[i]) ++i;
    return i;
}
