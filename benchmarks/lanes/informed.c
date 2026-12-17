#include "probes.h"
#include <arm_neon.h>

size_t probes_first_zero(const uint8_t *data, size_t n) {
    size_t i = 0;
    while (n - i >= 16 && vminvq_u8(vld1q_u8(data + i))) i += 16;
    while (i < n && data[i]) ++i;
    return i;
}

size_t probes_common_prefix(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    const size_t end = n < m ? n : m;
    size_t i = 0;
    while (end - i >= 16 && vminvq_u8(vceqq_u8(vld1q_u8(a + i), vld1q_u8(b + i)))) i += 16;
    while (i < end && a[i] == b[i]) ++i;
    return i;
}

size_t probes_first_zero_from(const uint8_t *data, size_t n, size_t start) {
    if (start >= n) return n;
    size_t i = start;
    while (n - i >= 16 && vminvq_u8(vld1q_u8(data + i))) i += 16;
    while (i < n && data[i]) ++i;
    return i;
}

size_t probes_common_nonzero(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    const size_t end = n < m ? n : m;
    size_t i = 0;
    while (end - i >= 16) {
        uint8x16_t left = vld1q_u8(a + i);
        uint8x16_t equal = vceqq_u8(left, vld1q_u8(b + i));
        if (!vminvq_u8(vminq_u8(left, equal))) break;
        i += 16;
    }
    while (i < end && a[i] && a[i] == b[i]) ++i;
    return i;
}
