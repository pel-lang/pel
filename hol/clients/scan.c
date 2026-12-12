#include "scan.h"

static int check(const uint8_t *a, const uint8_t *b, const uint64_t *words,
                 size_t n, size_t m, size_t target, size_t start, uint64_t key) {
    size_t byte = n, word = n, suffix = n, zero = n, ge = n, sum = 0, prefix = 0;
    for (size_t i = n; i > 0; i--) {
        size_t j = i - 1;
        if (a[j] == target) {
            byte = j;
            if (j >= start) suffix = j;
        }
        if (words[j] == key) word = j;
        if (!a[j]) zero = j;
        if (a[j] >= target) ge = j;
        sum += a[j];
    }
    while (prefix < n && prefix < m && a[prefix] == b[prefix]) prefix++;
    if (scan_find_byte(a, n, target) != byte) return 1;
    if (scan_find_word(words, n, key) != word) return 2;
    if (scan_find_from(a, n, target, start) != suffix) return 3;
    if (scan_first_zero(a, n) != zero) return 4;
    if (scan_first_ge(a, n, target) != ge) return 5;
    if (scan_sum_bytes(a, n) != sum) return 6;
    if (scan_common_prefix(a, n, b, m) != prefix) return 7;
    return 0;
}

static int pel_main(void) {
    uint8_t a[65540], b[65540];
    uint64_t words[65540];
    for (size_t i = 0; i < 65540; i++) {
        a[i] = b[i] = (uint8_t)(i * 101 + 29);
        words[i] = i * UINT64_C(0xb807fa5adb4ed903);
    }
    for (size_t n = 0; n <= 256; n++) {
        for (size_t t = 0; t < 256; t++) {
            size_t j = (t * 71 + n) % (n + 1);
            if (t & 1) b[j] ^= 128;
            int status = check(a, b, words, n, (n * 181 + t) % 293, t, j, words[t]);
            if (status) return status;
            b[j] = a[j];
        }
    }
    for (size_t i = 0; i < 65539; i++) {
        a[i] = b[i] = 255;
        words[i] = UINT64_C(0x8000000000000000);
    }
    a[65538] = 0;
    words[65538] = UINT64_MAX;
    for (size_t n = 65534; n <= 65539; n++) {
        int status = check(a, b, words, n, 65539, SIZE_MAX, SIZE_MAX, UINT64_MAX);
        if (status) return status;
        status = check(a, b, words, n, n, 0, 65537, UINT64_C(0x8000000000000000));
        if (status) return status;
        status = check(a, b, words, n, n - 1, 256, 0, 0);
        if (status) return status;
    }
    return 0;
}

#include "pel_main.h"
