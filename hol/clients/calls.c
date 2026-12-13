#include "calls.h"

static int pel_main(void) {
    uint8_t bytes[31];
    uint64_t words[17];
    for (size_t n = 0; n < 65536; ++n) {
        size_t i = n % 31;
        size_t j = (n / 31) % 31;
        size_t k = n % 16;
        for (size_t t = 0; t < 31; ++t) bytes[t] = (uint8_t)(n * 59 + t * 137);
        for (size_t t = 0; t < 17; ++t) words[t] = n * UINT64_C(0x9e3779b97f4a7c15) + t;
        if (calls_byte_pair(bytes, 31, i, j) != (size_t)bytes[i] + bytes[j]) return 1;
        if (calls_read_next(words, 17, k) != words[k + 1]) return 2;
        if (calls_flag(words[k], words[k]) != 1 || calls_flag(words[k], words[k + 1])) return 3;
        size_t rest = i + j + k + n + bytes[i];
        size_t last = n % 2 ? SIZE_MAX - rest : n * 123;
        if (calls_sum_six(n, i, j, k, bytes[i], last) != rest + last) return 4;
        for (size_t t = 0; t < 31; ++t) {
            if (bytes[t] != (uint8_t)(n * 59 + t * 137)) return 5;
        }
        for (size_t t = 0; t < 17; ++t) {
            if (words[t] != n * UINT64_C(0x9e3779b97f4a7c15) + t) return 6;
        }
    }
    return 0;
}

#include "pel_main.h"
