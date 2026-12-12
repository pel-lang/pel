#include "edit.h"

static int pel_main(void) {
    uint64_t words[148];
    uint8_t bytes[148];
    for (size_t j = 0; j < 148; j++) {
        words[j] = UINT64_MAX - j;
        bytes[j] = (uint8_t)(j * 13);
    }
    for (size_t n = 0; n <= 128; n++) {
        for (size_t k = 0; k <= 130; k++) {
            size_t off = 1 + (n + k) % 16;
            size_t i = k == 130 ? SIZE_MAX : k;
            uint8_t b = (uint8_t)(n * 7 + k);
            uint64_t w = n * UINT64_C(0xa4dce6da55731d0b) + k;
            size_t before = i < n ? words[off + i] : w;
            if (edit_replace_word(words + off, n, i, w) != before) return 1;
            before = i < n ? bytes[off + i] : b;
            if (edit_replace_byte(bytes + off, n, i, b) != before) return 2;
            for (size_t j = 0; j < 148; j++) {
                int changed = i < n && j == off + i;
                if (words[j] != (changed ? w : UINT64_MAX - j)) return 3;
                if (bytes[j] != (changed ? b : (uint8_t)(j * 13))) return 4;
                words[j] = UINT64_MAX - j;
                bytes[j] = (uint8_t)(j * 13);
            }
        }
    }
    return 0;
}

#include "pel_main.h"
