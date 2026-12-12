#include "scratch.h"

enum { SPACE = 64, END = 35 };

static uint64_t initial(size_t i) {
    return (i + 1) * UINT64_C(0x6a09e667f3bcc909);
}

static int pel_main(void) {
    uint8_t input[SPACE], bytes[SPACE];
    uint64_t words[SPACE];
    for (size_t i = 0; i < SPACE; i++) {
        words[i] = initial(i);
        bytes[i] = (uint8_t)initial(i);
        input[i] = (uint8_t)(7 + 29 * i);
    }
    for (size_t cap = 0; cap <= 32; cap++) {
        for (size_t x = 0; x <= END; x++) {
            size_t n = x == END ? SIZE_MAX : x;
            size_t start = 1 + (x + 13 * cap) % 16;
            uint64_t value = cap == 0 ? 0 : SIZE_MAX - x;
            size_t filled = n <= cap ? n : 0;
            size_t copied = x <= cap ? x : 0;
            if (scratch_fill(words + start, cap, n, value) != filled) return 1;
            if (scratch_copy_into(input + 2, x, bytes + start, cap) != copied) return 2;
            for (size_t i = 0; i < SPACE; i++) {
                uint64_t w = start <= i && i < start + filled ? value : initial(i);
                uint8_t b = start <= i && i < start + copied ? input[2 + i - start] : (uint8_t)initial(i);
                if (words[i] != w || bytes[i] != b || input[i] != (uint8_t)(7 + 29 * i)) return 3;
                words[i] = initial(i);
                bytes[i] = (uint8_t)initial(i);
            }
            if (scratch_reuse(bytes + start, cap, n) != (filled ? 4 : 0)) return 4;
            for (size_t i = 0; i < SPACE; i++) {
                if (bytes[i] != (filled && i == start ? 4 : (uint8_t)initial(i))) return 5;
                bytes[i] = (uint8_t)initial(i);
            }
            for (size_t y = 0; y <= END; y++) {
                size_t m = y == END ? SIZE_MAX : y;
                int fits = n <= cap && m <= cap - n;
                if (scratch_mark_pair(words + start, cap, n, m) != (size_t)fits) return 6;
                for (size_t i = 0; i < SPACE; i++) {
                    uint64_t want = initial(i);
                    if (fits && n && i == start) want = 5;
                    if (fits && m && i == start + n) want = 6;
                    if (words[i] != want) return 7;
                    words[i] = initial(i);
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
