#include "owned.h"

enum { SPACE = 32, MAXLEN = 13, END = 16 };

static size_t request(size_t n) {
    return n == END ? SIZE_MAX : n;
}

static int pel_main(void) {
    uint8_t stack[SPACE];
    uint64_t words[SPACE], expected[SPACE];
    for (size_t i = 0; i < SPACE; i++) {
        stack[i] = (uint8_t)(41 * i);
        words[i] = expected[i] = UINT64_C(0x9e3779b97f4a7c15) * (i + 1);
    }
    for (size_t len = 0; len <= MAXLEN; len++) {
        for (size_t a = 0; a <= END; a++) {
            size_t n = request(a);
            size_t off = 1 + (len + a) % 16;
            size_t v = (171 + len + a) % 256;
            size_t r = n < len ? n + 1 : 0;
            if (owned_push(stack + off, len, n, v) != r) return 1;
            for (size_t i = 0; i < SPACE; i++) {
                if (stack[i] != (r && i == off + n ? v : (uint8_t)(41 * i))) return 2;
                stack[i] = (uint8_t)(41 * i);
            }
            if (n <= len) {
                if (owned_prefix(stack + off, len, n) != n) return 3;
                for (size_t i = 0; i < SPACE; i++) {
                    if (stack[i] != (i >= off && i < off + n ? 7 : (uint8_t)(41 * i))) return 4;
                    stack[i] = (uint8_t)(41 * i);
                }
            }
            for (size_t b = 0; b <= END; b++) {
                size_t m = request(b);
                for (size_t c = 0; c <= END; c++) {
                    size_t k = request(c);
                    size_t slot = 0;
                    int ok = n <= len && m <= len - n && k <= len;
                    if (ok) {
                        while (slot <= len - k && m && slot < n + m && n < slot + k) slot++;
                        ok = slot <= len - k;
                    }
                    if (ok && m) expected[off + n] = 6;
                    if (ok && k) expected[off + slot] = 9;
                    if (owned_recycle(words + off, len, n, m, k) != (size_t)ok) return 5;
                    for (size_t i = 0; i < SPACE; i++) if (words[i] != expected[i]) return 6;
                    size_t value = SIZE_MAX - (a + 17 * (b + 17 * c));
                    int queued = n <= len && m < n && k < n;
                    if (queued) expected[off + (m + k) % n] = value;
                    if (owned_enqueue(words + off, len, n, m, k, value) != (queued ? k + 1 : 0)) return 7;
                    for (size_t i = 0; i < SPACE; i++) if (words[i] != expected[i]) return 8;
                    for (size_t d = 0; d <= END; d++) {
                        size_t j = request(d);
                        size_t first = 0;
                        int fit = n <= len && m <= len - n && j <= len - n - m && k <= len;
                        if (fit && k) {
                            while (first <= len - k &&
                                   (first < n || (j && first < n + m + j && n + m < first + k))) first++;
                            fit = first <= len - k;
                        }
                        if (owned_refill(stack + off, len, n, m, j, k) != (size_t)fit) return 9;
                        for (size_t i = 0; i < SPACE; i++) {
                            if (stack[i] != (fit && k && i == off + first ? 9 : (uint8_t)(41 * i))) return 10;
                        }
                        if (fit && k) stack[off + first] = (uint8_t)(41 * (off + first));
                    }
                }
            }
        }
    }
    return 0;
}

#include "pel_main.h"
