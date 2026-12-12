#ifndef PEL_LINES_H
#define PEL_LINES_H
#include "pel_io.h"

static inline int pel_reply(uint8_t *out, size_t size) {
    out[size++] = '\n';
    for (size_t i = 0; i < size;) {
        long done = pel_io_write(1, PEL_FILE, out + i, size - i);
        if (done == -PEL_INTERRUPTED) continue;
        if (done <= 0) return 1;
        i += (size_t)done;
    }
    return 0;
}

static inline int pel_lines(int (*answer)(const uint8_t *, size_t)) {
    uint8_t input[512], line[256];
    size_t n = 0;
    for (;;) {
        long length = pel_io_read(0, input, sizeof input);
        if (length == -PEL_INTERRUPTED) continue;
        if (length < 0) return 1;
        if (length == 0) return n ? answer(line, n) : 0;
        for (long i = 0; i < length; i++) {
            if (input[i] == '\n') {
                int result = answer(line, n);
                if (result) return result;
                n = 0;
            } else if (n < sizeof line) {
                line[n++] = input[i];
            }
        }
    }
}

#endif
