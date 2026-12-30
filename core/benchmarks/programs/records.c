#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#include "lines.h"

enum { BLOCK = 65536 };

typedef struct {
    size_t count, over, longest, first, start;
} Stats;

static inline void record(Stats *s, size_t end, size_t width) {
    size_t len = end - s->start;
    ++s->count;
    s->over += len > width;
    if (len > s->longest) {
        s->longest = len;
        s->first = s->start;
    }
    s->start = end;
}

static int records(int fd, size_t width) {
    unsigned char block[BLOCK];
    Stats s = {0};
    size_t base = 0;
    for (;;) {
        ssize_t n = read(fd, block, BLOCK);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) return 1;
        if (!n) break;
        size_t size = (size_t)n, i = 0;
#if SCALAR
        while (i < size) {
            const unsigned char *lf = memchr(block + i, '\n', size - i);
            if (!lf) break;
            i = (size_t)(lf - block) + 1;
            record(&s, base + i, width);
        }
#else
        for (; i + 64 <= size; i += 64) {
            uint64_t found = positions(block + i);
            while (found) {
                size_t after = base + i + (size_t)__builtin_ctzll(found) + 1;
                record(&s, after, width);
                found &= found - 1;
            }
        }
        for (; i < size; ++i) {
            if (block[i] == '\n') record(&s, base + i + 1, width);
        }
#endif
        base += size;
    }
    if (s.start < base) record(&s, base, width);
    if (printf("%zu %zu %zu %zu\n", s.count, s.over, s.longest, s.first) < 0 || fflush(stdout))
        return 1;
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 3 || !*argv[2]) return 1;
    size_t width = 0;
    for (const char *p = argv[2]; *p; ++p) {
        unsigned d = *p - '0';
        if (d > 9 || width > (SIZE_MAX - d) / 10) return 1;
        width = width * 10 + d;
    }
    int fd;
    do fd = open(argv[1], O_RDONLY); while (fd < 0 && errno == EINTR);
    if (fd < 0) return 1;
    int status = records(fd, width);
    return close(fd) != 0 || status;
}
