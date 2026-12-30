#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error requires little endian
#endif
_Static_assert(sizeof(size_t) == 8, "requires 64-bit size_t");

typedef unsigned char Byte;
typedef struct { const Byte *ptr; size_t len; } Span;

static inline uint64_t u64(const Byte *p) {
    uint64_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

static bool read_file(const char *path, Span *file) {
    int fd;
    do fd = open(path, O_RDONLY|O_CLOEXEC); while (fd == -1 && errno == EINTR);
    if (fd == -1) return false;
    struct stat st;
    if (fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_size < 0) {
        close(fd);
        return false;
    }
    size_t len = (size_t)st.st_size;
    Byte *data = malloc(len ? len : 1);
    if (!data) {
        close(fd);
        return false;
    }
    *file = (Span){data, len};
    size_t used = 0;
    while (used < len) {
        size_t chunk = len-used < 65536 ? len-used : 65536;
        ssize_t n = read(fd, data + used, chunk);
        if (n == -1 && errno == EINTR) continue;
        if (n <= 0) break;
        used += (size_t)n;
    }
    return close(fd) == 0 && used == len;
}

static bool write_all(int fd, const Byte *data, size_t len) {
    while (len) {
        ssize_t n = write(fd, data, len < 65536 ? len : 65536);
        if (n == -1 && errno == EINTR) continue;
        if (n <= 0) return false;
        data += n;
        len -= (size_t)n;
    }
    return true;
}
