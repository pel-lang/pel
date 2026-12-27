#include "pel_host.h"
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int arguments;
static char **values;

extern uint64_t pel_entry(void);

int main(int argc, char **argv) {
    arguments = argc > 0 ? argc - 1 : 0;
    values = argc > 0 ? argv + 1 : argv;
    return pel_entry() != 0;
}

uint64_t pel_host_os_arg_count(void) {
    return arguments;
}

pel_result pel_host_os_argument(uint64_t index, uint8_t *out, uint64_t capacity) {
    if (index >= (uint64_t)arguments) return (pel_result){0, EINVAL};
    const char *text = values[index];
    size_t size = strlen(text);
    if (capacity) {
        if (capacity < size) return (pel_result){0, ERANGE};
        memcpy(out, text, size);
    }
    return (pel_result){size, 0};
}

pel_result pel_host_os_open(const uint8_t *path, uint64_t length, uint64_t mode) {
    int flags;
    switch (mode) {
        case 0: flags = O_RDONLY; break;
        case 1: flags = O_WRONLY | O_CREAT | O_EXCL; break;
        case 2: flags = O_WRONLY | O_CREAT | O_APPEND; break;
        default: return (pel_result){0, EINVAL};
    }
    if (!length || length >= PTRDIFF_MAX || memchr(path, 0, length))
        return (pel_result){0, EINVAL};
    char *name = malloc(length + 1);
    if (!name) return (pel_result){0, ENOMEM};
    memcpy(name, path, length);
    name[length] = 0;
    int fd;
    do {
        fd = open(name, flags | O_CLOEXEC, 0666);
    } while (fd < 0 && errno == EINTR);
    int error = fd < 0 ? errno : 0;
    free(name);
    if (fd < 0) return (pel_result){0, error ? error : EIO};
    return (pel_result){(uint64_t)fd, 0};
}

uint64_t pel_host_os_close(uint64_t fd) {
    if (fd > INT_MAX) return EBADF;
    if (!close((int)fd)) return 0;
    return errno ? errno : EIO;
}

uint64_t pel_host_os_sync(uint64_t fd) {
    if (fd > INT_MAX) return EBADF;
    while (fsync((int)fd)) {
        if (errno != EINTR) return errno ? errno : EIO;
    }
    return 0;
}
