#ifndef PEL_IO_H
#define PEL_IO_H
#include <stddef.h>
#include <stdint.h>

enum { PEL_FILE = 1, PEL_SOCKET = 2 };

#if defined(PEL_FREESTANDING) && defined(__linux__) && defined(__aarch64__)
enum {
    PEL_READ = 0, PEL_WRITE = 1, PEL_RDWR = 2, PEL_CREATE = 64, PEL_EXCLUSIVE = 128,
    PEL_TRUNCATE = 512, PEL_APPEND = 1024, PEL_INTERRUPTED = 4, PEL_BLOCKED = 11, PEL_NO_SPACE = 28
};

static inline long pel_io_call(long id, long a, long b, long c, long d, long e, long f) {
    register long x0 __asm__("x0") = a;
    register long x1 __asm__("x1") = b;
    register long x2 __asm__("x2") = c;
    register long x3 __asm__("x3") = d;
    register long x4 __asm__("x4") = e;
    register long x5 __asm__("x5") = f;
    register long x8 __asm__("x8") = id;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8) : "memory", "cc");
    return x0;
}

static inline int pel_io_open(const char *path, int flags) {
    return (int)pel_io_call(56, -100, (long)path, flags | 0x80000, 0600, 0, 0);
}

static inline int pel_io_pair(int fds[2]) {
    return (int)pel_io_call(199, 1, 1 | 0x80000, 0, (long)fds, 0, 0);
}

static inline long pel_io_read(int fd, uint8_t *data, size_t n) {
    return pel_io_call(63, fd, (long)data, n, 0, 0, 0);
}

static inline long pel_io_write(int fd, int kind, const uint8_t *data, size_t n) {
    return kind == PEL_SOCKET ? pel_io_call(206, fd, (long)data, n, 0x4000, 0, 0)
                              : pel_io_call(64, fd, (long)data, n, 0, 0, 0);
}

static inline int pel_io_shutdown(int fd) {
    return (int)pel_io_call(210, fd, 1, 0, 0, 0, 0);
}

static inline int pel_io_nonblock(int fd) {
    long flags = pel_io_call(25, fd, 3, 0, 0, 0, 0);
    return flags < 0 ? (int)flags : (int)pel_io_call(25, fd, 4, flags | 2048, 0, 0, 0);
}

static inline int pel_io_alive(int fd) {
    return pel_io_call(25, fd, 1, 0, 0, 0, 0) >= 0;
}

static inline int pel_io_close(int fd) {
    return (int)pel_io_call(57, fd, 0, 0, 0, 0, 0);
}

static inline int pel_io_unlink(const char *path) {
    return (int)pel_io_call(35, -100, (long)path, 0, 0, 0, 0);
}

static inline int pel_io_sync(int fd) {
    return (int)pel_io_call(82, fd, 0, 0, 0, 0, 0);
}

static inline long pel_io_seek(int fd, long offset) {
    return pel_io_call(62, fd, offset, 0, 0, 0, 0);
}

static inline int pel_io_trim(int fd, long size) {
    return (int)pel_io_call(46, fd, size, 0, 0, 0, 0);
}
#else
#include <errno.h>
#include <fcntl.h>
#include <sys/socket.h>
#include <unistd.h>

enum {
    PEL_READ = O_RDONLY, PEL_WRITE = O_WRONLY, PEL_RDWR = O_RDWR, PEL_CREATE = O_CREAT,
    PEL_EXCLUSIVE = O_EXCL, PEL_TRUNCATE = O_TRUNC, PEL_APPEND = O_APPEND,
    PEL_INTERRUPTED = EINTR, PEL_BLOCKED = EAGAIN, PEL_NO_SPACE = ENOSPC
};

static inline long pel_io_result(long value) {
    return value < 0 ? -errno : value;
}

static inline int pel_io_open(const char *path, int flags) {
    return (int)pel_io_result(open(path, flags | O_CLOEXEC, 0600));
}

static inline int pel_io_pair(int fds[2]) {
#ifdef __APPLE__
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, fds)) return -errno;
    int on = 1;
    for (int i = 0; i < 2; i++) {
        if (fcntl(fds[i], F_SETFD, FD_CLOEXEC) < 0 ||
            setsockopt(fds[i], SOL_SOCKET, SO_NOSIGPIPE, &on, sizeof on)) {
            int err = errno;
            close(fds[0]);
            close(fds[1]);
            return -err;
        }
    }
    return 0;
#else
    return (int)pel_io_result(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, fds));
#endif
}

static inline long pel_io_read(int fd, uint8_t *data, size_t n) {
    return pel_io_result(read(fd, data, n));
}

static inline long pel_io_write(int fd, int kind, const uint8_t *data, size_t n) {
#ifdef __APPLE__
    int flags = 0;
#else
    int flags = MSG_NOSIGNAL;
#endif
    return pel_io_result(kind == PEL_SOCKET ? send(fd, data, n, flags) : write(fd, data, n));
}

static inline int pel_io_shutdown(int fd) {
    return (int)pel_io_result(shutdown(fd, SHUT_WR));
}

static inline int pel_io_nonblock(int fd) {
    int flags = fcntl(fd, F_GETFL);
    return flags < 0 ? -errno : (int)pel_io_result(fcntl(fd, F_SETFL, flags | O_NONBLOCK));
}

static inline int pel_io_alive(int fd) {
    return fcntl(fd, F_GETFD) >= 0;
}

static inline int pel_io_close(int fd) {
    return (int)pel_io_result(close(fd));
}

static inline int pel_io_unlink(const char *path) {
    return (int)pel_io_result(unlink(path));
}

static inline int pel_io_sync(int fd) {
    return (int)pel_io_result(fsync(fd));
}

static inline long pel_io_seek(int fd, long offset) {
    return pel_io_result(lseek(fd, offset, SEEK_SET));
}

static inline int pel_io_trim(int fd, long size) {
    return (int)pel_io_result(ftruncate(fd, size));
}
#endif

#endif
