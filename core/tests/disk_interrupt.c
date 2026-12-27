#include "trap.h"
#include <unistd.h>

extern uint64_t disk_server(const uint8_t *, uint64_t);

static volatile sig_atomic_t mode;
static volatile sig_atomic_t seconds = 1;

static void trace(char kind) {
    if (write(STDOUT_FILENO, &kind, 1) != 1) _Exit(70);
}

static void event(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    uint64_t call = REG(c, NUMBER);
    int file = (int)REG(c, 0);
    if (call == SYNC && REG(c, 1) == F_SETFL) {
        int status = fcntl(file, F_SETFL, (int)REG(c, 2));
        return answer(c, 0, status < 0 ? errno : 0);
    }
    if (!mode) {
        char start;
        ssize_t n = read(STDIN_FILENO, &start, 1);
        if (n == 1 && start >= '1' && start <= '9') seconds = start - '0';
        else if (n == 1) mode = start;
        else if (n != -1 || errno != EAGAIN) _Exit(71);
    }
    if (call == 116) {
        uint64_t now[2] = {(uint64_t)seconds, 0};
        memcpy((void *)REG(c, 0), now, sizeof now);
        return answer(c, 0, 0);
    }
    if (call == SYNC && REG(c, 1) == F_FULLFSYNC) {
        if (mode == 's') {
            trace('s');
            return answer(c, 0, EIO);
        }
        int status = fcntl(file, F_FULLFSYNC, 0);
        if (status < 0) return answer(c, 0, errno);
        if (mode) trace('S');
        if (mode == 'x') _Exit(72);
        return answer(c, 0, 0);
    }
    if (call != WRITE_AT) _Exit(73);
    const void *bytes = (const void *)REG(c, 1);
    size_t size = REG(c, 2);
    off_t offset = (off_t)REG(c, 3);
    int head = offset < 8192;
    if (mode) {
        if (offset < 0 || offset % 4096 || !size || size % 4096 || (head && size != 4096)) _Exit(74);
        if (mode == (head ? 'h' : 'd')) {
            trace((char)mode);
            return answer(c, 0, EIO);
        }
        if (mode == (head ? 't' : 'p')) {
            if (pwrite(file, bytes, 64, offset) != 64) _Exit(75);
            trace((char)mode);
            _Exit(72);
        }
    }
    ssize_t n = pwrite(file, bytes, size, offset);
    if (n < 0) return answer(c, 0, errno);
    if (mode) trace(head ? 'H' : 'D');
    answer(c, (uint64_t)n, 0);
}

int main(int argc, char **argv) {
    uint8_t args[4096];
    size_t size = 0;
    if (argc != 4 || fcntl(STDIN_FILENO, F_SETFL, O_NONBLOCK) < 0) return 76;
    for (int i = 0; i < argc; i++) {
        size_t n = strlen(argv[i]) + 1;
        if (n > sizeof args - size) return 77;
        memcpy(args + size, argv[i], n);
        size += n;
    }
    listen(event);
    return (int)disk_server(args, size);
}
