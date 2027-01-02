#define _POSIX_C_SOURCE 200809L
#include "pel_host.h"
#include <errno.h>
#include <limits.h>
#include <poll.h>
#include <time.h>
#include <unistd.h>

static int step;

uint64_t pel_host_poll_calls(void) {
    return step;
}

int clock_gettime(clockid_t clock, struct timespec *result) {
    if (clock != CLOCK_MONOTONIC) _exit(71);
    if (step == 4) {
        errno = EINVAL;
        return -1;
    }
    result->tv_sec = step >= 3 ? 9 : 7;
    result->tv_nsec = step == 1 ? 5000000 : step == 2 ? 12000001 : 0;
    return 0;
}

int poll(struct pollfd *rows, nfds_t count, int timeout) {
    if (count != (step == 3 ? 2 : 1) || rows[0].events != POLLIN) _exit(72);
    int expected[] = {13, 8, INT_MAX, 1, -1};
    if (step >= 5 || timeout != expected[step]) _exit(73);
    step++;
    if (step == 4) {
        rows[0].revents = POLLIN;
        return 1;
    }
    if (step == 2) return 0;
    errno = step == 1 ? EINTR : EIO;
    return -1;
}
