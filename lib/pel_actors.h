#ifndef PEL_ACTORS_H
#define PEL_ACTORS_H
#include "pel_io.h"

#ifdef PEL_FREESTANDING
typedef struct {
    int fd;
    short events;
    short revents;
} pel_event;

static inline int pel_actor_fork(void) {
    return (int)pel_io_call(220, 17, 0, 0, 0, 0, 0);
}

static inline void pel_actor_stop(int child) {
    if (child > 0) pel_io_call(129, child, 9, 0, 0, 0, 0);
}

static inline _Noreturn void pel_actor_done(int status) {
    pel_io_call(93, status, 0, 0, 0, 0, 0);
    __builtin_unreachable();
}

static inline int pel_actor_wait(int child, int *status) {
    return (int)pel_io_call(260, child, (long)status, 0, 0, 0, 0);
}

static inline int pel_actor_poll(pel_event pair[2]) {
    return (int)pel_io_call(73, (long)pair, 2, 0, 0, 8, 0);
}
#else
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>

typedef struct pollfd pel_event;

static inline int pel_actor_fork(void) {
    return (int)pel_io_result(fork());
}

static inline void pel_actor_stop(int child) {
    if (child > 0) kill(child, SIGKILL);
}

static inline _Noreturn void pel_actor_done(int status) {
    _exit(status);
}

static inline int pel_actor_wait(int child, int *status) {
    return (int)pel_io_result(waitpid(child, status, 0));
}

static inline int pel_actor_poll(pel_event pair[2]) {
    return (int)pel_io_result(poll(pair, 2, -1));
}
#endif

static inline int pel_actor_join(int child) {
    int status = 0;
    int done;
    do {
        done = pel_actor_wait(child, &status);
    } while (done == -PEL_INTERRUPTED);
    return done == child && status == 0 ? 0 : 1;
}

static inline int pel_actor_ready(int producer, int consumer) {
    if (producer < 0 && consumer < 0) return -1;
    pel_event pair[2] = {{producer, 1, 0}, {consumer, 1, 0}};
    int ready;
    do {
        ready = pel_actor_poll(pair);
    } while (ready == -PEL_INTERRUPTED);
    if (ready <= 0) return -1;
    return (pair[0].revents ? 1 : 0) | (pair[1].revents ? 2 : 0);
}

static inline int pel_actor_write(int fd, int kind, const uint8_t *data, size_t size) {
    while (size) {
        long n = pel_io_write(fd, kind, data, size);
        if (n == -PEL_INTERRUPTED) continue;
        if (n <= 0) return 1;
        data += n;
        size -= (size_t)n;
    }
    return 0;
}

static inline int pel_actor_read(int fd, uint8_t *data, size_t size) {
    while (size) {
        long n = pel_io_read(fd, data, size);
        if (n == -PEL_INTERRUPTED) continue;
        if (n <= 0) return 1;
        data += n;
        size -= (size_t)n;
    }
    return 0;
}

static inline void pel_actor_drop(int pair[2]) {
    pel_io_close(pair[0]);
    pel_io_close(pair[1]);
}

static inline int pel_actors(int (*offer)(int), int (*accept)(int), int (*broker)(int, int)) {
    int p[2], c[2];
    if (pel_io_pair(p)) return 1;
    if (pel_io_pair(c)) {
        pel_actor_drop(p);
        return 1;
    }
    int writer = pel_actor_fork();
    if (writer == 0) {
        pel_actor_drop(c);
        pel_io_close(p[0]);
        int status = offer(p[1]);
        pel_actor_done(pel_io_close(p[1]) != 0 || status);
    }
    if (writer < 0) {
        pel_actor_drop(p);
        pel_actor_drop(c);
        return 1;
    }
    int reader = pel_actor_fork();
    if (reader == 0) {
        pel_actor_drop(p);
        pel_io_close(c[0]);
        int status = accept(c[1]);
        pel_actor_done(pel_io_close(c[1]) != 0 || status);
    }
    pel_io_close(p[1]);
    pel_io_close(c[1]);
    int status = reader < 0 || broker(p[0], c[0]);
    status |= pel_io_close(p[0]) != 0;
    status |= pel_io_close(c[0]) != 0;
    if (status) {
        pel_actor_stop(writer);
        pel_actor_stop(reader);
    }
    status |= pel_actor_join(writer);
    if (reader > 0) status |= pel_actor_join(reader);
    return status;
}

#endif
