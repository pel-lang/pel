#ifndef PEL_CHANNEL_H
#define PEL_CHANNEL_H
#include "pel_io.h"
#include "stream.h"

enum {
    PEL_STATE = -4, PEL_ERROR = -3, PEL_SHORT = -2, PEL_WAIT = -1, PEL_EOF = 0,
    PEL_FRAME = 1, PEL_MORE = 2
};

typedef struct {
    int fd;
    int error;
    uint8_t state[260];
    uint8_t input[1024];
    size_t next;
    size_t end;
} pel_channel;

static inline int pel_channel_acquire(pel_channel *c, uint8_t kind, int fd) {
    if (c->state[0] || (kind != PEL_FILE && kind != PEL_SOCKET)) return PEL_STATE;
    uint8_t event[] = {kind, fd < 0};
    c->error = fd < 0 ? -fd : 0;
    c->fd = fd < 0 ? -1 : fd;
    c->next = c->end = 0;
    return stream_acquire(event, 2, c->state, sizeof c->state) ? PEL_ERROR : 0;
}

static inline int pel_channel_open(pel_channel *c, const char *path, int flags) {
    if (c->state[0]) return PEL_STATE;
    return pel_channel_acquire(c, PEL_FILE, pel_io_open(path, flags));
}

static inline int pel_channel_pair(pel_channel *a, pel_channel *b) {
    if (a == b || a->state[0] || b->state[0]) return PEL_STATE;
    int fds[2];
    int result = pel_io_pair(fds);
    int first = pel_channel_acquire(a, PEL_SOCKET, result ? result : fds[0]);
    int second = pel_channel_acquire(b, PEL_SOCKET, result ? result : fds[1]);
    return first ? first : second;
}

static inline int pel_channel_close(pel_channel *c) {
    if (!c->state[0]) return PEL_STATE;
    int result = pel_io_close(c->fd);
    c->fd = -1;
    c->error = -result;
    uint8_t event = result != 0;
    return stream_release(&event, 1, c->state, sizeof c->state) ? PEL_ERROR : 0;
}

static inline int pel_channel_signal(pel_channel *c, long result, int reading) {
    if (!c->state[0] || c->state[1] > 3 || result > 0 || (reading && c->state[1] > 1)) return PEL_STATE;
    int retry = result == -PEL_BLOCKED || result == -PEL_INTERRUPTED;
    c->error = (int)-result;
    uint8_t event = retry ? 0 : (reading && !result ? 1 : 2);
    size_t phase = stream_signal(&event, 1, c->state, sizeof c->state);
    if (phase == 4) return PEL_EOF;
    if (phase == 5) return PEL_SHORT;
    return phase == 6 ? PEL_ERROR : PEL_WAIT;
}

static inline int pel_channel_poll(pel_channel *c, size_t limit) {
    if (!c->state[0] || !limit || c->state[1] > 2) return PEL_STATE;
    if (limit > sizeof c->input) limit = sizeof c->input;
    while (c->state[1] < 2) {
        if (c->next == c->end) {
            long got = pel_io_read(c->fd, c->input, limit);
            if (got <= 0) return pel_channel_signal(c, got, 1);
            c->error = 0;
            c->next = 0;
            c->end = (size_t)got;
        }
        size_t available = c->end - c->next;
        const uint8_t *q = c->input + c->next;
        c->next += c->state[1] ? stream_feed(q, available, c->state, sizeof c->state)
                               : stream_prefix(q, available, c->state, sizeof c->state);
    }
    return PEL_FRAME;
}

static inline int pel_channel_accept(pel_channel *c) {
    if (!c->state[0] || c->state[1] != 2) return PEL_STATE;
    const uint8_t empty = 0;
    return (int)stream_accept(&empty, 0, c->state, sizeof c->state);
}

static inline int pel_channel_queue(pel_channel *c, const uint8_t *data, size_t n) {
    if (!c->state[0] || c->state[1] || n > 255 || (n && !data)) return PEL_STATE;
    uint8_t size = (uint8_t)n;
    stream_prefix(&size, 1, c->state, sizeof c->state);
    if (n) stream_feed(data, n, c->state, sizeof c->state);
    return PEL_FRAME;
}

static inline int pel_channel_flush(pel_channel *c, size_t limit) {
    if (!c->state[0] || !limit || (c->state[1] != 2 && c->state[1] != 3)) return PEL_STATE;
    size_t n = c->state[4] + 1u - c->state[3];
    if (n > limit) n = limit;
    if (n > 255) n = 255;
    long wrote = pel_io_write(c->fd, c->state[0], &c->state[4 + c->state[3]], n);
    if (wrote <= 0) return pel_channel_signal(c, wrote, 0);
    c->error = 0;
    uint8_t event = (uint8_t)wrote;
    return stream_sent(&event, 1, c->state, sizeof c->state) ? PEL_FRAME : PEL_MORE;
}

#endif
