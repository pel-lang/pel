#ifndef PEL_STORE_H
#define PEL_STORE_H
#include "journal.h"
#include "pel_io.h"

enum {
    PEL_STORE_INVALID = -3, PEL_STORE_ERROR = -2, PEL_STORE_STATE = -1, PEL_STORE_MORE = 1,
    PEL_STORE_MISSING = 256
};

typedef struct {
    int fd;
    int error;
    uint8_t state[518];
} pel_store;

static inline int pel_store_sync(pel_store *s) {
    if (s->state[0] != 2) return PEL_STORE_STATE;
    int result;
    do {
        result = pel_io_sync(s->fd);
    } while (result == -PEL_INTERRUPTED);
    s->error = -result;
    uint8_t error = result != 0;
    return journal_sync(&error, 1, s->state, sizeof s->state) ? PEL_STORE_ERROR : 0;
}

static inline int pel_store_close(pel_store *s) {
    if (s->state[0] < 2) return PEL_STORE_STATE;
    if (s->state[0] == 3) {
        uint8_t abort = 0;
        journal_written(&abort, 1, s->state, sizeof s->state);
    }
    if (s->state[0] == 2 && !s->state[5]) pel_store_sync(s);
    int result = pel_io_close(s->fd);
    s->fd = -1;
    if (!s->error) s->error = -result;
    uint8_t error = result != 0;
    return journal_close(&error, 1, s->state, sizeof s->state) ? PEL_STORE_ERROR : 0;
}

static inline int pel_store_attach(pel_store *s, int fd) {
    if (s->state[0]) return PEL_STORE_STATE;
    uint8_t error = fd < 0;
    s->fd = error ? -1 : fd;
    s->error = error ? -fd : 0;
    if (journal_open(&error, 1, s->state, sizeof s->state)) return PEL_STORE_ERROR;
    uint8_t buf[1024];
    long offset = 0;
    long result;
    for (;;) {
        result = pel_io_read(fd, buf, sizeof buf);
        if (result == -PEL_INTERRUPTED) continue;
        if (result <= 0) break;
        for (long i = 0; i < result; i++) {
            if (journal_scan(buf + i, 1, s->state, sizeof s->state)) {
                pel_store_close(s);
                return PEL_STORE_INVALID;
            }
        }
        offset += result;
    }
    if (result == 0 && s->state[1]) {
        do {
            result = pel_io_trim(fd, offset - s->state[1]);
        } while (result == -PEL_INTERRUPTED);
    }
    error = result < 0;
    s->error = (int)-result;
    if (journal_resume(&error, 1, s->state, sizeof s->state)) {
        pel_store_close(s);
        return PEL_STORE_ERROR;
    }
    return 0;
}

static inline int pel_store_open(pel_store *s, const char *path) {
    if (s->state[0]) return PEL_STORE_STATE;
    int fd;
    do {
        fd = pel_io_open(path, PEL_RDWR | PEL_CREATE | PEL_APPEND);
    } while (fd == -PEL_INTERRUPTED);
    return pel_store_attach(s, fd);
}

static inline int pel_store_get(pel_store *s, uint8_t key) {
    if (s->state[0] != 2 && s->state[0] != 4) return PEL_STORE_STATE;
    return (int)journal_get(&key, 1, s->state, sizeof s->state);
}

static inline int pel_store_stage(pel_store *s, uint8_t key, uint8_t value, uint8_t tag) {
    if (s->state[0] != 2) return PEL_STORE_STATE;
    if (tag > 1 || (!tag && value)) return PEL_STORE_INVALID;
    uint8_t q[] = {key, value, tag};
    return (int)journal_stage(q, sizeof q, s->state, sizeof s->state);
}

static inline int pel_store_step(pel_store *s, size_t limit) {
    if (s->state[0] != 3) return PEL_STORE_STATE;
    size_t cursor = s->state[1];
    size_t n = 3 - cursor;
    if (n > limit) n = limit;
    long result;
    do {
        result = n ? pel_io_write(s->fd, PEL_FILE, s->state + 2 + cursor, n) : 0;
    } while (result == -PEL_INTERRUPTED);
    s->error = result < 0 ? (int)-result : 0;
    uint8_t accepted = result > 0 ? (uint8_t)result : 0;
    size_t status = journal_written(&accepted, 1, s->state, sizeof s->state);
    return status == 2 ? PEL_STORE_ERROR : status == 1 ? 0 : PEL_STORE_MORE;
}

static inline int pel_store_update(pel_store *s, uint8_t key, uint8_t value, uint8_t tag) {
    int status = pel_store_stage(s, key, value, tag);
    if (status) return status;
    do {
        status = pel_store_step(s, 3);
    } while (status == PEL_STORE_MORE);
    return status;
}

static inline int pel_store_put(pel_store *s, uint8_t key, uint8_t value) {
    return pel_store_update(s, key, value, 1);
}

static inline int pel_store_delete(pel_store *s, uint8_t key) {
    return pel_store_update(s, key, 0, 0);
}

#endif
