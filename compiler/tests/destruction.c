#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct { size_t id, bytes, active; } Event;
typedef struct { size_t stride, mask; } Layout;
typedef struct { size_t id, bytes, cookie; } Header;

static const size_t seal = UINT64_C(0x45cf1dab639104b2);
static const Layout *layout;
static Event *history;
static size_t limit, length, attempts, fail, live;

static void require(int ok, int line) {
    if (!ok) {
        fprintf(stderr, "hook failure at line %d after %zu events\n", line, length);
        abort();
    }
}

void observe(Event *events, size_t capacity, Layout *types, size_t failed) {
    require(!live, __LINE__);
    history = events;
    layout = types;
    fail = failed;
    limit = capacity;
    length = attempts = 0;
}

size_t observed(void) {
    require(!live, __LINE__);
    return length;
}

static void event(size_t id, size_t bytes) {
    require(length < limit, __LINE__);
    history[length++] = (Event){id, bytes, live};
}

static Header *owner(void *p) {
    Header *h = (Header *)p - 1;
    size_t end;
    require(h->cookie == seal && h->bytes && h->id, __LINE__);
    memcpy(&end, (uint8_t *)p + h->bytes, sizeof end);
    require(end == seal, __LINE__);
    return h;
}

static void forget(Header *h) {
    memset(h + 1, 0xba, h->bytes);
    h->cookie = 0;
    free(h);
}

void *pel_realloc(void *old, size_t bytes) {
    require(bytes && bytes <= 16777216, __LINE__);
    Header *prior = old ? owner(old) : NULL;
    size_t id = prior ? prior->id : 0;
    if (++attempts == fail) {
        event(id, bytes);
        return NULL;
    }
    Header *h = malloc(sizeof *h + bytes + sizeof seal);
    require(h != NULL, __LINE__);
    *h = (Header){id ? id : attempts, bytes, seal};
    void *p = h + 1;
    memset(p, 0xfb, bytes);
    memcpy((uint8_t *)p + bytes, &seal, sizeof seal);
    if (prior) {
        memcpy(p, old, prior->bytes < bytes ? prior->bytes : bytes);
        forget(prior);
    } else {
        live++;
    }
    event(id, bytes);
    return p;
}

void pel_free(void *p) {
    require(live && p, __LINE__);
    Header *h = owner(p);
    require(h->id <= limit, __LINE__);
    Layout fields = layout[h->id];
    if (fields.mask) {
        require(fields.stride && !(h->bytes % fields.stride), __LINE__);
        for (size_t i = 0; i < h->bytes; i += fields.stride) {
            for (size_t j = 0; j < fields.stride / 8; j++)
                if (fields.mask & (UINT64_C(1) << j))
                    require(((size_t *)p)[i / 8 + j] == 0, __LINE__);
        }
    }
    live--;
    event(h->id, 0);
    forget(h);
}

ssize_t pel_read(int fd, void *data, size_t n) {
    return read(fd, data, n);
}

ssize_t pel_write(int fd, const void *data, size_t n) {
    return write(fd, data, n);
}
