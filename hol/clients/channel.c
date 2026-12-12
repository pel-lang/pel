#include "pel_channel.h"

static pel_channel a, b;
static uint8_t input[257], encoded[1024];
static const char *const path = "frames.tmp";

static int same(const uint8_t *x, const uint8_t *y, size_t n) {
    for (size_t j = 0; j < n; j++) if (x[j] != y[j]) return 0;
    return 1;
}

static int splits(void) {
    static uint8_t h[272];
    const uint8_t open[] = {PEL_FILE, 0};
    if (stream_acquire(open, 2, h, sizeof h)) return 1;
    for (size_t j = 260; j < sizeof h; j++) h[j] = 203;
    for (size_t n = 0; n <= 255; n++) {
        uint8_t size = (uint8_t)n;
        for (size_t split = 0; split <= n; split++) {
            if (stream_prefix(&size, 1, h, sizeof h) != 1) return 2;
            if (split && stream_feed(input, split, h, sizeof h) != split) return 3;
            if (split < n && (h[1] != 1 || stream_feed(input + split, n + 2 - split, h, sizeof h) != n - split))
                return 4;
            if (h[1] != 2 || h[2] != n || h[4] != n || !same(h + 5, input, n)) return 5;
            uint8_t wrote = (uint8_t)split;
            if (split && (stream_sent(&wrote, 1, h, sizeof h) || h[3] != split || h[1] != 3)) return 6;
            if (n - split == 255) {
                wrote = 1;
                if (stream_sent(&wrote, 1, h, sizeof h) || h[3] != 1) return 7;
            }
            wrote = (uint8_t)(n + 1 - h[3]);
            if (stream_sent(&wrote, 1, h, sizeof h) != 1 || h[1] || h[2] || h[3]) return 8;
            for (size_t j = 260; j < sizeof h; j++) if (h[j] != 203) return 9;
        }
    }
    return 0;
}

static int close_once(pel_channel *c) {
    int fd = c->fd;
    if (!pel_io_alive(fd) || pel_channel_close(c) || pel_io_alive(fd)) return 1;
    if (c->state[0] || c->fd != -1 || pel_channel_close(c) != PEL_STATE) return 2;
    if (pel_channel_queue(c, input, 1) != PEL_STATE || pel_channel_poll(c, 1) != PEL_STATE) return 3;
    return 0;
}

static int files(void) {
    if (pel_channel_open(&a, path, PEL_READ) != PEL_ERROR || !a.error || a.state[0]) return 10;
    if (pel_channel_open(&a, path, PEL_WRITE | PEL_CREATE | PEL_EXCLUSIVE)) return 11;
    if (pel_channel_open(&a, path, PEL_READ) != PEL_STATE) return 12;
    if (pel_channel_queue(&a, input, 256) != PEL_STATE || a.state[1]) return 13;
    for (size_t n = 0; n <= 255; n++) {
        if (pel_channel_queue(&a, input, n) != PEL_FRAME) return 14;
        size_t writes = 0;
        int result;
        do {
            if (pel_channel_signal(&a, -PEL_INTERRUPTED, 0) != PEL_WAIT) return 15;
            result = pel_channel_flush(&a, 7);
            writes++;
        } while (result == PEL_MORE);
        if (result != PEL_FRAME || writes != (n + 7) / 7) return 16;
    }
    if (pel_io_sync(a.fd) || close_once(&a)) return 17;
    for (size_t limit = 1; limit <= 1024; limit *= 4) {
        if (pel_channel_open(&a, path, PEL_READ)) return 18;
        for (size_t n = 0; n <= 255; n++) {
            if (pel_channel_poll(&a, limit) != PEL_FRAME || a.state[4] != n || !same(a.state + 5, input, n))
                return 19;
            if (pel_channel_accept(&a) != (int)n) return 20;
        }
        if (pel_channel_poll(&a, limit) != PEL_EOF || a.state[1] != 4 || close_once(&a)) return 21;
    }
    if (pel_channel_open(&a, path, PEL_READ)) return 22;
    if (pel_channel_queue(&a, input, 2) != PEL_FRAME || pel_channel_flush(&a, 3) != PEL_ERROR ||
        !a.error || a.state[1] != 6 || close_once(&a)) return 23;
    if (pel_channel_open(&a, path, PEL_WRITE) || pel_channel_poll(&a, 8) != PEL_ERROR || !a.error ||
        a.state[1] != 6 || close_once(&a)) return 24;
    if (pel_channel_open(&a, path, PEL_READ) || pel_io_close(a.fd) ||
        pel_channel_close(&a) != PEL_ERROR || !a.error || a.state[0]) return 25;
    return pel_io_unlink(path) ? 26 : 0;
}

static int sockets(void) {
    if (pel_channel_pair(&a, &a) != PEL_STATE || pel_channel_pair(&a, &b)) return 27;
    if (pel_io_nonblock(b.fd) || pel_channel_poll(&b, 16) != PEL_WAIT || b.error != PEL_BLOCKED) return 28;
    size_t size = 0;
    for (size_t n = 0; n < 40; n++) {
        encoded[size++] = (uint8_t)n;
        for (size_t i = 0; i < n; i++) encoded[size++] = input[i];
    }
    if (pel_io_write(a.fd, PEL_SOCKET, encoded, size) != (long)size) return 29;
    for (size_t n = 0; n < 40; n++) {
        if (pel_channel_poll(&b, 1024) != PEL_FRAME || !same(b.state + 5, input, n)) return 30;
        if (!n && b.next >= b.end) return 31;
        if (pel_channel_accept(&b) != (int)n) return 32;
    }
    if (pel_channel_queue(&a, input, 255) != PEL_FRAME) return 33;
    for (size_t i = 0; i < 256; i++) {
        int final = i == 255;
        if (pel_channel_flush(&a, 1) != (final ? PEL_FRAME : PEL_MORE)) return 34;
        if (pel_channel_poll(&b, 7) != (final ? PEL_FRAME : PEL_WAIT)) return 35;
        if (b.state[2] != i || !same(b.state + 5, input, i)) return 36;
    }
    if (pel_channel_accept(&b) != 255 || pel_io_shutdown(a.fd) || pel_channel_poll(&b, 64) != PEL_EOF) return 37;
    if (close_once(&a) || close_once(&b)) return 38;
    if (pel_channel_pair(&a, &b) || pel_channel_queue(&a, input, 11) != PEL_FRAME) return 39;
    if (pel_channel_flush(&a, 3) != PEL_MORE || close_once(&a)) return 40;
    if (pel_channel_poll(&b, 5) != PEL_SHORT || b.state[1] != 5 || b.state[2] != 2 || close_once(&b)) return 41;
    if (pel_channel_pair(&a, &b) || pel_channel_queue(&a, input, 35) != PEL_FRAME) return 42;
    if (pel_channel_flush(&a, 8) != PEL_MORE || close_once(&b)) return 43;
    if (pel_channel_flush(&a, 1) != PEL_ERROR || !a.error || a.state[3] != 8 || close_once(&a)) return 44;
    if (pel_channel_pair(&a, &b) || pel_channel_queue(&a, input, 17) != PEL_FRAME) return 45;
    if (pel_channel_signal(&a, 0, 0) != PEL_ERROR || a.state[1] != 6 || close_once(&a) || close_once(&b)) return 46;
    return 0;
}

static int backpressure(void) {
    if (pel_channel_pair(&a, &b) || pel_io_nonblock(a.fd) || pel_io_nonblock(b.fd)) return 47;
    if (pel_channel_queue(&a, input, 255) != PEL_FRAME || pel_channel_flush(&a, 23) != PEL_MORE) return 48;
    size_t queued = 23;
    for (;;) {
        size_t offset = a.state[3];
        int status = pel_channel_flush(&a, 255);
        if (status == PEL_WAIT) {
            if (a.error != PEL_BLOCKED || a.state[3] != offset) return 49;
            break;
        }
        if (queued > (1u << 24) || (status != PEL_MORE && status != PEL_FRAME)) return 50;
        queued += (status == PEL_FRAME ? 256 : a.state[3]) - offset;
        if (status == PEL_FRAME && pel_channel_queue(&a, input, 255) != PEL_FRAME) return 51;
    }
    size_t received = 0;
    for (int pass = 0; pass < 2; pass++) {
        if (pass) {
            int status;
            do {
                status = pel_channel_flush(&a, 255);
            } while (status == PEL_MORE);
            if (status != PEL_FRAME || a.error) return 52;
            queued += 256 - queued % 256;
        }
        while (received < queued) {
            long n = pel_io_read(b.fd, encoded, sizeof encoded);
            if (n <= 0 || received + n > queued) return 53;
            for (long i = 0; i < n; i++) {
                size_t offset = received++ % 256;
                if (encoded[i] != (offset ? input[offset - 1] : 255)) return 54;
            }
        }
    }
    return close_once(&a) || close_once(&b) ? 55 : 0;
}

static int pel_main(void) {
    for (size_t i = 0; i < sizeof input; i++) input[i] = (uint8_t)(i * 71 + 23);
    int status = splits();
    if (status) return status;
    status = files();
    if (status) return status;
    status = sockets();
    return status ? status : backpressure();
}

#include "pel_main.h"
