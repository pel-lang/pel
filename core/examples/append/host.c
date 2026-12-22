#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum action { START, TRIM, SYNC_TRIM, WRITE, SYNC_DATA, ACKNOWLEDGE, FAIL };
enum event { BEGIN, SUCCESS, RETRY, ERROR };

extern size_t recover(const uint8_t *, size_t);
extern size_t prefix(const uint8_t *, size_t);
extern size_t append(size_t, size_t, size_t, size_t, size_t);
extern size_t advance(size_t, size_t, size_t);

static int save(int fd, const uint8_t *log, size_t length,
                const uint8_t *record, size_t total, size_t chunk) {
    if (total < 3 || prefix(record, total) != total) return 0;
    size_t at = recover(log, length);
    if (at > length || (at < length && prefix(log + at, length - at) != 1)) return 0;
    size_t sent = 0, tail = length - at;
    size_t action = append(START, BEGIN, tail, sent, total);
    for (;;) {
        size_t result = ERROR;
        switch (action) {
        case ACKNOWLEDGE:
            return 1;
        case TRIM:
        case SYNC_TRIM:
        case SYNC_DATA:
            if ((action == TRIM ? ftruncate(fd, (off_t)at) : fsync(fd)) == 0)
                result = SUCCESS;
            else if (errno == EINTR)
                result = RETRY;
            break;
        case WRITE: {
            size_t count = total - sent;
            if (count > chunk) count = chunk;
            ssize_t n = pwrite(fd, record + sent, count, (off_t)(at + sent));
            if (n > 0 && (size_t)n <= count) {
                sent = advance(sent, total, (size_t)n);
                result = SUCCESS;
            } else if (n < 0 && errno == EINTR) {
                result = RETRY;
            }
            break;
        }
        default:
            return 0;
        }
        action = append(action, result, tail, sent, total);
    }
}

static void check(int ok) {
    if (!ok) abort();
}

int main(void) {
    const uint8_t initial[] = {1, 1, 1, 'x', 'a', 1, 8, 2, 't', 'o', 'r', 'n'};
    const uint8_t update[] = {1, 1, 1, 'y', 'b'};
    const uint8_t remove[] = {0, 1, 0, 'x'};
    const uint8_t expected[] = {1, 1, 1, 'x', 'a', 1, 1, 1, 'y', 'b', 0, 1, 0, 'x'};
    uint8_t log[64];
    FILE *file = tmpfile();
    check(file != NULL);
    int fd = fileno(file);
    const uint8_t invalid[] = {0, 0, 1, 42};
    check(pwrite(fd, invalid, sizeof invalid, 0) == sizeof invalid);
    check(!save(fd, invalid, sizeof invalid, update, sizeof update, 1));
    check(pread(fd, log, sizeof log, 0) == sizeof invalid);
    check(memcmp(log, invalid, sizeof invalid) == 0);
    check(pwrite(fd, initial, sizeof initial, 0) == sizeof initial);
    check(save(fd, initial, sizeof initial, update, sizeof update, 1));
    check(pread(fd, log, sizeof log, 0) == 10);
    check(save(fd, log, 10, remove, sizeof remove, 2));
    check(pread(fd, log, sizeof log, 0) == sizeof expected);
    check(memcmp(expected, log, sizeof expected) == 0);
    check(!save(fd, log, sizeof expected, update, sizeof update, 0));
    check(append(WRITE, RETRY, 0, 2, 5) == WRITE);
    check(append(SYNC_DATA, ERROR, 0, 5, 5) == FAIL);
    check(fclose(file) == 0);
    return 0;
}
