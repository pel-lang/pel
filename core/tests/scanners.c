#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef size_t Scanner(const uint8_t *, size_t);
extern Scanner journal, scan_journal, records, scan_records, recover, scan_recover;

static void require(int p) {
    if (!p)
        abort();
}

static size_t length(const uint8_t *data) {
    size_t value = 0;
    for (size_t i = 4; i > 0; i--)
        value = value * 256 + data[i - 1];
    return value;
}

static size_t next(const uint8_t *p, size_t n, int format) {
    if (format == 0) {
        if (n < 3 || p[0] > 1 || (p[0] == 0 && p[2]))
            return 0;
        return 3 + p[1] + p[2];
    }
    if (n < 4)
        return 0;
    if (format == 1)
        return 4 + length(p);
    if (!memcmp(p, "DONE", 4))
        return 4;
    if (n < 8 || memcmp(p, "DATA", 4))
        return 0;
    return 8 + length(p + 4);
}

static void compare(int format, const uint8_t *input, size_t n) {
    Scanner *original[] = {recover, records, journal};
    Scanner *derived[] = {scan_recover, scan_records, scan_journal};
    size_t at = 0;
    while (at < n) {
        size_t step = next(input + at, n - at, format);
        if (!step || step > n - at)
            break;
        at += step;
    }
    require(original[format](input, n) == at);
    require(derived[format](input, n) == at);
}

static void boundaries(void) {
    static const uint8_t keys[] = {1, 1, 2, 'x', 5, 6, 0, 1, 0, 'x', 1, 0, 0, 1, 0, 255};
    static const uint8_t values[] = {1, 0, 0, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0, 4, 5, 255, 255, 255, 255};
    static const uint8_t entries[] = "DATB\0\0\0\0DONEDATA\3\0\0\0abcDONEDATA\377\377\377\377";
    const uint8_t *samples[] = {keys, values, entries + 8, entries};
    const size_t sizes[] = {sizeof keys, sizeof values, sizeof entries - 9, sizeof entries - 1};
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *region = mmap(NULL, page * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    require(region != MAP_FAILED);
    require(!mprotect(region + page, page, PROT_NONE));
    for (int k = 0; k < 4; k++) {
        int format = k > 2 ? 2 : k;
        for (size_t n = 0; n <= sizes[k]; n++) {
            uint8_t *p = region + page - n;
            if (n)
                memcpy(p, samples[k], n);
            compare(format, p, n);
            for (size_t i = 0; i < n; i++) {
                for (unsigned bit = 1; bit <= 128; bit <<= 1) {
                    p[i] ^= bit;
                    compare(format, p, n);
                    p[i] ^= bit;
                }
            }
        }
    }
    require(!munmap(region, 2 * page));
}

static void repair(Scanner *scan) {
    static const uint8_t torn[] = "DATA\3\0\0\0abcDONEDATA\7\0\0\0xy";
    static const uint8_t update[] = "DATA\1\0\0\0zDONE";
    uint8_t data[96];
    FILE *f = tmpfile();
    require(f != NULL);
    int fd = fileno(f);
    require(pwrite(fd, torn, sizeof torn - 1, 0) == sizeof torn - 1);
    require(pread(fd, data, sizeof data, 0) == sizeof torn - 1);
    size_t end = scan(data, sizeof torn - 1);
    require(end == 15 && !ftruncate(fd, (off_t)end));
    require(pwrite(fd, update, sizeof update - 1, (off_t)end) == sizeof update - 1);
    size_t size = end + sizeof update - 1;
    require(pread(fd, data, sizeof data, 0) == (ssize_t)size);
    require(!memcmp(data, torn, end) && !memcmp(data + end, update, sizeof update - 1));
    require(scan(data, size) == size);
    require(!fclose(f));
}

int main(void) {
    boundaries();
    repair(journal);
    repair(scan_journal);
    return 0;
}
