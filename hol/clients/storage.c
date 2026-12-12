#include "pel_store.h"

#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)

static const char path[] = "recovery.log";
static pel_store store;
static uint8_t command[8192];

static int reset(const uint8_t *data, size_t n) {
    int fd = pel_io_open(path, PEL_RDWR | PEL_CREATE | PEL_TRUNCATE);
    CHECK(fd >= 0);
    if (n) CHECK(pel_io_write(fd, PEL_FILE, data, n) == (long)n);
    CHECK(!pel_io_close(fd));
    return 0;
}

static int snapshot(void) {
    uint8_t bytes[512];
    for (int i = 0; i < 256; i++) {
        int got = pel_store_get(&store, (uint8_t)i);
        CHECK(got >= 0 && got <= 256);
        bytes[2 * i] = got != PEL_STORE_MISSING;
        bytes[2 * i + 1] = (uint8_t)got;
    }
    CHECK(pel_io_write(1, PEL_FILE, bytes, sizeof bytes) == (long)sizeof bytes);
    return 0;
}

static int faults(void) {
    uint8_t bad[] = {1, 7, 1, 1, 4, 0};
    CHECK(pel_store_open(&store, "absent/file") == PEL_STORE_ERROR);
    CHECK(store.error && store.fd == -1 && pel_store_get(&store, 1) == PEL_STORE_STATE);
    for (int tag = 0; tag < 256; tag++) {
        if (tag == 1) continue;
        bad[5] = (uint8_t)tag;
        CHECK(!reset(bad, sizeof bad));
        int fd = pel_io_open(path, PEL_RDWR | PEL_APPEND);
        CHECK(fd >= 0 && pel_store_attach(&store, fd) == PEL_STORE_INVALID);
        CHECK(!pel_io_alive(fd) && store.fd == -1 && pel_store_get(&store, 1) == PEL_STORE_STATE);
    }
    CHECK(!reset(bad, 5));
    int fd = pel_io_open(path, PEL_READ);
    CHECK(fd >= 0 && pel_store_attach(&store, fd) == PEL_STORE_ERROR);
    CHECK(!pel_io_alive(fd) && store.error > 0 && store.fd == -1);
    fd = pel_io_open(path, PEL_WRITE | PEL_APPEND);
    CHECK(fd >= 0 && pel_store_attach(&store, fd) == PEL_STORE_ERROR);
    CHECK(!pel_io_alive(fd) && store.error > 0 && store.fd == -1);
    CHECK(!pel_store_open(&store, path) && pel_store_get(&store, 1) == 7);
    CHECK(pel_store_open(&store, path) == PEL_STORE_STATE);
    CHECK(pel_store_stage(&store, 1, 9, 0) == PEL_STORE_INVALID);
    CHECK(pel_store_stage(&store, 1, 9, 2) == PEL_STORE_INVALID);
    fd = store.fd;
    CHECK(!pel_store_close(&store) && !pel_io_alive(fd) && pel_store_close(&store) == PEL_STORE_STATE);
    fd = pel_io_open(path, PEL_READ);
    CHECK(fd >= 0 && !pel_store_attach(&store, fd));
    CHECK(pel_store_delete(&store, 1) == PEL_STORE_ERROR && store.error > 0);
    CHECK(pel_store_get(&store, 1) == 7 && pel_store_sync(&store) == PEL_STORE_STATE);
    CHECK(pel_store_close(&store) == PEL_STORE_ERROR && !pel_io_alive(fd));
    for (int clean = 0; clean < 2; clean++) {
        CHECK(!pel_store_open(&store, path));
        CHECK(!pel_store_put(&store, 1, 8));
        if (clean) CHECK(!pel_store_sync(&store));
        CHECK(!pel_io_close(store.fd));
        store.fd = -1;
        if (!clean) {
            CHECK(pel_store_sync(&store) == PEL_STORE_ERROR && store.error > 0);
            CHECK(pel_store_get(&store, 1) == 8 && pel_store_put(&store, 1, 9) == PEL_STORE_STATE);
        }
        CHECK(pel_store_close(&store) == PEL_STORE_ERROR && store.error > 0);
        CHECK(pel_store_close(&store) == PEL_STORE_STATE);
    }
    CHECK(!pel_store_open(&store, path) && pel_store_get(&store, 1) == 8);
    CHECK(!pel_store_close(&store));
    CHECK(!pel_io_unlink(path));
    return 0;
}

static int fill(void) {
    CHECK(!reset(0, 0) && !pel_store_open(&store, path));
    size_t i;
    for (i = 0; i < 22000; i++) {
        if (pel_store_put(&store, 9, (uint8_t)i)) break;
        if (i == 0) CHECK(!pel_store_sync(&store));
    }
    CHECK(i > 0 && i < 22000 && store.error == PEL_NO_SPACE);
    CHECK(store.state[1] > 0 && store.state[1] < 3);
    int value = (uint8_t)(i - 1);
    CHECK(pel_store_get(&store, 9) == value && pel_store_delete(&store, 9) == PEL_STORE_STATE);
    int fd = store.fd;
    CHECK(pel_store_close(&store) == PEL_STORE_ERROR && !pel_io_alive(fd));
    CHECK(!pel_store_open(&store, path) && pel_store_get(&store, 9) == value);
    CHECK(!pel_store_close(&store));
    return 0;
}

static int cut(uint8_t mode, size_t bytes, const uint8_t *records, size_t length) {
    CHECK(bytes <= length && length % 3 == 0);
    CHECK(!reset(0, 0) && !pel_store_open(&store, path));
    for (size_t i = 0; i < length; i += 3) {
        CHECK(!pel_store_stage(&store, records[i], records[i + 1], records[i + 2]));
        CHECK(pel_store_get(&store, 1) == PEL_STORE_STATE && pel_store_sync(&store) == PEL_STORE_STATE);
        for (size_t j = 0; j < 3; j++) {
            if (i + j == bytes) {
                if (mode == 'W') return 0;
                if (mode == 'Z') {
                    CHECK(pel_store_step(&store, 0) == PEL_STORE_ERROR);
                    CHECK(!snapshot());
                    CHECK(pel_store_put(&store, 0, 1) == PEL_STORE_STATE);
                    CHECK(pel_store_step(&store, 1) == PEL_STORE_STATE);
                }
                int fd = store.fd;
                CHECK(pel_store_close(&store) == PEL_STORE_ERROR && !pel_io_alive(fd));
                return 0;
            }
            CHECK(pel_store_step(&store, 1) == (j == 2 ? 0 : PEL_STORE_MORE));
        }
        if (i % 15 == 3) CHECK(!pel_store_sync(&store));
    }
    CHECK(mode == 'W');
    return 0;
}

static int pel_main(void) {
    size_t n = 0;
    while (n < sizeof command) {
        long done = pel_io_read(0, command + n, sizeof command - n);
        if (done == -PEL_INTERRUPTED) continue;
        CHECK(done >= 0);
        if (!done) break;
        n += (size_t)done;
    }
    if (!n) return faults();
    if (command[0] == 'L') return fill();
    if (command[0] == 'R') {
        CHECK(n == 1 || n == 4);
        CHECK(!pel_store_open(&store, path) && !snapshot());
        if (n == 4) {
            CHECK(!pel_store_stage(&store, command[1], command[2], command[3]));
            CHECK(pel_store_step(&store, 2) == PEL_STORE_MORE && !pel_store_step(&store, 2));
            CHECK(!pel_store_sync(&store));
        }
        int fd = store.fd;
        CHECK(!pel_store_close(&store) && !pel_io_alive(fd));
        return 0;
    }
    CHECK(n >= 3 && (command[0] == 'W' || command[0] == 'Z' || command[0] == 'T'));
    return cut(command[0], command[1] + 256u * command[2], command + 3, n - 3);
}

#include "pel_main.h"
