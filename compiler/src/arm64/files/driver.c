#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef uint64_t W;
typedef struct { W value, error; } Result;
Result pel_host_os_open(const uint8_t *, W, W);
W pel_host_os_close(W);
W pel_host_os_sync(W);
Result probe_open(const uint8_t *, W, W);
W probe_close(W);
W probe_sync(W);

static const uint8_t path[] = "log!";
static void expect(Result result, W value, W error) {
    assert(result.value == value && result.error == error);
}

static int file(W mode, int flags, mode_t permissions) {
    Result opened = pel_host_os_open(path, 3, mode);
    assert(!opened.error && opened.value <= INT_MAX);
    int fd = opened.value;
    struct stat info;
    assert(!fstat(fd, &info) && (info.st_mode & 0777) == permissions);
    assert(fcntl(fd, F_GETFD) == FD_CLOEXEC);
    assert((fcntl(fd, F_GETFL) & (O_ACCMODE | O_APPEND)) == flags);
    return fd;
}

static void actual_files(void) {
    umask(0);
    expect(pel_host_os_open(path, 3, 0), 0, ENOENT);
    int fd = file(1, O_WRONLY, 0666);
    assert(write(fd, "ab", 2) == 2);
    assert(!pel_host_os_sync(fd) && !pel_host_os_close(fd));
    assert(pel_host_os_close(fd) == EBADF && pel_host_os_sync(fd) == EBADF);
    expect(pel_host_os_open(path, 3, 1), 0, EEXIST);
    fd = file(2, O_WRONLY | O_APPEND, 0666);
    assert(lseek(fd, 0, SEEK_SET) == 0 && write(fd, "c", 1) == 1);
    assert(!pel_host_os_close(fd));
    fd = file(0, O_RDONLY, 0666);
    char bytes[4];
    assert(read(fd, bytes, sizeof bytes) == 3 && !memcmp(bytes, "abc", 3));
    assert(!pel_host_os_close(fd) && !unlink("log"));
    umask(0027);
    fd = file(2, O_WRONLY | O_APPEND, 0640);
    assert(!pel_host_os_close(fd) && !unlink("log"));
}

static char buffer[5];
static int allocations, live, deny, calls, interrupted, fault, flags;
static W result;

void *stub_malloc(size_t n) {
    assert(n == 4 && !live);
    ++allocations;
    if (deny) return NULL;
    live = 1;
    memset(buffer, '!', sizeof buffer);
    return buffer;
}

void stub_free(void *p) {
    assert(p == buffer && live);
    live = 0;
    errno = EBUSY;
}

static W answer(void) {
    assert(calls <= interrupted);
    if (calls++ < interrupted) {
        errno = EINTR;
        return UINT32_MAX;
    }
    errno = fault;
    return result;
}

W stub_open(const char *name, int actual, ...) {
    assert(live && name == buffer && !memcmp(name, "log\0!", sizeof buffer));
    assert(actual == (flags | O_CLOEXEC));
    va_list args;
    va_start(args, actual);
    assert(va_arg(args, int) == 0666);
    va_end(args);
    return answer();
}

W stub_close(int fd) {
    assert(fd == INT_MAX);
    return answer();
}

W stub_fsync(int fd) {
    assert(fd == 0);
    return answer();
}

static void open_errors(void) {
    expect(probe_open(NULL, 0, 1), 0, EINVAL);
    expect(probe_open(NULL, PTRDIFF_MAX, 0), 0, EINVAL);
    expect(probe_open(NULL, UINT64_MAX, 2), 0, EINVAL);
    expect(probe_open(NULL, 1, 3), 0, EINVAL);
    expect(probe_open(NULL, 1, UINT64_C(1) << 32), 0, EINVAL);
    expect(probe_open((const uint8_t *)"l\0g", 3, 1), 0, EINVAL);
    expect(probe_open(path, sizeof path, 2), 0, EINVAL);
    assert(!allocations);
    deny = 1;
    expect(probe_open(path, 3, 1), 0, ENOMEM);
    assert(allocations == 1 && !live && !calls);
    deny = 0;
    interrupted = 2;
    result = UINT64_C(0xabcdef007fffffff);
    flags = O_WRONLY | O_CREAT | O_EXCL;
    expect(probe_open(path, 3, 1), INT_MAX, 0);
    assert(calls == 3 && allocations == 2 && !live);
    calls = 0;
    flags = O_WRONLY | O_CREAT | O_APPEND;
    result = UINT32_C(0x80000000);
    fault = EACCES;
    expect(probe_open(path, 3, 2), 0, EACCES);
    assert(calls == 3 && allocations == 3 && !live);
    calls = interrupted = fault = 0;
    flags = O_RDONLY;
    result = UINT32_MAX;
    expect(probe_open(path, 3, 0), 0, EIO);
    assert(calls == 1 && allocations == 4 && !live);
}

static void descriptor_errors(void) {
    calls = 0;
    assert(probe_close((W)INT_MAX + 1) == EBADF);
    assert(probe_sync(UINT64_MAX) == EBADF && !calls);
    result = UINT32_MAX;
    fault = EINTR;
    assert(probe_close(INT_MAX) == EINTR && calls == 1);
    calls = fault = 0;
    assert(probe_close(INT_MAX) == EIO && calls == 1);
    calls = 0;
    interrupted = 2;
    result = UINT64_C(0xdeadbeef00000000);
    assert(probe_sync(0) == 0 && calls == 3);
    calls = 0;
    fault = ENOSPC;
    result = 1;
    assert(probe_sync(0) == ENOSPC && calls == 3);
    calls = interrupted = 0;
    fault = -7;
    assert(probe_sync(0) == (W)-7 && calls == 1);
}

int main(void) {
    actual_files();
    open_errors();
    descriptor_errors();
    return 0;
}
