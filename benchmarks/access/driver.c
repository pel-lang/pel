#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "access.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

_Static_assert(sizeof(size_t) == 8, "requires 64-bit size_t");
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "requires little-endian integers");

static void require(int ok, const char *reason) {
    if (!ok) {
        fprintf(stderr, "%s\n", reason);
        exit(1);
    }
}

static uint64_t next(uint64_t *state) {
    uint64_t x = (*state += UINT64_C(0x9e3779b97f4a7c15));
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static uint64_t now(clockid_t id) {
    struct timespec t;
    require(clock_gettime(id, &t) == 0, "clock failure");
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static uint64_t number(const char *text) {
    char *end = NULL;
    uint64_t n = strtoull(text, &end, 10);
    require(text != end && !*end, "invalid number");
    return n;
}

static void *buffer(size_t bytes) {
    void *ptr = NULL;
    require(!posix_memalign(&ptr, PAD, bytes), "allocation failed");
    return ptr;
}

int main(int argc, char **argv) {
    require(argc == 6, "expected operation, bytes, start, seed, target ms");
    size_t id = 0;
    while (id < job_count && strcmp(argv[1], jobs[id].name)) ++id;
    require(id < job_count, "unknown operation");
    size_t n = number(argv[2]), start = number(argv[3]);
    uint64_t seed = number(argv[4]), target = number(argv[5]);
    require(n >= STRIDE && n <= (64u << 20) && n % STRIDE == 0 && start < PAD, "invalid layout");
    require(target >= 1 && target <= 1000, "invalid target");
    target *= 1000000u;
    size_t count = n / STRIDE, bytes = n + 3 * PAD, offset = PAD + start - jobs[id].offset;
    uint8_t *first = buffer(bytes), *second = buffer(bytes);
    uint8_t *want = buffer(bytes), *original = buffer(bytes);
    size_t *values = buffer(count * sizeof(size_t));
    uint64_t state = seed;
    for (size_t i = 0; i < bytes; ++i) {
        want[i] = first[i] = (uint8_t)next(&state);
        original[i] = second[i] = (uint8_t)next(&state);
    }
    for (size_t k = 0; k < count; ++k) values[k] = next(&state);
    inputs test = {first + offset, second + offset, values, n};
    inputs golden = {want + offset, original + offset, values, n};
    size_t expected = 0;
    for (size_t i = 0; i < n; i += STRIDE) expected += reference(id, &golden, i);
    require(execute(id, &test, 1) == expected, "wrong result");
    require(!memcmp(first, want, bytes) && !memcmp(second, original, bytes), "wrong bytes or guard");
    uint64_t cpu, wall;
    size_t passes = 1;
    for (;;) {
        uint64_t begin = now(CLOCK_MONOTONIC);
        uint64_t t = now(CLOCK_PROCESS_CPUTIME_ID);
        size_t sum = execute(id, &test, passes);
        cpu = now(CLOCK_PROCESS_CPUTIME_ID) - t;
        wall = now(CLOCK_MONOTONIC) - begin;
        require(sum == expected * passes, "wrong timed result");
        if (cpu >= target) break;
        require(passes < (1u << 28), "timing failed");
        passes *= 2;
    }
    require(!memcmp(first, want, bytes) && !memcmp(second, original, bytes), "timed bytes differ");
    uint64_t hash = expected;
    for (size_t i = 0; i < bytes; ++i) hash = (hash ^ first[i]) * UINT64_C(1099511628211);
    struct rusage usage;
    require(!getrusage(RUSAGE_SELF, &usage), "rusage failed");
    printf("{\"name\":\"%s\",\"buffer\":%zu,\"start\":%zu,\"seed\":%" PRIu64
           ",\"width\":%zu,\"passes\":%zu,\"calls\":%zu,\"wall_ns\":%" PRIu64
           ",\"cpu_ns\":%" PRIu64 ",\"rss_bytes\":%ld,\"check\":\"%016" PRIx64 "\"}\n",
           jobs[id].name, n, start, seed, jobs[id].width, passes, passes * count,
           wall, cpu, usage.ru_maxrss, hash);
    free(first);
    free(second);
    free(want);
    free(original);
    free(values);
    return 0;
}
