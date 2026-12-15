#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "access.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>
#include <errno.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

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

size_t capacity(size_t n, size_t layout);
size_t traffic(size_t id, size_t n, size_t layout);

enum { RUNS = 16 };

typedef struct {
    uint64_t wall, cpu, rss, hash;
} sample;

extern char **environ;

static sample collect(char **argv, size_t passes) {
    char count[32];
    snprintf(count, sizeof count, "%zu", passes);
    char *args[] = {argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], count, NULL};
    int fd[2];
    require(!pipe(fd), "pipe failure");
    posix_spawn_file_actions_t actions;
    require(!posix_spawn_file_actions_init(&actions)
            && !posix_spawn_file_actions_addclose(&actions, fd[0])
            && !posix_spawn_file_actions_adddup2(&actions, fd[1], STDOUT_FILENO)
            && !posix_spawn_file_actions_addclose(&actions, fd[1]), "output setup failed");
    pid_t pid;
    int status = posix_spawn(&pid, argv[0], &actions, NULL, args, environ);
    posix_spawn_file_actions_destroy(&actions);
    close(fd[1]);
    require(!status, "independent timing process failed to start");
    sample record;
    FILE *stream = fdopen(fd[0], "rb");
    require(stream != NULL, "could not read measurement");
    int complete = fread(&record, sizeof record, 1, stream) == 1 && fgetc(stream) == EOF && !ferror(stream);
    fclose(stream);
    pid_t waited;
    do {
        waited = waitpid(pid, &status, 0);
    } while (waited < 0 && errno == EINTR);
    require(waited == pid && WIFEXITED(status) && !WEXITSTATUS(status) && complete, "invalid independent measurement");
    return record;
}

int main(int argc, char **argv) {
    require(argc == 6 || argc == 7, "expected operation, bytes, start, seed, target ms");
    size_t id = 0;
    while (id < job_count && strcmp(argv[1], jobs[id].name)) ++id;
    require(id < job_count, "unknown operation");
    size_t n = number(argv[2]), start = number(argv[3]);
    uint64_t seed = number(argv[4]), target = number(argv[5]);
    require(n && n <= (1u << 20) && start <= 3, "invalid layout");
    require(target >= 1 && target <= 1000, "invalid target");
    target *= 1000000u;
    size_t width = jobs[id].width, bytes = capacity(n, start) * (width ? width : 1) + 2 * PAD;
    uint8_t *first = buffer(bytes), *second = buffer(bytes);
    uint8_t *want = buffer(bytes), *original = buffer(bytes);
    uint64_t state = seed;
    for (size_t i = 0; i < bytes; ++i) {
        want[i] = first[i] = (uint8_t)next(&state);
        original[i] = second[i] = (uint8_t)next(&state);
    }
    size_t values[] = {next(&state), start};
    inputs test = {first + PAD, second + PAD, values, n};
    inputs golden = {want + PAD, original + PAD, values, n};
    size_t expected = reference(id, &golden, start);
    require(execute(id, &test, 1) == expected, "wrong result");
    require(!memcmp(first, want, bytes) && !memcmp(second, original, bytes), "wrong bytes or guard");
    reference(id, &golden, start);
    size_t passes = argc == 7 ? number(argv[6]) : 1;
    require(passes > 0 && passes <= (1u << 28) && (passes & (passes - 1)) == 0, "invalid timing count");
    if (argc == 7) {
        size_t warmup = passes - passes / 2;
        require(execute(id, &test, warmup) == expected * warmup, "wrong warmup result");
    }
    sample measured;
    for (;;) {
        uint64_t begin = now(CLOCK_MONOTONIC);
        uint64_t t = now(CLOCK_PROCESS_CPUTIME_ID);
        size_t sum = execute(id, &test, passes);
        measured.cpu = now(CLOCK_PROCESS_CPUTIME_ID) - t;
        measured.wall = now(CLOCK_MONOTONIC) - begin;
        require(sum == expected * passes, "wrong timed result");
        if (argc == 7 || measured.cpu >= target) break;
        require(passes < (1u << 28), "timing failed");
        passes *= 2;
    }
    require(!memcmp(first, want, bytes) && !memcmp(second, original, bytes), "timed bytes differ");
    measured.hash = expected;
    for (size_t i = 0; i < bytes; ++i) measured.hash = (measured.hash ^ first[i]) * UINT64_C(1099511628211);
    struct rusage usage;
    require(!getrusage(RUSAGE_SELF, &usage), "rusage failed");
    measured.rss = (uint64_t)usage.ru_maxrss;
    free(first);
    free(second);
    free(want);
    free(original);
    if (argc == 7) {
        require(fwrite(&measured, sizeof measured, 1, stdout) == 1 && !fflush(stdout), "record write failed");
        return 0;
    }
    sample runs[RUNS];
    uint64_t wall = 0, cpu = 0, rss = 0;
    for (size_t j = 0; j < RUNS; ++j) {
        runs[j] = collect(argv, passes);
        require(runs[j].hash == measured.hash && runs[j].wall && runs[j].cpu && runs[j].rss, "inconsistent timing output");
        wall += runs[j].wall;
        cpu += runs[j].cpu;
        if (runs[j].rss > rss) rss = runs[j].rss;
    }
    printf("{\"name\":\"%s\",\"buffer\":%zu,\"start\":%zu,\"seed\":%" PRIu64
           ",\"width\":%zu,\"calibrated\":%zu,\"passes\":%zu,\"calls\":%zu,\"wall_ns\":%" PRIu64
           ",\"cpu_ns\":%" PRIu64 ",\"rss_bytes\":%" PRIu64 ",\"check\":\"%016" PRIx64 "\""
           ",\"calibration_ns\":%" PRIu64 ",\"runs\":[",
           jobs[id].name, n, start, seed, traffic(id, n, start), passes, passes * RUNS, passes * RUNS,
           wall, cpu, rss, measured.hash, measured.cpu);
    for (size_t j = 0; j < RUNS; ++j) {
        printf("%s[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",\"%016" PRIx64 "\"]",
               j ? "," : "", runs[j].wall, runs[j].cpu, runs[j].rss, runs[j].hash);
    }
    puts("]}");
    return 0;
}
