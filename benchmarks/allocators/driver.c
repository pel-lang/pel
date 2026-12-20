#include "alloc.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

typedef struct { size_t key, bytes; } operation;
typedef struct { size_t p, bytes, id; } handle;
typedef struct {
    size_t count, keys, storage, capacity;
    operation *trace;
    handle *live;
    uint64_t *tags;
    uint8_t *data;
} arena;

static uint64_t now(clockid_t clock) {
    struct timespec stamp;
    if (clock_gettime(clock, &stamp)) abort();
    return (uint64_t)stamp.tv_sec * 1000000000 + (uint64_t)stamp.tv_nsec;
}

static uint64_t fold(uint64_t acc, uint64_t v) {
    return acc * UINT64_C(0x100000001b3) ^ v;
}

__attribute__((noinline)) uint64_t execute(arena *a) {
    uint64_t digest = 3;
    for (size_t step = 0; step < a->count; step++) {
        operation op = a->trace[step];
        handle *h = &a->live[op.key];
        size_t r;
        if (!op.bytes) {
            r = h->p && retire(a->tags, a->storage, h->p, h->bytes, h->id);
            if (r) *h = (handle){0};
        } else {
            if (h->p) {
                r = relocate(a->tags, a->storage, a->data, a->capacity, h->p, h->bytes, h->id, op.bytes);
            } else {
                r = acquire(a->tags, a->storage, op.bytes);
            }
            if (r) {
                size_t at = (r - 1) * unit_bytes + (unit_bytes == 1);
                if (h->p) {
                    size_t n = h->bytes < op.bytes ? h->bytes : op.bytes;
                    digest = fold(digest, a->data[at + n - 1]);
                }
                a->data[at + op.bytes - 1] = (uint8_t)(step + 1);
                *h = (handle){r, op.bytes, a->tags[0]};
            }
        }
        digest = fold(digest, r);
    }
    return digest;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    FILE *file = fopen(argv[1], "rb");
    size_t passes = strtoull(argv[2], NULL, 10), header[3];
    if (!file || !passes || fread(header, sizeof(header), 1, file) != 1) return 2;
    size_t n = header[0], keys = header[1], bytes = header[2];
    if (!n || n > 1000000 || !keys || keys > 65536 || !bytes || bytes > 16777216 || bytes % 64) return 3;
    arena a = {.count = n, .keys = keys, .storage = 1 + bytes / unit_bytes, .capacity = bytes + (unit_bytes == 1)};
    a.trace = malloc(n * sizeof(operation));
    a.live = calloc(keys, sizeof(handle));
    a.tags = malloc(a.storage * sizeof(uint64_t));
    if (!a.trace || !a.live || !a.tags || posix_memalign((void **)&a.data, 64, a.capacity)) return 4;
    if (fread(a.trace, sizeof(operation), n, file) != n || fgetc(file) != EOF) return 5;
    fclose(file);
    for (size_t i = 0; i < n; ++i) if (a.trace[i].key >= keys) return 6;
    memset(a.data, 0, a.capacity);
    memset(a.tags, 0, a.storage * sizeof(uint64_t));
    uint64_t check = execute(&a);
    for (size_t j = 0; j < a.storage; j++) check = fold(check, a.tags[j]);
    for (size_t j = 0; j < a.capacity; j++) check = fold(check, a.data[j]);
    uint64_t wall = now(CLOCK_MONOTONIC);
    uint64_t cpu = now(CLOCK_PROCESS_CPUTIME_ID);
    uint64_t total = 0;
    for (size_t pass = 0; pass < passes; pass++) {
        memset(a.live, 0, keys * sizeof(handle));
        memset(a.data, 0, a.capacity);
        memset(a.tags, 0, a.storage * sizeof(uint64_t));
        total += execute(&a);
    }
    cpu = now(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    wall = now(CLOCK_MONOTONIC) - wall;
    struct rusage rss;
    if (getrusage(RUSAGE_SELF, &rss)) return 7;
    printf("%" PRIu64 " %" PRIu64 " %ld %" PRIu64 " %" PRIu64 "\n", wall, cpu, rss.ru_maxrss, check, total);
    free(a.live);
    free(a.data);
    free(a.tags);
    free(a.trace);
    return 0;
}
