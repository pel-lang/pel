#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t value, status; } Result;
extern Result report(uint64_t);
extern uint64_t attempt(void);

static _Alignas(16) unsigned char pool[4][32];
static size_t count, live, deny, sizes[4], valid;

static void *request(void *old, size_t bytes) {
    if (old || count >= 4 || bytes > sizeof pool[0]) {
        valid = 0;
        return NULL;
    }
    sizes[count++] = bytes;
    if (deny == count) return NULL;
    return pool[live++];
}

static void release(void *p) {
    if (!live || pool[live - 1] != p) valid = 0;
    else live--;
}

#ifdef HOOKED
int64_t pel_read(int fd, void *p, size_t n) { (void)fd; (void)p; (void)n; abort(); }
int64_t pel_write(int fd, const void *p, size_t n) { (void)fd; (void)p; (void)n; abort(); }
void *pel_realloc(void *p, size_t n) { return request(p, n); }
void pel_free(void *p) { release(p); }
#else
void *realloc(void *p, size_t n) { return request(p, n); }
void *malloc(size_t n) { return request(NULL, n); }
void *calloc(size_t m, size_t n) {
    void *p = request(NULL, m * n);
    if (p) memset(p, 0, m * n);
    return p;
}
void free(void *p) { release(p); }
#endif

int main(void) {
    static const size_t expected[] = {24, 17, 18};
    for (deny = 0; deny <= 1; ++deny) {
        valid = 1;
        count = 0;
        uint64_t status = attempt();
        if (status != (deny ? 12 : 0) || count != 1 || sizes[0] != 8 || live || !valid) {
            fprintf(stderr, "unused owner, fault %zu, requests %zu, status %llu\n", deny, count, (unsigned long long)status);
            return 1;
        }
    }
    for (size_t kind = 0; kind < 3; kind++) {
        for (deny = 0; deny <= 3; ++deny) {
            count = 0;
            valid = 1;
            Result result = report(kind);
            uint64_t status = deny ? 12 : kind ? kind + 40 : 0;
            if (result.status != status || result.value != (status ? 0 : 32) || live || !valid) return 2;
            if (count != (deny ? deny : 3) || memcmp(sizes, expected, sizeof(size_t) * count)) return 3;
        }
    }
    puts("allocation events and status preserved");
    return 0;
}
