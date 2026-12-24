#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct {
    uint64_t n, problem;
} Two;

Two tls_identity(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);

static uint8_t *guarded(size_t n) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE), room = (n / page + 1) * page;
    uint8_t *at = mmap(0, room + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (at == MAP_FAILED || mprotect(at + room, page, PROT_NONE)) exit(2);
    return at + room - n;
}

int main(void) {
    static uint8_t keys[65536], certs[65536];
    uint32_t sizes[3];
    while (fread(sizes, 4, 3, stdin) == 3) {
        uint8_t *key = guarded(65536), *cert = guarded(65536), *out = guarded(sizes[2]);
        if (sizes[0] > 65536 || sizes[1] > 65536) return 2;
        if (fread(keys, 1, sizes[0], stdin) != sizes[0]) return 2;
        if (fread(certs, 1, sizes[1], stdin) != sizes[1]) return 2;
        key += 65536 - sizes[0];
        cert += 65536 - sizes[1];
        memcpy(key, keys, sizes[0]);
        memcpy(cert, certs, sizes[1]);
        Two got = tls_identity(out, sizes[2], key, sizes[0], cert, sizes[1]);
        printf("%llu ", (unsigned long long)got.problem);
        for (uint64_t i = 0; i < got.n; i++) printf("%02x", out[i]);
        printf("\n");
        fflush(stdout);
        size_t page = (size_t)sysconf(_SC_PAGESIZE);
        for (int i = 0; i < 3; i++) {
            uint8_t *at = i == 0 ? key : i == 1 ? cert : out;
            size_t n = i < 2 ? sizes[i] : sizes[2];
            uint8_t *from = (uint8_t *)((uintptr_t)(at + n) - (i < 2 ? 65536 / page + 1 : n / page + 1) * page);
            munmap(from, (size_t)(at + n - from) + page);
        }
    }
    return 0;
}
