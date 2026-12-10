#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <libkern/OSCacheControl.h>

#define CAP 1048576

typedef uint64_t (*step)(uint8_t *, uint64_t, uint8_t *, uint64_t, uint8_t *, uint64_t);

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb");
    if (argc < 2 || !f) return 2;
    uint8_t *code = mmap(0, 1 << 16, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (code == MAP_FAILED) return 3;
    static uint8_t image[1 << 16];
    size_t n = fread(image, 1, 1 << 16, f);
    pthread_jit_write_protect_np(0);
    memcpy(code, image, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(code, n);
    uint8_t *in = calloc(3, CAP), *out = in + CAP, *state = out + CAP;
    uint32_t len;
    while (fread(&len, 4, 1, stdin) == 1 && len <= CAP && fread(in, 1, len, stdin) == len) {
        uint32_t r = (uint32_t)((step)code)(in, len, out, CAP, state, CAP);
        fwrite(&r, 4, 1, stdout);
        fwrite(out, 1, r, stdout);
        fflush(stdout);
    }
    return 0;
}
