#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

uint64_t sha512(uint8_t *, uint64_t, const uint8_t *, uint64_t);
uint64_t hmac_sha256(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
uint64_t hkdf_expand(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
uint64_t ed25519_public(uint8_t *, uint64_t, const uint8_t *, uint64_t);
uint64_t ed25519_sign(uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);

static size_t room;
static uint8_t *areas[3];

static uint8_t *read_hex(int area, uint64_t *n) {
    static char line[1 << 17];
    if (scanf("%131071s", line) != 1) exit(2);
    *n = strlen(line) / 2;
    if (line[0] == '-') *n = 0;
    uint8_t *at = areas[area] + room - *n;
    for (uint64_t i = 0; i < *n; i++) {
        unsigned x;
        if (sscanf(line + 2 * i, "%2x", &x) != 1) exit(2);
        at[i] = (uint8_t)x;
    }
    return at;
}

int main(void) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    room = (65536 / page + 1) * page;
    for (int i = 0; i < 3; i++) {
        areas[i] = mmap(0, room + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if (areas[i] == MAP_FAILED || mprotect(areas[i] + room, page, PROT_NONE)) return 2;
    }
    char name[32];
    uint64_t size;
    while (scanf("%31s %llu", name, (unsigned long long *)&size) == 2) {
        uint64_t n, m, code = 99;
        uint8_t *a = read_hex(1, &n), *b = read_hex(2, &m), *out = areas[0] + room - size;
        if (size > room) return 2;
        memset(areas[0], 0xa5, room);
        if (!strcmp(name, "sha512")) code = sha512(out, size, a, n);
        if (!strcmp(name, "hmac_sha256")) code = hmac_sha256(out, size, a, n, b, m);
        if (!strcmp(name, "hkdf_expand")) code = hkdf_expand(out, size, a, n, b, m);
        if (!strcmp(name, "ed25519_public")) code = ed25519_public(out, size, a, n);
        if (!strcmp(name, "ed25519_sign")) code = ed25519_sign(out, size, a, n, b, m);
        for (uint8_t *p = areas[0]; p < out; p++)
            if (*p != 0xa5) return 3;
        printf("%llu ", (unsigned long long)code);
        for (uint64_t i = 0; i < size; i++) printf("%02x", out[i]);
        puts("");
    }
    return 0;
}
