#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct { uint64_t code, at; } Reply;
enum { OK, INVALID, FULL };
enum { SPACE = 1 << 20 };

static uint64_t seed;
static uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return n ? (seed * 0x9e3779b97f4a7c15u >> 20) % n : 0;
}

static uint8_t *edge(size_t size) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *p = mmap(0, size + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, size, PROT_READ | PROT_WRITE)) exit(2);
    return p + page;
}

static int zero;
static size_t begun, ended;

static int extra(const uint8_t *s, size_t n, size_t *i, size_t *sum) {
    for (;;) {
        if (*i == n) return 0;
        uint8_t b = s[(*i)++];
        *sum += b;
        if (b != 255) return 1;
    }
}

static Reply model(uint8_t *out, size_t room, size_t start, const uint8_t *s, size_t n) {
    size_t i = 0, o = start;
    zero = 0;
    begun = ended = 0;
    while (i < n) {
        size_t head = i, token = s[i++], run = token >> 4, size = (token & 15) + 4;
        if (run == 15 && !extra(s, n, &i, &run)) return (Reply){INVALID, head};
        if (run > n - i) return (Reply){INVALID, head};
        if (run > room - o) return (Reply){FULL, head};
        while (run--) out[o++] = s[i++];
        if (i == n) return (Reply){OK, o};
        if (n - i < 2) return (Reply){INVALID, head};
        size_t back = s[i] | s[i + 1] << 8;
        i += 2;
        zero = !back;
        if (!back || back > o) return (Reply){INVALID, head};
        if (size == 19 && !extra(s, n, &i, &size)) return (Reply){INVALID, head};
        if (size > room - o) return (Reply){FULL, head};
        begun = o;
        for (; size--; o++) out[o] = out[o - back];
        ended = o;
    }
    return (Reply){INVALID, n};
}

static size_t length(size_t most) {
    switch (draw(8)) {
    case 0: return draw(most);
    case 1: return draw(600);
    case 2: case 3: return draw(60);
    default: return draw(20);
    }
}

static size_t put(uint8_t *s, size_t i, size_t n) {
    for (; n >= 255; n -= 255) s[i++] = 255;
    s[i++] = (uint8_t)n;
    return i;
}

static inline size_t produce(uint8_t *s, size_t start, size_t steps, size_t most) {
    size_t i = 0, o = start;
    for (size_t k = 0; k <= steps; k++) {
        size_t run = length(most), size = length(most), token = i++;
        if (k < steps && o + run == 0) run = 1;
        s[token] = (uint8_t)((run < 15 ? run : 15) << 4);
        if (run >= 15) i = put(s, i, run - 15);
        for (size_t j = 0; j < run; j++) s[i++] = (uint8_t)draw(256);
        o += run;
        if (k == steps) break;
        size_t far = draw(2) ? 40 : 65535;
        if (far > o) far = o;
        size_t back = draw(16) ? 1 + draw(far) : far;
        s[i++] = (uint8_t)back;
        s[i++] = (uint8_t)(back >> 8);
        s[token] |= size < 15 ? size : 15;
        if (size >= 15) i = put(s, i, size - 15);
        o += size + 4;
    }
    return i;
}
