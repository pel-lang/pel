#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern size_t frames(const uint8_t *, size_t);
extern size_t decimal(const uint8_t *, size_t);
extern size_t count(const uint8_t *, size_t, size_t);
extern size_t words(const uint8_t *, size_t);

extern uint8_t same_key(const uint8_t *, size_t, const uint8_t *, size_t);
extern size_t read_value(uint8_t *, size_t, const uint8_t *, size_t);
extern uint8_t equal(const uint8_t *, size_t, const uint8_t *, size_t);
extern size_t copy_value(uint8_t *, size_t, const uint8_t *, size_t);
extern size_t common(const uint8_t *, size_t, const uint8_t *, size_t);
extern uint8_t transfer(uint8_t *, size_t, size_t, const uint8_t *, size_t, size_t);

extern size_t copy_bytes(uint8_t *, size_t, const uint8_t *, size_t);
extern size_t fill(uint8_t *, size_t, uint8_t);
extern size_t replace(uint8_t *, size_t, uint8_t, uint8_t);

static void records(void) {
    uint8_t src[514], other[514], dst[258], wanted[258];
    for (size_t i = 0; i < sizeof src; ++i)
        src[i] = (uint8_t)(i * 7);
    for (size_t n = 0; n < 256; ++n) {
        src[1] = (uint8_t)n;
        for (size_t m = 0; m < 256; ++m) {
            src[2] = (uint8_t)m;
            memcpy(other, src, sizeof src);
            other[1] = (uint8_t)m;
            other[2] = 0;
            size_t size = 3 + n + m;
            if (same_key(src, size, other, m + 3) != (n == m))
                abort();
            if (!same_key(src, size, src, n + 3) || same_key(src, n + 2, src, size))
                abort();
            if (n && m == n) {
                other[2 + n] ^= 1;
                if (same_key(src, size, other, n + 3))
                    abort();
            }
            size_t lengths[] = {0, 1, 2, size - 1, size, size + 1, size};
            for (size_t k = 0; k < sizeof lengths / sizeof *lengths; ++k) {
                size_t cap = k == 6 ? n : 256;
                size_t count = lengths[k] == size && m <= cap ? m : 0;
                memset(dst, 39, sizeof dst);
                memset(wanted, 39, sizeof wanted);
                memcpy(wanted + 1, src + 3 + n, count);
                if (read_value(dst + 1, cap, src, lengths[k]) != count ||
                    memcmp(dst, wanted, sizeof dst))
                    abort();
            }
        }
    }
}

static void boundaries(void) {
    long page = sysconf(_SC_PAGESIZE);
    if (page < 512)
        abort();
    size_t span = (size_t)page;
    uint8_t *base = mmap(NULL, 5 * span, PROT_NONE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (base == MAP_FAILED)
        abort();
    uint8_t *src = base + 2 * span;
    uint8_t *dst = base + 4 * span;
    if (mprotect(src - span, span, PROT_READ | PROT_WRITE) ||
        mprotect(dst - span, span, PROT_READ | PROT_WRITE))
        abort();
    for (size_t i = 1; i <= span; ++i)
        *(src - i) = (uint8_t)(17 * i + 3);
    if (mprotect(src - span, span, PROT_READ))
        abort();
    for (size_t n = 0; n <= 129; ++n) {
        for (size_t gap = 0; gap < 32; ++gap) {
            const uint8_t *s = src - n - (gap < 16 ? 0 : gap - 16);
            uint8_t *d = dst - n - (gap < 16 ? gap : 0);
            memset(dst - 160, 0x5a, 160);
            if (copy_bytes(d, n, s, n) != n)
                abort();
            for (uint8_t *p = dst - 160; p != dst; ++p) {
                if (*p != (p >= d && p < d + n ? s[p - d] : 0x5a))
                    abort();
            }
        }
    }
    if (munmap(base, 5 * span))
        abort();
}

static void updates(void) {
    uint8_t src[257], dst[sizeof src + 2], expected[sizeof dst];
    for (size_t i = 0; i < sizeof src; ++i)
        src[i] = (uint8_t)i;
    for (size_t n = 0; n <= sizeof src; ++n) {
        for (size_t cap = 0; cap <= sizeof src; ++cap) {
            memset(dst, 91, sizeof dst);
            memset(expected, 91, sizeof expected);
            size_t need = n <= 255 && n <= cap ? n : 0;
            memcpy(expected + 1, src, need);
            if (copy_value(dst + 1, cap, src, n) != need || memcmp(dst, expected, sizeof dst))
                abort();
        }
        memset(dst, 91, sizeof dst);
        memcpy(expected, dst, sizeof dst);
        if (fill(dst + 1, n, 255) != n)
            abort();
        memset(expected + 1, 255, n);
        if (memcmp(dst, expected, sizeof dst))
            abort();
        if (copy_bytes(dst + 1, sizeof src, src, n) != n)
            abort();
        memcpy(expected + 1, src, n);
        if (memcmp(dst, expected, sizeof dst))
            abort();
        for (size_t i = 0; i < 4; ++i) {
            uint8_t from = (uint8_t)(i * 85), to = (uint8_t)(i * 42);
            size_t count = 0;
            for (size_t j = 1; j <= n; ++j) {
                if (expected[j] == from) {
                    expected[j] = to;
                    ++count;
                }
            }
            if (replace(dst + 1, n, from, to) != count)
                abort();
            if (memcmp(dst, expected, sizeof dst))
                abort();
        }
    }
}

static void compare(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    size_t end = 0;
    while (end < n && end < m && a[end] == b[end])
        ++end;
    if (equal(a, n, b, m) != (n == m && end == n))
        abort();
    if (common(a, n, b, m) != end)
        abort();
}

static void ranges(void) {
    uint8_t input[] = {0, 255, 0, 255, 0, 1, 4, 0, 1, 4, 1, 4};
    for (size_t a = 0; a <= sizeof input; ++a)
        for (size_t b = a; b <= sizeof input; ++b)
            for (size_t c = 0; c <= sizeof input; ++c)
                for (size_t d = c; d <= sizeof input; ++d)
                    compare(input + a, b - a, input + c, d - c);
    for (size_t mid = 1; mid < sizeof input; ++mid) {
        for (size_t i = 0; i < mid; ++i) {
            for (size_t j = mid; j < sizeof input; ++j) {
                uint8_t bytes[sizeof input];
                memcpy(bytes, input, sizeof bytes);
                if (transfer(bytes, mid, i, bytes + mid, sizeof bytes - mid, j - mid) != input[i])
                    abort();
                for (size_t k = 0; k < sizeof input; ++k)
                    if (bytes[k] != input[k == i ? j : k])
                        abort();
            }
        }
    }
}

static void check(const uint8_t *s, size_t n) {
    compare(s, n, (const uint8_t *)"theorem ", 8);
    compare(s, n, (const uint8_t *)"lemma ", 6);
    size_t command = 0;
    while (command < n && s[command] != ' ')
        ++command;
    compare((const uint8_t *)"REFL", 4, s, command);
    compare((const uint8_t *)"DEF", 3, s, command);
    compare((const uint8_t *)"COMB", 4, s, command);
    size_t fields = 0, spaces = 0;
    for (size_t i = 0; i < n; ++i) {
        if (s[i] == ' ')
            ++spaces;
        if (s[i] == ' ' || s[i] == '\t')
            continue;
        if (i > 0 && s[i - 1] != ' ' && s[i - 1] != '\t')
            continue;
        ++fields;
        size_t end = i;
        while (end < n && s[end] >= '0' && s[end] <= '9')
            ++end;
        if (decimal(s + i, n - i) != end - i)
            abort();
    }
    if (words(s, n) != fields || count(s, n, ' ') != spaces)
        abort();
}

static void traces(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f)
        abort();
    char *line = NULL;
    size_t cap = 0, lines = 0;
    ssize_t n;
    while ((n = getline(&line, &cap, f)) > 0) {
        check((const uint8_t *)line, (size_t)n);
        ++lines;
    }
    free(line);
    if (!lines || ferror(f) || fclose(f))
        abort();
}

int main(int argc, char **argv) {
    ranges();
    boundaries();
    updates();
    records();
    uint8_t buffer[132] = {0};
    for (size_t a = 0; a <= 65; ++a) {
        for (size_t b = 0; b <= 65; ++b) {
            buffer[0] = (uint8_t)a;
            buffer[a + 1] = (uint8_t)b;
            for (size_t n = 0; n <= a + b + 2; ++n) {
                size_t end = 0;
                if (a && a <= 64 && n > a) {
                    end = a + 1;
                    if (b && b <= 64 && n > a + b + 1)
                        end += b + 1;
                }
                if (frames(buffer, n) != end)
                    abort();
            }
        }
    }
    for (int i = 1; i < argc; ++i)
        traces(argv[i]);
    return 0;
}
