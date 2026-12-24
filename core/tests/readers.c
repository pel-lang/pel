#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint8_t header(const uint8_t *, size_t);
extern size_t find_block(const uint8_t *, size_t, size_t);
extern size_t begin(const uint8_t *, size_t, size_t);
extern size_t record_size(const uint8_t *, size_t, size_t);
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

static size_t block_start(const uint8_t *s, size_t n, size_t pos) {
    size_t i = pos;
    while (i < n && (n - i < 7 || memcmp(s + i, "\nbegin\n", 7)))
        ++i;
    size_t actual = find_block(s, n, pos);
    if (actual != (i >= n ? n : i))
        abort();
    if (actual < n && begin(s, n, actual + 1) != actual + 7)
        abort();
    return actual;
}

static void binary_bounds(uint8_t *end) {
    const uint8_t input[] = "pel-hol-4\nbegin\nta bool\n";
    for (size_t n = 0; n < sizeof input; ++n) {
        uint8_t *s = end - n;
        if (n)
            memcpy(s, input, n);
        for (size_t k = 0; k <= n; ++k) {
            for (size_t b = 0; b < 8; ++b) {
                if (k < n)
                    s[k] ^= (uint8_t)(1u << b);
                if (header(s, n) != (n >= 10 && !memcmp(s, input, 10)))
                    abort();
                for (size_t pos = 0; pos <= n; ++pos) {
                    block_start(s, n, pos);
                    size_t hit = n - pos >= 6 && !memcmp(s + pos, "begin\n", 6);
                    if (begin(s, n, pos) != (hit ? pos + 6 : 0))
                        abort();
                }
                block_start(s, n, SIZE_MAX);
                if (begin(s, n, SIZE_MAX) || record_size(s, n, SIZE_MAX))
                    abort();
                if (k < n)
                    s[k] ^= (uint8_t)(1u << b);
            }
        }
    }
    const uint32_t lengths[] = {0, 1, 2, 15, 64, 255, 65536, UINT32_MAX};
    for (size_t k = 0; k < sizeof lengths / sizeof lengths[0]; ++k) {
        uint64_t size = (uint64_t)lengths[k] + 4;
        for (size_t at = 0; at < 16; ++at) {
            for (size_t n = 0; n <= 300; ++n) {
                uint8_t *s = end - n;
                for (size_t i = 0; i < 4 && at + i < n; ++i)
                    s[at + i] = (uint8_t)(lengths[k] >> (8 * i));
                if (record_size(s, n, at) != (at + size <= n ? size : 0))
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
    binary_bounds(src);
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
        const uint8_t *record = (const uint8_t *)line;
        if (header(record, (size_t)n) != (lines == 0))
            abort();
        if (begin(record, (size_t)n, 0) != (n == 6 && !memcmp(line, "begin\n", 6) ? 6u : 0u))
            abort();
        check(record, (size_t)n);
        ++lines;
    }
    free(line);
    if (!lines || ferror(f))
        abort();
    long length = ftell(f);
    if (length < 16 || fseek(f, 0, SEEK_SET))
        abort();
    size_t size = (size_t)length;
    uint8_t *data = malloc(size);
    if (!data || fread(data, 1, size, f) != size || !header(data, size))
        abort();
    size_t start = block_start(data, size, 0);
    if (start != 9)
        abort();
    while (start < size)
        start = block_start(data, size, start + 1);
    free(data);
    if (fclose(f))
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
