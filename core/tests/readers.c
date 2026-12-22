#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern size_t frames(const uint8_t *, size_t);
extern size_t decimal(const uint8_t *, size_t);
extern size_t count(const uint8_t *, size_t, size_t);
extern size_t words(const uint8_t *, size_t);

extern size_t common(const uint8_t *, size_t, const uint8_t *, size_t);
extern uint8_t transfer(uint8_t *, size_t, size_t, const uint8_t *, size_t, size_t);

extern size_t copy_bytes(uint8_t *, size_t, const uint8_t *, size_t);
extern size_t fill(uint8_t *, size_t, uint8_t);
extern size_t replace(uint8_t *, size_t, uint8_t, uint8_t);

static void updates(void) {
    uint8_t src[257], dst[sizeof src + 2], expected[sizeof dst];
    for (size_t i = 0; i < sizeof src; ++i)
        src[i] = (uint8_t)i;
    for (size_t n = 0; n <= sizeof src; ++n) {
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
    updates();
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
