#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern size_t frames(const uint8_t *, size_t);
extern size_t decimal(const uint8_t *, size_t);
extern size_t count(const uint8_t *, size_t, size_t);
extern size_t words(const uint8_t *, size_t);

static void check(const uint8_t *s, size_t n) {
    size_t fields = 0, spaces = 0;
    for (size_t i = 0; i < n; ++i) {
        if (s[i] == ' ') ++spaces;
        if (s[i] == ' ' || s[i] == '\t') continue;
        if (i > 0 && s[i - 1] != ' ' && s[i - 1] != '\t') continue;
        ++fields;
        size_t end = i;
        while (end < n && s[end] >= '0' && s[end] <= '9') ++end;
        if (decimal(s + i, n - i) != end - i) abort();
    }
    if (words(s, n) != fields || count(s, n, ' ') != spaces) abort();
}

static void traces(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) abort();
    char *line = NULL;
    size_t cap = 0, lines = 0;
    ssize_t n;
    while ((n = getline(&line, &cap, f)) > 0) {
        check((const uint8_t *)line, (size_t)n);
        ++lines;
    }
    free(line);
    if (!lines || ferror(f) || fclose(f)) abort();
}

int main(int argc, char **argv) {
    uint8_t buffer[132] = {0};
    for (size_t a = 0; a <= 65; ++a) {
        for (size_t b = 0; b <= 65; ++b) {
            buffer[0] = (uint8_t)a;
            buffer[a + 1] = (uint8_t)b;
            for (size_t n = 0; n <= a + b + 2; ++n) {
                size_t end = 0;
                if (a && a <= 64 && n > a) {
                    end = a + 1;
                    if (b && b <= 64 && n > a + b + 1) end += b + 1;
                }
                if (frames(buffer, n) != end) abort();
            }
        }
    }
    for (int i = 1; i < argc; ++i) traces(argv[i]);
    return 0;
}
