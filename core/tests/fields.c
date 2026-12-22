#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern size_t parse_index(const uint8_t *, size_t);
extern size_t read_be32(const uint8_t *, size_t);
extern size_t next_line(const uint8_t *, size_t, size_t);
extern size_t field_end(const uint8_t *, size_t, size_t, size_t);
extern size_t token_is(const uint8_t *, size_t, size_t, size_t, const uint8_t *, size_t);

static void require(int ok) {
    if (!ok)
        abort();
}

static size_t line(const uint8_t *s, size_t n, size_t start) {
    size_t i = start;
    while (i < n && s[i] != '\n')
        ++i;
    size_t stop = next_line(s, n, start);
    require(stop == (i < n ? i + 1 : 0));
    return stop;
}

static size_t field(const uint8_t *s, size_t n, size_t start, size_t limit) {
    size_t i = start;
    while (i < limit && s[i] != ' ')
        ++i;
    size_t stop = field_end(s, n, start, limit);
    require(stop == i);
    return stop;
}

static size_t same(const uint8_t *s, size_t n, size_t start, size_t end,
                   const uint8_t *key, size_t size) {
    size_t result = token_is(s, n, start, end, key, size);
    require(result == (size == end - start && !memcmp(s + start, key, size)));
    return result;
}

static void ranges(void) {
    static const uint8_t sample[] = " a\nb\0 \xff\nc \nlast";
    for (size_t n = 0; n <= sizeof sample; ++n) {
        line(sample, n, SIZE_MAX);
        line(sample, n, n + 1);
        for (size_t start = 0; start <= n; ++start) {
            line(sample, n, start);
            for (size_t end = start; end <= n; ++end) {
                field(sample, n, start, end);
                for (size_t at = 0; at + end - start <= n; ++at)
                    same(sample, n, start, end, sample + at, end - start);
            }
        }
    }
}

static void numbers(void) {
    uint8_t bytes[4096];
    uint16_t n;
    while (fread(&n, sizeof n, 1, stdin)) {
        require(n <= sizeof bytes && fread(bytes, 1, n, stdin) == n);
        uint64_t pair[] = {parse_index(bytes, n), read_be32(bytes, n)};
        require(fwrite(pair, sizeof *pair, 2, stdout) == 2);
    }
    require(!ferror(stdin));
}

static void trace(const char *file) {
    FILE *in = fopen(file, "rb");
    require(in && !fseek(in, 0, SEEK_END));
    long bytes = ftell(in);
    require(bytes > 0 && bytes < 1L << 28 && !fseek(in, 0, SEEK_SET));
    size_t n = (size_t)bytes;
    uint8_t *s = malloc(n);
    require(s && fread(s, 1, n, in) == n && !fclose(in));
    size_t lines = 0, words = 0, starts = 0, count = 0, sum = 0;
    for (size_t pos = 0; pos < n;) {
        size_t next = line(s, n, pos);
        require(next > pos);
        size_t end = next - 1;
        for (size_t at = pos; at < end;) {
            while (at < end && s[at] == ' ')
                ++at;
            if (at == end)
                break;
            size_t stop = field(s, n, at, end);
            if (!lines)
                require(same(s, n, at, stop, (const uint8_t *)"pel-hol-3", 9));
            if (at == pos)
                starts += same(s, n, at, stop, (const uint8_t *)"begin", 5);
            size_t index = parse_index(s + at, stop - at);
            if (index <= INT64_MAX) {
                ++count;
                sum += index;
            }
            ++words;
            at = stop;
        }
        ++lines;
        pos = next;
    }
    printf("%zu %zu %zu %zu %zu\n", lines, words, starts, count, sum);
    free(s);
}

int main(int argc, char **argv) {
    ranges();
    if (argc == 1)
        numbers();
    for (int i = 1; i < argc; ++i)
        trace(argv[i]);
    return 0;
}
