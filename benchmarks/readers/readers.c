#define _DARWIN_C_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef size_t Reader(const uint8_t *, size_t, size_t, size_t);
#define DECL(lang)                                                                                \
    extern Reader lang##_lookup, lang##_prefix, lang##_command, lang##_header, lang##_find_from,  \
        lang##_line_end, lang##_record_size, lang##_find_block, lang##_journal,                   \
        lang##_next_line, lang##_field_end, lang##_parse_index, lang##_read_be32,                 \
        lang##_field_index, lang##_read_size, lang##_operand
DECL(c);
DECL(rust);
DECL(pel);
extern Reader pel_derived;

typedef size_t Pair(uint8_t *, size_t, const uint8_t *, size_t);
extern Pair c_common, rust_common, pel_common;
extern Pair c_copy_bytes, rust_copy_bytes, pel_copy_bytes;
extern Pair c_copy_value, rust_copy_value, pel_copy_value;
extern Pair c_try_encode, rust_try_encode, pel_try_encode;
typedef uint8_t Equal(const uint8_t *, size_t, const uint8_t *, size_t);
extern Equal c_equal, rust_equal, pel_equal;
typedef uint8_t Field(const uint8_t *, size_t, const uint8_t *, size_t, size_t);
extern Field c_field_is, rust_field_is, pel_field_is;
enum {
    LOOKUP, PREFIX, COMMAND, HEADER, SHORT, LONG, LINES, RECORD, BLOCK, JOURNAL,
    DERIVED, NEWLINE, FIELD, INDEX, BIGEND, FIRST, WINDOW, OPERAND, KEYS, VALUES, BULK, MATCH, GUARDED, ENCODE,
    ENCODE_LARGE, TOKEN, TOKEN_LARGE, COUNT
};
enum { BATCH = 256, SIZE = 4096 };
#define ROW(lang, derived)                                                                        \
    {lang##_lookup,    lang##_prefix,    lang##_command, lang##_header,                           \
     lang##_find_from, lang##_find_from, lang##_line_end, lang##_record_size, lang##_find_block,  \
     lang##_journal, derived, lang##_next_line, lang##_field_end, lang##_parse_index,           \
     lang##_read_be32, lang##_field_index, lang##_read_size, lang##_operand}
static Reader *const functions[][KEYS] = {
    ROW(c, c_journal), ROW(rust, rust_journal), ROW(pel, pel_derived)};
static Pair *const compare[] = {c_common, rust_common, pel_common};
static Pair *const copy[] = {c_copy_bytes, rust_copy_bytes, pel_copy_bytes};
static Pair *const guarded[] = {c_copy_value, rust_copy_value, pel_copy_value};
static Pair *const encode[] = {c_try_encode, rust_try_encode, pel_try_encode};
static Field *const token[] = {c_field_is, rust_field_is, pel_field_is};
static Equal *const match[] = {c_equal, rust_equal, pel_equal};
static const char *names[] = {"lookup", "prefix", "command", "header", "short",
                              "long", "lines", "record", "block", "journal", "derived", "newline",
                              "field", "index", "bigend", "first", "window", "operand", "keys", "values", "bulk", "match",
                              "guarded", "encode", "encode_large", "token", "token_large"};
static uint8_t other[BATCH][SIZE];
static uint8_t data[BATCH][SIZE];
struct input {
    size_t len, a, b;
};
static struct input args[BATCH];
static uint32_t seed;
static uint32_t pick(void) {
    seed = seed * 1664525u + 1013904223u;
    return seed >> 8;
}

static uint64_t inputs(unsigned which) {
    static const uint32_t seeds[] = {809, 810, 811, 812, 813, 814, 815, 821, 822,
                                     823, 823, 824, 825, 826, 827, 832, 833, 834, 816, 817, 818, 819, 820, 828, 829, 830, 831};
    _Static_assert(sizeof seeds / sizeof *seeds == COUNT, "missing seed");
    seed = seeds[which];
    uint64_t total = 0;
    for (unsigned k = 0; k < BATCH; ++k) {
        uint8_t *p = data[k];
        for (size_t j = 0; j < SIZE; ++j)
            p[j] = pick() & 255;
        size_t n = SIZE, a = 0, b = 0;
        switch (which) {
        case LOOKUP:
            a = pick() % n;
            break;
        case PREFIX:
        case COMMAND:
            p[0] = pick() % (which == PREFIX ? 2 : 3);
            if (p[0] != 1)
                p[2] = 0;
            n = 3 + p[1] + p[2];
            switch (k % 8) {
            case 0:
                n = pick() % 3;
                break;
            case 1:
                p[0] = 254;
                break;
            case 2:
                --n;
                break;
            }
            break;
        case HEADER:
            memcpy(p, "pel-hol-3\n", 10);
            if (k % 8 == 0)
                n = pick() % 10;
            if (k % 3 == 0)
                p[pick() % 10] = 255;
            break;
        case RECORD: {
            n = pick() % (SIZE + 1);
            a = pick() % 32;
            if (k % 4 == 1 && n >= a + 4)
                a = n - pick() % 4;
            if (n >= a + 4) {
                uint32_t length = pick() % (uint32_t)(n - a - 3);
                if (k % 4 == 2)
                    length = (uint32_t)(n - a - 3);
                if (k % 8 == 7)
                    length = UINT32_MAX;
                for (unsigned j = 0; j < 4; ++j)
                    p[a + j] = (uint8_t)(length >> (8 * j));
            }
            break;
        }
        case BLOCK:
            n = pick() % (SIZE + 1);
            a = pick() % 32;
            for (size_t j = 7; j <= n; j += 83)
                memcpy(p + j - 7, "\nbegin ", 7);
            if (k % 2 && n >= a + 7)
                memcpy(p + a + pick() % (n - a - 6), "\nbegin\n", 7);
            break;
        case JOURNAL:
        case DERIVED: {
            size_t at = 0;
            n = 512 + pick() % (SIZE - 511);
            while (at + 8 <= n) {
                if (pick() % 4 == 0) {
                    memcpy(p + at, "DONE", 4);
                    at += 4;
                } else {
                    uint32_t len = pick() % 65;
                    memcpy(p + at, "DATA", 4);
                    memcpy(p + at + 4, &len, 4);
                    at += 8 + len;
                }
            }
            if (k % 4 == 1)
                n = pick() % n;
            if (k % 4 == 2)
                p[pick() % n] ^= 1;
            break;
        }
        case SHORT:
            n = pick() % 65;
            b = pick() % (n + 3);
            a = (k % 2 && b < n) ? p[b + pick() % (n - b)] : pick() % 257;
            break;
        case LONG:
            n = 512 + pick() % (SIZE - 512);
            a = pick() & 255;
            b = pick() % 18;
            for (size_t j = b; j < n; ++j)
                if (p[j] == a)
                    p[j] ^= 1;
            if (k % 2)
                p[b + pick() % (n - b)] = (uint8_t)a;
            break;
        case ENCODE:
        case ENCODE_LARGE: {
            n = which == ENCODE ? k : 512 + pick() % (SIZE - 515);
            a = n + 4;
            if (k % 8 == 1)
                a = pick() % a;
            else if (k % 8 == 2)
                a += pick() % (SIZE - a + 1);
            size_t expected = a >= n + 4 ? n + 4 : 0;
            uint8_t *q = other[k];
            for (size_t i = 0; i < 3; ++i) {
                memset(q, 0xA5, SIZE);
                if (encode[i](q, a, p, n) != expected)
                    exit(2);
                if (expected && (q[0] != (uint8_t)n || q[1] != (n >> 8) || q[2] || q[3] ||
                                 memcmp(q + 4, p, n)))
                    exit(2);
                for (size_t j = expected; j < SIZE; ++j)
                    if (q[j] != 0xA5)
                        exit(2);
            }
            total += expected;
            args[k] = (struct input){n, a, 0};
            continue;
        }
        case TOKEN:
        case TOKEN_LARGE: {
            n = which == TOKEN ? pick() % 96 : 512 + pick() % (SIZE - 511);
            b = k % 17 ? pick() % 256 : SIZE_MAX;
            for (size_t j = 0; j < n; ++j)
                if (p[j] == b)
                    p[j] ^= 1;
            size_t stop = n;
            if (b < 256 && n && k % 3) {
                stop = pick() % n;
                p[stop] = (uint8_t)b;
                if (stop + 1 < n)
                    p[n - 1] = (uint8_t)b;
            }
            uint8_t *q = other[k];
            memcpy(q, p, n);
            a = k % 4 == 1 && stop ? stop - 1 : stop;
            if (k % 4 == 2 && a)
                q[pick() % a] ^= 1;
            int expected = a == stop && !memcmp(p, q, a);
            for (unsigned i = 0; i < 3; ++i)
                if (token[i](p, n, q, a, b) != expected)
                    exit(2);
            args[k] = (struct input){n, a, b};
            total += stop + (stop < n);
            continue;
        }
        case KEYS:
        case MATCH:
        case GUARDED:
        case VALUES:
        case BULK: {
            n = which == BULK ? 512 + pick() % (SIZE - 511) : pick() % 256;
            uint8_t *q = other[k];
            memset(q, 0xA5, SIZE);
            if (which == KEYS || which == MATCH) {
                a = k % 3 == 2 ? pick() % 256 : n;
                memcpy(q, p, n);
                size_t end = n < a ? n : a;
                if (k % 3 == 1 && end)
                    q[pick() % end] ^= 1;
                size_t equal = 0;
                while (equal < end && p[equal] == q[equal])
                    ++equal;
                for (size_t i = 0; i < 3; ++i) {
                    if (compare[i](p, n, q, a) != equal ||
                        match[i](p, n, q, a) != (n == a && equal == n))
                        exit(2);
                }
                total += which == MATCH ? 1 : equal + (equal < end);
            } else {
                if (which == GUARDED && k % 4 == 0)
                    n += 256;
                a = n + pick() % (SIZE - n + 1);
                if (which == GUARDED && k % 4 == 1 && n)
                    a = pick() % n;
                size_t expected = which == GUARDED && (n > 255 || n > a) ? 0 : n;
                for (size_t i = 0; i < 3; ++i) {
                    Pair *write = which == GUARDED ? guarded[i] : copy[i];
                    memset(q, 0xA5, SIZE);
                    if (write(q, a, p, n) != expected || memcmp(q, p, expected))
                        exit(2);
                    for (size_t j = expected; j < SIZE; ++j)
                        if (q[j] != 0xA5)
                            exit(2);
                }
                total += expected;
            }
            args[k] = (struct input){n, a, 0};
            continue;
        }
        case NEWLINE:
            n = pick() % 513;
            a = pick() % (n + 2);
            if (k % 2 && a < n)
                p[a + pick() % (n - a)] = '\n';
            break;
        case FIELD:
            n = pick() % 513;
            a = pick() % (n + 1);
            b = a + pick() % (n - a + 1);
            if (k % 2 && a < b)
                p[a + pick() % (b - a)] = ' ';
            if (b < n)
                p[b] = ' ';
            break;
        case INDEX:
            n = 1 + pick() % 8;
            if (k % 8 == 0)
                n = pick() % 23;
            for (size_t j = 0; j < n; ++j)
                p[j] = '0' + pick() % 10;
            if (k % 16 == 1)
                p[pick() % n] = 'x';
            if (k % 32 == 2) {
                n = 19;
                memcpy(p, "9223372036854775807", n);
                p[n - 1] += (k / 32) % 2;
            }
            break;
        case BIGEND:
            n = k % 4 == 0 ? pick() % 9 : 4;
            if (n > 4 && k % 8 == 0)
                memset(p, 0, n - 4);
            break;
        case FIRST:
            n = 24 + pick() % 73;
            a = ' ';
            for (size_t j = 0; j < n; ++j)
                p[j] = '0' + pick() % 10;
            b = k % 16 == 0 ? pick() % 24 : 1 + pick() % 8;
            p[b] = ' ';
            if (k % 16 == 1)
                p[pick() % b] = 'x';
            if (k % 32 == 2) {
                memcpy(p, "9223372036854775807 ", 20);
                p[18] += (k / 32) % 2;
                b = 19;
            }
            break;
        case OPERAND: {
            a = 5 + pick() % 28;
            size_t digits = 1 + pick() % 8;
            memset(p, 'c', a);
            p[4] = ' ';
            p[a - 1] = ' ';
            for (size_t j = 0; j < digits; ++j)
                p[a + j] = '0' + pick() % 10;
            n = a + digits;
            if (k % 2) {
                memcpy(p + n, " 128 9", 6);
                n += 6;
            }
            if (k % 16 == 1)
                p[a + pick() % digits] = 'x';
            b = digits;
            break;
        }
        case WINDOW:
            n = 4 + pick() % (SIZE - 3);
            a = pick() % (n - 3);
            break;
        case LINES:
            n = 1 + pick() % 512;
            a = pick() % 12;
            if (k % 2 && a < n)
                p[a + pick() % (n - a)] = k % 4 == 1 ? 10 : 13;
            break;
        }
        args[k] = (struct input){n, a, b};
        size_t expected = functions[0][which](p, n, a, b);
        for (size_t i = 1; i < 3; ++i) {
            if (functions[i][which](p, n, a, b) != expected) {
                fprintf(stderr, "reader %zu, case %s, sample %d\n", i, names[which], k);
                exit(2);
            }
        }
        if (which == JOURNAL || which == DERIVED) {
            total += expected;
        } else if (which == NEWLINE) {
            if (a < n)
                total += (expected ? expected : n) - a;
        } else if (which == FIELD) {
            total += expected - a + (expected < b);
        } else if (which == INDEX || which == BIGEND) {
            total += n;
        } else if (which == FIRST || which == OPERAND) {
            total += b + 1;
        } else if (which >= SHORT && which != RECORD && which != WINDOW) {
            size_t start = (which == LINES || which == BLOCK) ? a : b;
            if (start < n)
                total += expected - start + (expected < n);
        } else
            total++;
    }
    return total;
}

static uint64_t ns(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t))
        exit(3);
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

__attribute__((noinline)) static uint64_t run(Reader *reader, size_t count) {
    size_t sum = 0;
    for (size_t i = 0; i < count; ++i) {
        for (size_t k = 0; k < BATCH; ++k) {
            sum += reader(data[k], args[k].len, args[k].a, args[k].b);
        }
    }
    return sum;
}

__attribute__((noinline)) static uint64_t pairs(Pair *fn, size_t count, int keys) {
    size_t sum = 0;
    for (size_t i = 0; i < count; ++i) {
        if (keys) {
            for (size_t k = 0; k < BATCH; ++k)
                sum += fn(data[k], args[k].len, other[k], args[k].a);
        } else {
            for (size_t k = 0; k < BATCH; ++k)
                sum += fn(other[k], args[k].a, data[k], args[k].len);
        }
    }
    return sum;
}

__attribute__((noinline)) static uint64_t matches(Equal *fn, size_t count) {
    size_t sum = 0;
    for (size_t i = 0; i < count; ++i)
        for (size_t k = 0; k < BATCH; ++k)
            sum += fn(data[k], args[k].len, other[k], args[k].a);
    return sum;
}

__attribute__((noinline)) static uint64_t tokens(Field *fn, size_t count) {
    size_t sum = 0;
    for (size_t i = 0; i < count; ++i)
        for (size_t k = 0; k < BATCH; ++k)
            sum += fn(data[k], args[k].len, other[k], args[k].a, args[k].b);
    return sum;
}

static uint64_t time_case(size_t who, unsigned which, size_t count) {
    if (which < KEYS)
        return run(functions[who][which], count);
    if (which == KEYS)
        return pairs(compare[who], count, 1);
    if (which == MATCH)
        return matches(match[who], count);
    if (which == TOKEN || which == TOKEN_LARGE)
        return tokens(token[who], count);
    if (which == ENCODE || which == ENCODE_LARGE)
        return pairs(encode[who], count, 0);
    return pairs(which == GUARDED ? guarded[who] : copy[who], count, 0);
}

int main(int argc, char **argv) {
    if (argc != 4)
        return 1;
    size_t who = strtoul(argv[1], NULL, 10), round = strtoul(argv[2], NULL, 10),
           factor = strtoul(argv[3], NULL, 10);
    if (who >= 3 || factor > 128)
        return 1;
    size_t loops[] = {1800, 800, 800, 900, 260, 9, 65, 900, 6, 9, 9, 85, 115, 240, 350, 200, 900, 200, 37, 28, 4, 40, 45, 28, 4, 34, 2};
    _Static_assert(sizeof loops / sizeof *loops == COUNT, "missing iteration count");
    _Static_assert(sizeof names / sizeof *names == COUNT, "missing case name");
    for (size_t i = 0; i < COUNT; ++i) {
        unsigned which = (round + i) % COUNT;
        uint64_t through = inputs(which);
        size_t n = factor * loops[which];
        volatile uint64_t warm = time_case(who, which, loops[which]);
        uint64_t cpu = ns(CLOCK_PROCESS_CPUTIME_ID);
        uint64_t first = ns(CLOCK_MONOTONIC);
        uint64_t sum = time_case(who, which, n);
        uint64_t elapsed = ns(CLOCK_MONOTONIC) - first;
        cpu = ns(CLOCK_PROCESS_CPUTIME_ID) - cpu;
        if (sum != warm * factor)
            return 4;
        printf("%s %zu %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", names[which], n * BATCH,
               n * through, elapsed, cpu, sum);
    }
    return 0;
}
