#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "bench.h"
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

_Static_assert(sizeof(size_t) == 8, "requires 64-bit size_t");

enum job {
    FLOOR, MADD, SMAX, COPY,
    SUM_SIX, READ32, FIND_BYTE, COMMON_PREFIX, SUM_BYTES, UPPER, FILL, REVERSE,
    COUNT
};

static const char *names[] = {
    "floor", "madd", "smax", "copy",
    "sum_six", "read32", "find_byte", "common_prefix", "sum_bytes", "upper", "fill", "reverse",
};

enum { SAMPLES = 256, PAD = 64, MARK = 193 };
enum pattern { FULL, FIRST, MIDDLE, UNALIGNED, CHAIN };
static const char *patterns[] = {"full", "first", "middle", "unaligned", "chain"};

extern size_t bench_floor(size_t, size_t, size_t);

typedef struct {
    enum job kind;
    enum pattern pattern;
    size_t n, size, offset, width, bytes, calls, payload, expected, key;
    uint64_t seed;
    uint8_t *a, *b;
    size_t args[SAMPLES][6];
} trial;

static void require(bool ok, const char *reason) {
    if (!ok) {
        fprintf(stderr, "%s\n", reason);
        exit(1);
    }
}

static uint64_t noise(uint64_t value) {
    value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27)) * UINT64_C(0x94d049bb133111eb);
    return value ^ (value >> 31);
}

static uint64_t word(const trial *t, uint64_t index) {
    return noise(t->seed + UINT64_C(0x9e3779b97f4a7c15) * index);
}

static uint8_t source(const trial *t, size_t index) {
    uint8_t value = (uint8_t)(word(t, index / 8) >> (8 * (index % 8)));
    if (t->kind == FIND_BYTE) return index == t->key ? 255 : value & 127;
    return value;
}

static uint8_t *space(size_t size, size_t offset) {
    void *memory = NULL;
    size_t total = size + 2 * PAD + offset;
    require(!posix_memalign(&memory, PAD, total), "allocation failed");
    memset(memory, MARK, total);
    return (uint8_t *)memory + PAD + offset;
}

static void guard(uint8_t *buffer, const trial *t) {
    for (size_t i = 0; i < PAD; ++i) {
        require(buffer[-1 - (ptrdiff_t)i] == MARK && buffer[t->size + i] == MARK, "guard overwritten");
    }
}

static void release(trial *t) {
    if (t->a) free(t->a - PAD - t->offset);
    if (t->b) free(t->b - PAD - t->offset);
}

static void scalar(trial *t) {
    t->calls = SAMPLES;
    static const uint64_t boundaries[] = {0, 1, INT64_MAX, UINT64_C(1) << 63, UINT64_MAX, UINT64_MAX - 1};
    for (size_t i = 0; i < SAMPLES; ++i) {
        size_t *v = t->args[i];
        for (size_t j = 0; j < 6; ++j) v[j] = word(t, i * 6 + j);
        if (i < 36) {
            v[0] = boundaries[i / 6];
            v[1] = boundaries[i % 6];
        }
        if (t->kind == SMAX) {
            t->expected += (v[0] ^ (1ULL << 63)) >= (v[1] ^ (1ULL << 63)) ? v[0] : v[1];
            continue;
        }
        if (t->kind == READ32) {
            size_t index = i % 32 == 0 ? SIZE_MAX : i % 32 == 1 || t->n < 4 ? t->n : v[0] % (t->n - 3);
            v[0] = index;
            size_t result = v[1];
            if (index < t->n) {
                result = 0;
                for (size_t j = 0; j < 4; ++j) result = result * 256 + t->a[index + j];
                t->payload += 4;
            }
            t->expected += result;
            continue;
        }
        for (size_t j = 0; j < 6; ++j) v[j] &= UINT16_MAX;
        if (t->kind == FLOOR) t->expected += v[0];
        else if (t->kind == MADD) t->expected += v[2] + v[1] * v[0];
        else for (size_t j = 0; j < 6; ++j) t->expected += v[j];
    }
    if (t->pattern == CHAIN) {
        size_t prev = t->seed;
        for (size_t i = 0; i < SAMPLES; ++i) {
            const size_t *v = t->args[i];
            switch (t->kind) {
                case FLOOR: prev ^= v[0]; break;
                case MADD: prev = (prev & UINT16_MAX) * v[1] + v[2]; break;
                case SMAX: {
                    size_t a = prev ^ v[0], b = v[1];
                    prev = (a >> 63) != (b >> 63) ? ((a >> 63) ? b : a) : (a < b ? b : a);
                    break;
                }
                case SUM_SIX: prev = (prev & UINT16_MAX) + v[1] + v[2] + v[3] + v[4] + v[5]; break;
                default: abort();
            }
        }
        t->expected = prev;
    }
}

static trial prepare(enum job kind, size_t size, enum pattern pattern, uint64_t seed) {
    trial t = {.kind = kind, .pattern = pattern, .size = size, .n = size, .seed = seed,
               .calls = 1, .width = 1, .offset = pattern == UNALIGNED};
    if (kind <= SMAX || kind == SUM_SIX) {
        require(size == 0 && (pattern == FULL || pattern == CHAIN), "unexpected scalar buffer");
        scalar(&t);
        return t;
    }
    require(pattern != CHAIN, "chain needs scalar arguments");
    t.a = space(size, t.offset);
    t.bytes = size + 2 * PAD + t.offset;
    t.payload = size;
    t.key = pattern == FIRST ? 0 : pattern == MIDDLE ? size / 2 : size;
    if (kind == REVERSE || kind == FILL) {
        require(size % 8 == 0 && !t.offset, "unaligned word array");
        t.width = 8;
        t.n = size / 8;
        for (size_t i = 0; i < t.n; ++i) ((uint64_t *)t.a)[i] = word(&t, i);
        t.calls = kind == REVERSE ? 2 : 1;
        t.payload *= t.calls;
        t.expected = t.calls * t.n;
        return t;
    }
    for (size_t i = 0; i < size; ++i) t.a[i] = source(&t, i);
    if (kind == READ32) {
        t.payload = 0;
        scalar(&t);
        return t;
    }
    if (kind == SUM_BYTES) {
        for (size_t i = 0; i < size; ++i) t.expected += t.a[i];
        return t;
    }
    if (kind == FIND_BYTE || kind == COMMON_PREFIX) {
        t.expected = t.key;
        t.payload = t.key < size ? t.key + 1 : size;
        if (kind == FIND_BYTE) return t;
    } else {
        t.expected = size;
    }
    t.b = space(size, t.offset);
    t.bytes *= 2;
    if (kind == COMMON_PREFIX) {
        memcpy(t.b, t.a, size);
        if (t.key < size) t.b[t.key] ^= 1;
    }
    return t;
}


static size_t chain(const trial *t, size_t count) {
    size_t result = 0;
    for (size_t it = 0; it < count; ++it) {
        size_t prev = t->seed;
        switch (t->kind) {
            case FLOOR:
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    prev = bench_floor(prev ^ v[0], v[1], v[2]);
                }
                break;
            case MADD:
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    prev = bench_madd(prev & UINT16_MAX, v[1], v[2]);
                }
                break;
            case SMAX:
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    prev = bench_smax(prev ^ v[0], v[1]);
                }
                break;
            case SUM_SIX:
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    prev = bench_sum_six(prev & UINT16_MAX, v[1], v[2], v[3], v[4], v[5]);
                }
                break;
            default: abort();
        }
        result += prev;
    }
    return result;
}

static size_t execute(const trial *t, size_t count) {
    if (t->pattern == CHAIN) return chain(t, count);
    size_t total = 0;
    switch (t->kind) {
        case FLOOR:
            for (size_t it = 0; it < count; ++it) {
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    total += bench_floor(v[0], v[1], v[2]);
                }
            }
            break;
        case MADD:
            for (size_t it = 0; it < count; ++it) {
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    total += bench_madd(v[0], v[1], v[2]);
                }
            }
            break;
        case SMAX:
            for (size_t it = 0; it < count; ++it) {
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    total += bench_smax(v[0], v[1]);
                }
            }
            break;
        case SUM_SIX:
            for (size_t it = 0; it < count; ++it) {
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    total += bench_sum_six(v[0], v[1], v[2], v[3], v[4], v[5]);
                }
            }
            break;
        case READ32:
            for (size_t it = 0; it < count; ++it) {
                for (size_t i = 0; i < SAMPLES; ++i) {
                    const size_t *v = t->args[i];
                    total += bench_read32(t->a, t->n, v[0], v[1]);
                }
            }
            break;
        case COPY:
            for (size_t i = 0; i < count; ++i) total += bench_copy(t->a, t->n, t->b, t->n + 17);
            break;
        case FIND_BYTE:
            for (size_t i = 0; i < count; ++i) total += bench_find_byte(t->a, t->n, 255);
            break;
        case COMMON_PREFIX:
            for (size_t i = 0; i < count; ++i) total += bench_common_prefix(t->a, t->n, t->b, t->n);
            break;
        case SUM_BYTES:
            for (size_t i = 0; i < count; ++i) total += bench_sum_bytes(t->a, t->n);
            break;
        case UPPER:
            for (size_t i = 0; i < count; ++i) total += bench_upper(t->a, t->n, t->b, t->n + 17);
            break;
        case FILL:
            for (size_t i = 0; i < count; ++i) total += bench_fill((uint64_t *)t->a, t->n, t->seed);
            break;
        case REVERSE:
            for (size_t i = 0; i < count; ++i) {
                total += bench_reverse((uint64_t *)t->a, t->n);
                total += bench_reverse((uint64_t *)t->a, t->n);
            }
            break;
        default: abort();
    }
    return total;
}

static uint64_t validate(const trial *t) {
    uint64_t hash = noise(t->seed ^ t->expected);
    if (t->a) guard(t->a, t);
    if (t->b) guard(t->b, t);
    if (t->width == 8) {
        for (size_t i = 0; i < t->n; ++i) {
            uint64_t value = ((uint64_t *)t->a)[i];
            require(value == (t->kind == FILL ? t->seed : word(t, i)), "wrong word");
            hash = noise(hash ^ value);
        }
        return hash;
    }
    for (size_t i = 0; i < t->size; ++i) {
        uint8_t value = source(t, i);
        require(t->a[i] == value, "input modified");
        hash = (hash ^ value) * UINT64_C(1099511628211);
        if (t->b) {
            if (t->kind == UPPER && value >= 97 && value <= 122) value -= 32;
            if (t->kind == COMMON_PREFIX && i == t->key) value ^= 1;
            require(t->b[i] == value, "wrong output or modified second input");
            hash ^= (uint64_t)value << 57;
        }
    }
    return hash;
}

static uint64_t nanos(clockid_t clock) {
    struct timespec t;
    require(!clock_gettime(clock, &t), "clock_gettime failed");
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint64_t rss(void) {
    struct rusage r;
    require(!getrusage(RUSAGE_SELF, &r), "getrusage failed");
#ifdef __APPLE__
    return (uint64_t)r.ru_maxrss;
#else
    return (uint64_t)r.ru_maxrss * 1024;
#endif
}

static void time_trial(enum job kind, size_t size, enum pattern pattern, uint64_t seed, uint64_t target) {
    uint64_t baseline = rss();
    trial t = prepare(kind, size, pattern, seed);
    require(execute(&t, 1) == t.expected, "wrong result in warmup");
    uint64_t fingerprint = validate(&t);
    uint64_t before = rss();
    size_t chunk = t.calls == SAMPLES ? 16 : (size >= 65536 ? 1 : 65536 / (size + 16));
    size_t groups = 0, result = 0;
    uint64_t cpu = nanos(CLOCK_PROCESS_CPUTIME_ID);
    uint64_t wall = nanos(CLOCK_MONOTONIC);
    uint64_t elapsed;
    do {
        result += execute(&t, chunk);
        groups += chunk;
        elapsed = nanos(CLOCK_MONOTONIC) - wall;
        if (elapsed < target) {
            uint64_t estimate = groups * (target - elapsed) / (elapsed + 1);
            chunk = estimate < 1 ? 1 : estimate > 16 * chunk ? 16 * chunk : estimate;
        }
    } while (elapsed < target);
    cpu = nanos(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    uint64_t peak = rss();
    require(result == t.expected * groups && validate(&t) == fingerprint, "timed result mismatch");
    printf("{\"name\":\"%s\",\"pattern\":\"%s\",\"size\":%zu,\"seed\":%" PRIu64
           ",\"groups\":%zu,\"calls\":%zu,\"logical_bytes\":%zu,\"buffer_bytes\":%zu"
           ",\"wall_ns\":%" PRIu64 ",\"cpu_ns\":%" PRIu64 ",\"rss_start\":%" PRIu64
           ",\"rss_ready\":%" PRIu64 ",\"rss_peak\":%" PRIu64 ",\"fingerprint\":\"%016" PRIx64 "\"}\n",
           names[kind], patterns[pattern], size, seed, groups, groups * t.calls, groups * t.payload,
           t.bytes, elapsed, cpu, baseline, before, peak, fingerprint);
    release(&t);
}


static void check_cases(uint64_t seed, bool hand) {
    for (size_t i = 0; i < 65536; ++i) {
        size_t a = noise(seed + i), b = noise(seed - i);
        if (i < 64) {
            const uint64_t points[] = {0, 1, 65535, 65536, INT64_MAX, UINT64_C(1) << 63, UINT64_MAX - 1, UINT64_MAX};
            a = points[i / 8];
            b = points[i % 8];
        }
        size_t expected = (a >> 63) != (b >> 63) ? ((a >> 63) ? b : a) : (a < b ? b : a);
        require(bench_smax(a, b) == expected, "signed ordering failed");
        a &= 65535;
        b &= 65535;
        require(bench_madd(a, b, i) == a * b + i, "multiply and add failed");
        if (!hand) require(bench_sum_six(a, b, i, 13, i, b) == a + 2 * b + 2 * i + 13, "nested sum failed");
    }
    for (size_t n = 0; n <= 513; ++n) {
        for (enum job k = COPY; k < (hand ? SUM_SIX : COUNT); ++k) {
            if (k == SUM_SIX) continue;
            bool words = k == FILL || k == REVERSE;
            bool search = k == FIND_BYTE || k == COMMON_PREFIX;
            for (enum pattern p = FULL; p <= UNALIGNED; ++p) {
                if ((words && p != FULL) || (!search && (p == FIRST || p == MIDDLE))) continue;
                trial t = prepare(k, words ? n * 8 : n, p, seed + n);
                require(execute(&t, 1) == t.expected, "boundary case failed");
                validate(&t);
                if (k == REVERSE) {
                    require(bench_reverse((uint64_t *)t.a, n) == n, "reverse length failed");
                    for (size_t i = 0; i < n; ++i)
                        require(((uint64_t *)t.a)[i] == word(&t, n - i - 1), "reverse failed");
                    guard(t.a, &t);
                }
                if (k == FIND_BYTE) {
                    size_t pos = n ? n / 3 : 0;
                    size_t key = n ? t.a[pos] : 0;
                    size_t i = 0;
                    while (i < n && t.a[i] != key) ++i;
                    require(bench_find_byte(t.a, n, key) == i && bench_find_byte(t.a, n, SIZE_MAX) == n,
                            "first match failed");
                }
                if (k == COMMON_PREFIX) {
                    size_t expected = t.key < n / 2 ? t.key : n / 2;
                    require(bench_common_prefix(t.a, n / 2, t.b, n) == expected &&
                            bench_common_prefix(t.a, n, t.b, n / 2) == expected, "shorter prefix failed");
                }
                if (k == READ32) {
                    for (size_t i = 0; i <= n + 1; ++i) {
                        size_t expected = seed;
                        if (i + 4 <= n) {
                            expected = 0;
                            for (size_t j = 0; j < 4; ++j) expected = expected * 256 + t.a[i + j];
                        }
                        require(bench_read32(t.a, n, i, seed) == expected, "word decoding failed");
                    }
                    require(bench_read32(t.a, n, SIZE_MAX, seed) == seed, "large index failed");
                }
                release(&t);
            }
        }
    }
    printf("{\"scalars\":65536,\"lengths\":514,\"kernels\":%d}\n", hand ? SUM_SIX - 1 : COUNT - 1);
}

static size_t number(const char *s) {
    char *end = NULL;
    size_t parsed = strtoull(s, &end, 10);
    require(*s && !*end && *s != '-', "invalid number");
    return parsed;
}

int main(int argc, char **argv) {
    if (argc == 3 && (!strcmp(argv[1], "check") || !strcmp(argv[1], "check-hand"))) {
        check_cases(number(argv[2]), !strcmp(argv[1], "check-hand"));
        return 0;
    }
    require(argc == 6, "expected JOB BYTES PATTERN SEED TARGET_NS");
    enum job kind = FLOOR;
    while (kind < COUNT && strcmp(argv[1], names[kind])) ++kind;
    enum pattern pattern = FULL;
    while (pattern <= CHAIN && strcmp(argv[3], patterns[pattern])) ++pattern;
    size_t bytes = number(argv[2]), target = number(argv[5]);
    require(kind < COUNT && pattern <= CHAIN && bytes <= (1ULL << 29) &&
            target > 0 && target <= 1000000000, "invalid trial");
    time_trial(kind, bytes, pattern, number(argv[4]), target);
    return 0;
}
