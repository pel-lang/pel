#include "files.h"
#include "lines.h"

enum { HEADER = 16, MAGIC = 0x3158494c, LANES = 8 };

static int reject(const char *msg) {
    write_all(2, (const Byte *)msg, strlen(msg));
    return 1;
}

static int bitmap_index(Span text) {
    size_t cap = 1024, next = 3;
    uint64_t *out = malloc(cap * 8);
    if (!out) return 1;
    out[0] = MAGIC;
    out[1] = text.len;
    out[2] = 0;
    for (size_t i = 0; i < text.len; i += 64) {
        uint64_t found = 0;
        if (text.len - i >= 64) found = positions(text.ptr + i);
        else {
            for (size_t j = i; j < text.len; ++j) {
                if (text.ptr[j] == '\n') found |= UINT64_C(1) << (j - i);
            }
        }
        if (!found) continue;
        if (cap - next < 64) {
            if (cap > (size_t)INT64_MAX / 16) {
                free(out);
                return 1;
            }
            cap *= 2;
            void *more = realloc(out, cap * 8);
            if (!more) {
                free(out);
                return 1;
            }
            out = more;
        }
        while (found) {
            out[next++] = i + (size_t)__builtin_ctzll(found) + 1;
            found &= found - 1;
        }
    }
    int status = !write_all(1, (const Byte *)out, next * 8);
    free(out);
    return status;
}

static int make_index(Span text) {
    size_t n = 1;
    for (size_t i = 0; i < text.len; ++i) n += text.ptr[i] == '\n';
    if (n > (INT64_MAX - HEADER) / 8) return 1;
    uint64_t *out = malloc(HEADER + n * 8);
    if (!out) return 1;
    out[0] = MAGIC;
    out[1] = text.len;
    out[2] = 0;
    size_t next = 3;
    const unsigned char *p = text.ptr;
    const unsigned char *end = p + text.len;
    while (p < end) {
        const unsigned char *lf = memchr(p, '\n', end - p);
        if (!lf) break;
        p = lf + 1;
        out[next++] = (size_t)(p - text.ptr);
    }
    int status = !write_all(1, (const Byte *)out, HEADER + n * 8);
    free(out);
    return status;
}

static inline size_t last_start(const uint64_t *starts, size_t n, uint64_t offset) {
    size_t at = 0;
    while (n > 1) {
        size_t half = n / 2;
        size_t next = at + half;
        at = starts[next] <= offset ? next : at;
        n -= half;
    }
    return at;
}

static int resolve(const uint64_t *restrict starts, size_t n, uint64_t size,
                   const unsigned char *restrict req, size_t count, uint64_t *restrict out) {
    size_t i = 0;
    if (!SCALAR) {
        size_t span = n;
#if DIRECTORY
        enum { CAP = 32768 };
        size_t base[CAP];
        unsigned shift = 0;
        while ((size >> shift) >= CAP) ++shift;
        size_t buckets = (size >> shift) + 1;
        size_t last = 0;
        span = 1;
        for (size_t b = 0; b < buckets; ++b) {
            base[b] = last;
            while (last + 1 < n && (starts[last + 1] >> shift) == b) ++last;
            size_t width = last - base[b] + 1;
            if (width > span) span = width;
        }
#endif
        for (; i + LANES <= count; i += LANES) {
            uint64_t query[LANES];
            size_t at[LANES] = {0};
            for (size_t k = 0; k < LANES; ++k) {
                query[k] = u64(req + (i + k) * 8);
                if (query[k] > size) return 1;
#if DIRECTORY
                size_t lo = base[query[k] >> shift];
                at[k] = lo > n - span ? n - span : lo;
#endif
            }
            for (size_t width = span; width > 1; width -= width / 2) {
                for (size_t k = 0; k < LANES; ++k) {
                    size_t next = at[k] + width / 2;
                    at[k] = starts[next] <= query[k] ? next : at[k];
                }
            }
            for (size_t k = 0; k < LANES; ++k) {
                out[2 * (i + k)] = at[k] + 1;
                out[2 * (i + k) + 1] = query[k] - starts[at[k]] + 1;
            }
        }
    }
    for (; i < count; ++i) {
        uint64_t query = u64(req + 8 * i);
        if (query > size) return 1;
        size_t at = last_start(starts, n, query);
        out[2 * i] = at + 1;
        out[2 * i + 1] = query - starts[at] + 1;
    }
    return 0;
}

static int locations(Span index, Span requests) {
    if (index.len < HEADER + 8 || index.len % 8 || u64(index.ptr) != MAGIC ||
        u64(index.ptr + 8) > INT64_MAX) return reject("invalid index\n");
    size_t n = (index.len - HEADER) / 8;
    uint64_t size = u64(index.ptr + 8);
    const uint64_t *starts = (const uint64_t *)(index.ptr + HEADER);
    if (starts[0] != 0 || starts[n - 1] > size) return reject("invalid index\n");
    for (size_t i = 1; i < n; ++i) {
        if (starts[i - 1] > starts[i]) return reject("invalid index\n");
    }
    if (requests.len % 8) return reject("incomplete offset\n");
    if (requests.len > INT64_MAX / 2) return 1;
    uint64_t *out = malloc(requests.len ? requests.len * 2 : 1);
    if (!out) return 1;
    int status;
    if (resolve(starts, n, size, requests.ptr, requests.len / 8, out))
        status = reject("offset outside source\n");
    else status = !write_all(1, (const Byte *)out, requests.len * 2);
    free(out);
    return status;
}

int main(int argc, char **argv) {
    if (argc != 3) return reject("usage: location --index SOURCE | location INDEX OFFSETS\n");
    bool create = strcmp(argv[1], "--index") == 0;
    Span first = {0}, second = {0};
    int status = 1;
    if (read_file(create ? argv[2] : argv[1], &first)) {
        if (create) status = SCALAR ? make_index(first) : bitmap_index(first);
        else if (read_file(argv[2], &second)) status = locations(first, second);
    }
    free((void *)first.ptr);
    free((void *)second.ptr);
    return status;
}
