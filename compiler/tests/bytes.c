#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint8_t Byte;
typedef uint64_t Word;
typedef struct { Word value, error; } Pair;
typedef Pair Access(Byte *, Word, Word, Word, Word);
extern Access field8, field16, field32, field64;
extern Word sequence(Byte *, Word, Byte *, Word, Word, Word);
extern Pair bounded(const Byte *, Word, Word);

static Word trials;
static void check(Byte *p, Word base, Word n, Word from, Word to, Word op, Word w, Access *access) {
    Byte expected[64], *a = expected + base;
    for (Word i = 0; i < sizeof expected; ++i)
        expected[i] = (Byte)((i * 141 + trials * 37) ^ (trials >> 7));
    memcpy(p, expected, sizeof expected);
    Word value = 0;
    int can = (op == 3 || (from <= n && n-from >= w)) &&
              (op == 2 || (to <= n && n-to >= w)) &&
              (op != 3 || w == 8 || from < (UINT64_C(1) << (w * 8)));
    if (can) {
        if (op == 3) value = from;
        else {
            for (Word j = 0; j < w; ++j)
                value = (value << 8) | a[from + (op == 1 ? w-1-j : j)];
        }
        for (Word j = 0; j < w; ++j) {
            if (op == 2) a[from+j] = 0;
            else a[to+(op == 1 ? w-1-j : j)] = (Byte)(value >> (8*j));
        }
    }
    Pair response = access(p+base, n, from, to, op);
    assert(response.error == (can ? 0 : 34));
    assert(response.value == value);
    assert(!memcmp(p, expected, sizeof expected));
    ++trials;
}

static void exercise(Byte *p, Word base, Word n) {
    Access *fields[] = {field8, field16, field32, field64};
    Word offsets[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, n, n-1, n-2, n-4, n-8,
                      255, 256, 65535, 65536, UINT32_MAX, UINT64_C(1)<<32,
                      UINT64_C(1)<<63, UINT64_MAX-7, UINT64_MAX-1, UINT64_MAX};
    for (Word i = 0; i < sizeof offsets / sizeof(Word); ++i) {
        Word at = offsets[i];
        for (Word j = 0; j < sizeof offsets / sizeof(Word); ++j) {
            for (Word k = 0; k < 4; ++k) {
                for (Word op = 0; op < 4; ++op)
                    check(p, base, n, at, offsets[j], op, 1u<<k, fields[k]);
            }
        }
        Pair x = bounded(p+base,n,at);
        if (at > n || n-at < 4) assert(!x.value && x.error == 17);
        else {
            Byte *src = p + base + at;
            Word v = ((Word)src[0] << 24) | ((Word)src[1] << 16) | ((Word)src[2] << 8) | src[3];
            assert(x.value == v && !x.error);
        }
    }
}

int main(void) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    assert(page >= 4096 && page <= 65536);
    Byte *p = mmap(NULL, 3*page, PROT_NONE, MAP_ANON | MAP_PRIVATE, -1, 0);
    assert(p != MAP_FAILED);
    assert(!mprotect(p+page, page, PROT_READ | PROT_WRITE));
    for (Word n = 0; n <= 32; ++n) {
        exercise(p+page, 0, n);
        exercise(p+2*page-64, 64-n, n);
        exercise(p+page+64, 9+n%8, n);
    }
    assert(!munmap(p,3*page));
    Pair empty = field64(NULL, 0, 0, 0, 0);
    assert(empty.error == 34 && !empty.value);
    Byte count = 0, bytes[] = {23, 46, 19};
    assert(sequence(bytes, 3, &count, 1, 2, 317) == 34);
    assert(count == 2 && bytes[2] == 19);
    assert(sequence(bytes, 3, &count, 1, 1, 65536) == 34);
    assert(count == 4 && bytes[1] == 46 && bytes[2] == 19);
    assert(!sequence(bytes, 3, &count, 1, 1, 317));
    assert(count == 6 && bytes[0] == 23 && bytes[1] == 1 && bytes[2] == 61);
    printf("%llu byte field transfers and evaluation order passed\n", (unsigned long long)trials);
    return 0;
}
