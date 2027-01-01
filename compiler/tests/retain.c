#include <assert.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef W Filter(uint8_t *, W);
extern Filter sift, equal, below, through, above, atleast, every, never, skipped;
static Filter *filters[] = {sift, equal, below, through, above, atleast, every, never, skipped};

static int keep(W op, W x) {
    switch (op) {
        case 0: return x != 0;
        case 1: return x == 173;
        case 2: return x < 128;
        case 3: return x <= 176;
        case 4: return x > 33;
        case 5: return x >= 245;
        case 6: return 1;
        case 7: return 0;
        case 8: return x != 1;
        default: abort();
    }
}

static void check(W op, uint8_t *p, W n) {
    uint8_t expected[384];
    assert(n <= sizeof expected);
    memcpy(expected, p, n);
    W count = 0;
    for (W i = 0; i < n; ++i)
        if (keep(op, p[i])) expected[count++] = p[i];
    assert(filters[op](p,n) == count);
    assert(!memcmp(p, expected, n));
}

int main(void) {
    W page = sysconf(_SC_PAGESIZE);
    void *region;
    assert(page >= 4096 && !posix_memalign(&region,page,4*page));
    uint8_t *p = (uint8_t *)region + page;
    assert(!mprotect(region,page,PROT_NONE));
    assert(!mprotect(p+2*page,page,PROT_NONE));
    for (W op = 0; op < sizeof filters / sizeof *filters; ++op) {
        assert(filters[op](NULL,0) == 0);
        for (W n = 0; n <= 320; ++n) {
            for (W edge = 0; edge < 2; ++edge) {
                uint8_t *start = edge ? p+2*page-n : p;
                for (W i = 0; i < n; ++i)
                    start[i] = (i%3 == 0 ? 173 : (i*59+n*17)%256);
                check(op,start,n);
            }
        }
    }
    for (W mask = 0; mask < 256; ++mask) {
        for (W group = 0; group < 8; ++group) {
            uint8_t *start = p + mask%64;
            for (W i = 0; i < 80; ++i) {
                int take = i/8 == group ? (mask >> (i%8)) & 1 : i%2;
                start[i] = take ? i+1 : 0;
            }
            check(0,start,80);
        }
    }
    for (W k = 0; k <= 8; ++k) {
        memset(p,0,320);
        for (W i = 0; i < k; ++i) p[319-32*i] = i+1;
        check(0,p,320);
    }
    memset(p,0,2*page);
    memset(p+1,37,page);
    assert(!mprotect(p+page,page,PROT_READ));
    assert(sift(p,2*page) == page);
    for (W i = 0; i < 2*page; ++i) assert(p[i] == (i <= page ? 37 : 0));
    assert(!mprotect(p+page,page,PROT_READ|PROT_WRITE));
    memset(p,0,2*page);
    assert(!mprotect(p,2*page,PROT_READ));
    assert(sift(p,2*page) == 0);
    assert(!mprotect(region,4*page,PROT_READ|PROT_WRITE));
    free(region);
}
