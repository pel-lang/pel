#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t W;
typedef struct { W value, error; } Answer;
typedef unsigned char Byte;

static W state = UINT64_C(10112316123);
static W random_word(void) {
    state = state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return state ^ (state >> 23);
}

static void *create(size_t count, size_t bytes) {
    void *p = malloc(count * bytes);
    if (!p) exit(3);
    return p;
}

static void trouble(const char *what, W n, W capacity, W mode, Answer got) {
    fprintf(stderr, "%s n=%" PRIu64 " capacity=%" PRIu64 " mode=%" PRIu64 " returned (%" PRIu64 ", %" PRIu64 ")\n",
            what, n, capacity, mode, got.value, got.error);
    exit(1);
}

#ifndef DIRECTORY_ONLY
extern Answer arrange(W *, W, W);
typedef struct { W data, order; } Entry;
static int compare(const void *lhs, const void *rhs) {
    const Entry *a = lhs, *b = rhs;
    W x = a->data >> 32, y = b->data >> 32;
    if (x != y) return x < y ? -1 : 1;
    return (a->order > b->order) - (a->order < b->order);
}

static W sorting, sorted;
static void array(W n, W capacity, W mode) {
    W offset = 7 + sorting % 4, count = capacity + 24;
    W *g = create(count, sizeof(W)), *p = create(count, sizeof(W));
    for (W i = 0; i < count; ++i) p[i] = random_word();
    for (W i = 0; i < n && i < capacity; ++i) {
        W k = random_word();
        switch (mode) {
            case 0: k &= 3; break;
            case 1: k = 0; break;
            case 2: k = n-i; break;
            case 3: k = i; break;
            case 4: k = 0xffffffffU - (k % 19); break;
            case 5: k = (i & 1) ? 0xffffffffU : 0; break;
        }
        p[i+offset] = (k << 32) | (random_word() & 0xffffffffU);
    }
    memcpy(g, p, count * sizeof(W));
    W ok = n <= capacity/2;
    if (ok) {
        Entry *ref = create(n+1, sizeof(Entry));
        for (W i = 0; i < n; ++i) ref[i] = (Entry){p[offset+i],i};
        qsort(ref,n,sizeof(Entry),compare);
        for (W i = 0; i < n; ++i) g[offset+i] = ref[i].data;
        free(ref);
    }
    Answer a = arrange(capacity ? p+offset : NULL, capacity, n);
    ++sorting;
    if (ok) {
        ++sorted;
        memcpy(g+offset+n,p+offset+n,n*sizeof(W));
    }
    if (a.value != (ok ? n : 0) || a.error != (ok ? 0 : 28) || memcmp(g,p,count*sizeof(W)))
        trouble("arrange",n,capacity,mode,a);
    free(g);
    free(p);
}

static void arrays(void) {
    state = 179;
    for (W n=0; n<=128; ++n) {
        for (W mode=0; mode<7; ++mode) {
            array(n,2*n,mode);
            array(n,2*n+29,mode);
            if (n) array(n,2*n-1,mode);
        }
    }
    for (W n=256; n<=65536; n*=2) {
        for (W j=n-1; j<=n+1; ++j) {
            array(j,2*j,0);
            array(j,2*j+7,6);
        }
    }
    for (W i=0; i<240; ++i) {
        W n=random_word()%4097;
        array(n,2*n+random_word()%5,i%7);
    }
    array(UINT64_MAX,127,4);
    array(UINT64_MAX/2+1,128,1);
    array(1,0,2);
    printf("arrange %" PRIu64 " cases, %" PRIu64 " sorted, %" PRIu64 " unchanged errors\n",sorting,sorted,sorting-sorted);
}
#endif

#ifndef ARRANGE_ONLY
extern Answer directory(Byte *, W, W);
static W pages, indexed;
static void little(Byte *p,W w) {
    for (int j=0;j<8;j++) p[j]=(Byte)(w>>(8*j));
}

static void page(W n,W capacity,W mode,const Byte *source) {
    W offset=27+pages%13, count=capacity+64;
    Byte *p=create(count,1), *g=create(count,1);
    for (W i=0;i<count;++i) p[i]=(Byte)random_word();
    if (source) memcpy(p+offset,source,n<capacity?n:capacity);
    memcpy(g,p,count);
    Byte *data=g+offset;
    W error=34, entries=0;
    if (n<=capacity) {
        W *values=create(n+1,sizeof(W));
        for (W j=0;j<n;++j) if (!j || data[j-1]==10) values[entries++]=j;
        error=(capacity-n)/8>entries?0:28;
        if (!error) {
            little(data+n,entries);
            for (W j=0;j<entries;++j) little(data+n+(j+1)*8,values[j]);
        }
        free(values);
    }
    Answer result=directory(capacity?p+offset:NULL,capacity,n);
    ++pages;
    if (!error) ++indexed;
    if (result.value!=(error?0:entries) || result.error!=error || memcmp(g,p,count))
        trouble("directory",n,capacity,mode,result);
    free(p);
    free(g);
}

static void generate(W n,W mode) {
    Byte *source=create(n+1,1);
    source[0]=0;
    W entries=n?1:0;
    for (W i=0;i<n;++i) {
        Byte v=(Byte)random_word();
        if (mode==0) v=10;
        if (mode==1) v=0;
        if (mode==2) v=(i%3?0xff:10);
        if (mode==3) v=(i+1==n?10:97);
        if (mode==4 && v<55) v=10;
        source[i]=v;
        if (v==10 && i+1<n) ++entries;
    }
    W fit=n+8+8*entries;
    page(n,n,mode,source);
    if (n) page(n,n-1,mode,source);
    page(n,fit-1,mode,source);
    page(n,fit,mode,source);
    page(n,fit+19,mode,source);
    free(source);
}

static void directories(void) {
    state = 941;
    for (W n=0;n<=112;++n) for (W m=0;m<=5;++m) generate(n,m);
    for (W j=0;j<240;++j) generate(random_word()%4097,(j&1)+4);
    for (W m=0;m<=5;++m) generate(131071+m,m);
    page(UINT64_MAX,64,9,NULL);
    page(UINT64_MAX/8+1,511,9,NULL);
    printf("directory %" PRIu64 " cases, %" PRIu64 " indexed, %" PRIu64 " unchanged errors\n",pages,indexed,pages-indexed);
}
#endif

int main(void) {
#ifndef DIRECTORY_ONLY
    arrays();
#endif
#ifndef ARRANGE_ONLY
    directories();
#endif
    return 0;
}
