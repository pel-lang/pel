#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

typedef uint64_t W;
typedef unsigned char B;
typedef struct { W value, error; } Answer;
typedef struct { W sort, order, data; } Item;

extern Answer reorder(const B *, W, W *, W, W, W);

static W state = UINT64_C(67710501);
static W next(void) {
    state = state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return state ^ (state >> 17);
}

static int compare(const void *a, const void *b) {
    const Item *left = a, *right = b;
    if (left->sort != right->sort) return left->sort < right->sort ? -1 : 1;
    return (left->order > right->order) - (left->order < right->order);
}

static void *acquire(W count, W size) {
    void *p = malloc(count * size);
    if (!p) exit(3);
    return p;
}

static W count, success[3], bad_length, bad_policy, bad_rank;

static void run(W n, W cap, W width, W policy, W pattern, int last) {
    W total = cap + 23, prefix = 5 + (count % 7);
    W *actual = acquire(total,sizeof(W)), *expected = acquire(total,sizeof(W));
    B *before = acquire(width+11,1), *after = acquire(width+11,1);
    for (W i = 0; i < width+11; ++i) before[i] = (B)(next() % (pattern==1 ? 1 : 19));
    memcpy(after,before,width+11);
    for (W i = 0; i < total; ++i) expected[i] = next();
    for (W i = 0; i < n && i < cap; ++i) {
        W key = next();
        if (pattern==0) key = 0;
        if (pattern==1) key = i;
        if (pattern==2) key = n-i;
        if (pattern==3) key &= 3;
        if (pattern==4) key = (i&1) ? 0 : UINT32_MAX;
        if (pattern==5) key = UINT32_MAX-(key%11);
        if (policy==2 && width) key %= width;
        if (last && i+1==n) key = width;
        expected[prefix+i] = (key << 32) | (next() & UINT32_MAX);
    }
    memcpy(actual,expected,total*sizeof(W));
    W error = n > cap/2 ? 28 : policy>2 ? 22 : 0;
    if (!error && policy==2)
        for (W i = 0; i < n; ++i)
            if ((expected[prefix+i] >> 32) >= width) error = 34;
    if (!error) {
        Item *items = acquire(n+1,sizeof(Item));
        for (W i = 0; i < n; ++i) {
            W value = expected[prefix+i], k = value >> 32;
            W score = policy==2 ? before[3+k] : policy==1 ? UINT32_MAX-k : k;
            items[i] = (Item){score,i,value};
        }
        qsort(items,n,sizeof(Item),compare);
        for (W i = 0; i < n; ++i) expected[prefix+i] = items[i].data;
        free(items);
    }
    Answer result = reorder(!width && count%2 ? NULL : after+3,width,
        !cap && count%2 ? NULL : actual+prefix,cap,n,policy);
    int failed = result.error != error || result.value != (error ? 0 : n) || memcmp(after,before,width+11);
    for (W i = 0; i < total; ++i) {
        if (!error && i >= prefix+n && i < prefix+2*n) continue;
        if (expected[i] != actual[i]) {
            failed = 1;
            fprintf(stderr,"cell %" PRIu64 " expected %" PRIx64 " saw %" PRIx64 "\n", i, expected[i], actual[i]);
            break;
        }
    }
    if (failed) {
        fprintf(stderr,"case %" PRIu64 " n=%" PRIu64 " capacity=%" PRIu64 " ranks=%" PRIu64
            " policy=%" PRIu64 " error=%" PRIu64 " got (%" PRIu64 ",%" PRIu64 ")\n",
            count,n,cap,width,policy,error,result.value,result.error);
        exit(1);
    }
    if (error==28) ++bad_length;
    else if (error==22) ++bad_policy;
    else if (error==34) ++bad_rank;
    else ++success[policy];
    ++count;
    free(actual);
    free(expected);
    free(before);
    free(after);
}

int main(void) {
    for (W n = 0; n < 48; ++n) {
        for (W p = 0; p < 3; ++p) {
            for (W f = 0; f < 7; ++f) {
                run(n,n*2,0,p,f,0);
                run(n,n*2+(f%5),1+f*5,p,f,0);
            }
            if (n) run(n,n*2-1,3,p,1,1);
        }
        run(n,n*2,5,2,3,1);
        run(n,n*2,0,3,1,0);
        run(n,n*2,9,UINT64_MAX,4,1);
    }
    for (W i = 0; i < 1500; ++i) {
        W n = next()%503, cap = 2*n+next()%17, p = next()%3, f = next()%8, r = next()%769;
        if (i%13==0) cap = n;
        if (i%17==0) p = 4;
        run(n,cap,r,p,f,i%11==0);
    }
    for (W k = 15; k <= 65537; k = 2*k+1) {
        for (W p = 0; p < 3; ++p) {
            run(k,2*k,256,p,6,0);
            run(k+2,2*k+999,357,p,3,0);
        }
    }
    run(UINT64_MAX,11,0,UINT64_MAX,0,1);
    run(UINT64_C(1)<<63,0,0,2,0,1);
    run(65537,131074,1024,2,7,1);
    printf("reorder %" PRIu64 " cases, ascending %" PRIu64 ", descending %" PRIu64
           ", lookup %" PRIu64 ", length %" PRIu64 ", policy %" PRIu64 ", rank %" PRIu64 "\n",
           count,success[0],success[1],success[2],bad_length,bad_policy,bad_rank);
    return 0;
}
