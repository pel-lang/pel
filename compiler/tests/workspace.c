#include "host.h"

typedef uint64_t Word;
typedef uint16_t Small;
typedef uint8_t Byte;
extern Word by_rank(const Byte *, Word, Word *, Word, Word *, Word);
extern Word numbers(const Byte *, Word, Small *, Word, Small *, Word);

typedef struct {Word weight, value;} Record;

static int ordered(const void *x, const void *y) {
    const Record *a=x, *b=y;
    if (a->weight != b->weight) return a->weight < b->weight ? -1 : 1;
    Word i=(uint32_t)a->value,j=(uint32_t)b->value;
    return (i>j)-(i<j);
}

static int numeric(const void *x,const void *y) {
    Small a=*(const Small *)x,b=*(const Small *)y;
    return (a>b)-(a<b);
}

static Word seed=UINT64_C(191746299);
static Word next(void) {
    seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return seed ^ (seed >> 17);
}

static size_t runs, fallbacks, rejected;
static void checked(size_t n, size_t room, int error, int fail, Word result) {
    clean();
    int alloc=!error && n>1;
    int failed_alloc=alloc && fail;
    require(attempts==(size_t)alloc && releases==(size_t)(alloc && !fail));
    Word status=error ? 34 : failed_alloc && room<n ? 12 : 0;
    require(result==status);
    ++runs;
    if(result) ++rejected;
    else if(failed_alloc) ++fallbacks;
}

static void ranked(size_t n, size_t room, int missing, int fail) {
    Word v[269], backup[269], work[269], old[269];
    size_t rank[31];
    Record ref[259];
    Byte bytes[133], shadow[133];
    memset(bytes,0xa9,sizeof bytes);
    for(size_t i=0;i<31;i++){
        rank[i]=(next()%4)*UINT32_C(0x55000000);
        for(size_t j=0;j<4;j++) bytes[5+i*4+j]=(Byte)(rank[i]>>(8*j));
    }
    for(size_t i=0;i<269;i++){v[i]=next();work[i]=next();}
    for(size_t i=0;i<n;i++){
        size_t k=next()%31;
        v[3+i]=((Word)k<<32)|i;
        ref[i]=(Record){rank[k],v[3+i]};
    }
    if(missing) v[3+n/2]=UINT64_MAX;
    memcpy(backup,v,sizeof v);
    memcpy(old,work,sizeof old);
    memcpy(shadow,bytes,sizeof bytes);
    reset(fail);
    Word code=by_rank(bytes+5,127,v+3,n,room?work+1:NULL,room);
    if(!code) {
        qsort(ref,n,sizeof(Record),ordered);
        for(size_t i=0;i<n;i++) backup[3+i]=ref[i].value;
        if(fail && n>1) memcpy(old+1,work+1,n*sizeof(Word));
    }
    require(!memcmp(v,backup,sizeof v) && !memcmp(bytes,shadow,sizeof bytes));
    require(!memcmp(work,old,sizeof old));
    checked(n,room,missing,fail,code);
}

static void short_keys(size_t n,size_t room,int fail) {
    Small v[269], ref[269], work[269], old[269];
    for(size_t i=0;i<269;i++){v[i]=(Small)next();work[i]=(Small)next();}
    memcpy(ref,v,sizeof v);
    memcpy(old,work,sizeof old);
    reset(fail);
    Word code=numbers(NULL,0,v+2,n,room?work+1:NULL,room);
    if(!code){
        qsort(ref+2,n,sizeof(Small),numeric);
        if(fail && n>1) memcpy(old+1,work+1,n*sizeof(Small));
    }
    require(!memcmp(v,ref,sizeof v) && !memcmp(work,old,sizeof old));
    checked(n,room,0,fail,code);
}

int main(void) {
    for(size_t n=0;n<259;n++){
        size_t rooms[]={0,n?n-1:0,n,n+7};
        for(size_t j=0;j<4;j++) for(int fail=0;fail<2;fail++) {
            short_keys(n,rooms[j],fail);
            ranked(n,rooms[j],0,fail);
            if(n) ranked(n,rooms[j],1,fail);
        }
    }
    printf("sorting with temporary storage %zu cases, %zu fallbacks, %zu refusals\n",runs,fallbacks,rejected);
    return 0;
}
