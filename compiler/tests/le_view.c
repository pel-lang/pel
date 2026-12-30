typedef struct { W value, error; } Result;
Result observe(const uint8_t *, W, W, W);
Result sample(const uint8_t *, W, W, W);
Result local(W);
Result owned(W);
Result literal(W);
W recover(const uint8_t *, W);
W change(uint8_t *, W, W, W);

static const void *expected;
static W calls, allocations, releases;

void *pel_realloc(void *p, size_t n) {
    ++allocations;
    if (allocations==2) return NULL;
    return realloc(p,n);
}

void pel_free(void *p) {
    ++releases;
    free(p);
}

W inspect_words(const uint32_t *p, W n) {
    if (p!=expected || (n==0)!=(p==NULL)) _Exit(10);
    ++calls;
    return n;
}

static int wrong(Result r, W value, W error) {
    return r.error!=error || (!error && r.value!=value);
}

static int sliced(uint8_t *p, W n, W start, W end) {
    W bytes=end-start;
    W error=start>end || end>n ? 34 : bytes && ((start|bytes)&3) ? 22 : 0;
    expected=bytes && !error ? p+start : NULL;
    calls=0;
    if (wrong(observe(p,n,start,end),bytes/4,error) || calls!=!error) return 1;
    if (n==0) return 0;
    p[0]=5;
    p[1]=41;
    return change(p,n,start,end)!=error || p[0]!=99 || p[1]!=(error?41:bytes/4);
}

int main(void) {
    _Alignas(8) uint8_t b[160];
    for (W j=0; j<sizeof(b); ++j) b[j]=(uint8_t)(73*j+91);
    for (W width=1; width<=8; width*=2) {
        for (W off=0; off<16; ++off) {
            for (W n=0; n<=128; ++n) {
                int invalid=n && (off%width || n%width);
                if (width==2 && recover(b+off,n)!=(invalid?1022:n/2)) return 1;
                for (W i=0; i<=n/width; ++i) {
                    W value=0;
                    W error=invalid?22:i==n/width?34:0;
                    if (!error)
                        for (W j=0; j<width; ++j)
                            value|=(W)b[off+width*i+j]<<(8*j);
                    if (wrong(sample(b+off,n,width,i),value,error)) return 2;
                }
            }
        }
    }
    if (sliced(NULL,0,0,0) || sliced(b,127,0,UINT64_MAX)) return 3;
    for (W lo=0; lo<=20; ++lo)
        for (W hi=0; hi<=130; ++hi)
            if (sliced(b,127,lo,hi)) return 4;
    const W value=0xfe783456efdac975;
    if (wrong(local(value),value,0)) return 5;
    if (wrong(literal(1),0x6867666564636261,0) || wrong(literal(0),3,0)) return 6;
    if (wrong(literal(2),0,22) || wrong(literal(3),0,22)) return 11;
    if (wrong(literal(4),0x6261,0) || wrong(literal(5),0,22)) return 12;
    if (wrong(literal(6),0x6867666564636261,0)) return 13;
    if (allocations || releases) return 7;
    if (wrong(owned(value),value,0) || allocations!=1 || releases!=1) return 8;
    if (wrong(owned(value),0,12) || allocations!=2 || releases!=1) return 9;
    return 0;
}
