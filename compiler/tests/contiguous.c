#include <string.h>

W within(uint8_t *, W, W, W, W, W);
W write_half(uint16_t *, W, W, W);
W clear_words(W *, W, W, W);
W extract(const uint32_t *, W, uint32_t *, W, W, W);
W adjust(uint8_t *, W, W);

static int shift(W from, W to, W low, W high) {
    uint8_t data[173], want[173];
    for (W i=0; i<173; ++i) data[i]=want[i]=(uint8_t)(i*67+11);
    W error=0;
    for (W i=low; i<high; ++i) {
        if (i>UINT64_MAX-to || i>UINT64_MAX-from) { error=75; break; }
        if (i+from>=155 || i+to>=155) { error=34; break; }
        want[3+i+to]=want[3+i+from];
    }
    return within(data+3,155,from,to,low,high)!=error || memcmp(data,want,sizeof(data));
}

int main(void) {
    for (W from=0; from<=40; from+=5)
        for (W to=0; to<=40; ++to)
            for (W high=0; high<=169; ++high)
                if (shift(from,to,high%7,high)) return 1;
    if (shift(0,UINT64_MAX,1,70) || shift(UINT64_MAX,5,1,70) || shift(0,0,0,UINT64_MAX)) return 2;
    for (W n=0; n<=130; ++n) {
        uint16_t half[131]={0};
        W words[131];
        uint32_t src[131], dst[131]={0};
        uint8_t bytes[131]={0};
        for (W i=0; i<131; ++i) { words[i]=i+1; src[i]=(uint32_t)(i+33); }
        if (clear_words(words,121,3,n)!=(n>121?34:0)) return 3;
        if (write_half(half,113,n,0x947b)!=(n>113?34:0)) return 4;
        if (extract(src,117,dst,126,5,n)!=(n>112?34:0)) return 5;
        bytes[77]=255;
        if (adjust(bytes,131,n)!=(n>77?34:0)) return 6;
        for (W i=0; i<131; ++i) {
            if (words[i]!=(i>=3 && i<n && i<121?0:i+1)) return 7;
            if (half[i]!=(i<n && i<113?0x947b:0)) return 8;
            if (dst[i]!=(i<n && i<112?src[i+5]:0)) return 9;
            if (bytes[i]!=(i==77?255:i<n && i<77)) return 10;
        }
    }
    return 0;
}
