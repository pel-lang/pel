#include <string.h>

W encode(uint8_t *, W, const uint32_t *, W, W, W, W);
W decode(uint32_t *, W, const uint8_t *, W, W, W, W);
W paint(uint8_t *, W, W, W);
W shift(uint8_t *, W, W, W, W, W);

static int codec(W prefix, W lo, W end) {
    uint32_t samples[61], decoded[61], wanted[61];
    uint8_t bytes[240], encoded[240], expected[240];
    for (W i=0; i<61; ++i) {
        samples[i]=(uint32_t)(i*0x1038753d+0xdfec7041);
        decoded[i]=wanted[i]=0xba8abb1e;
    }
    for (W i=0; i<240; ++i) {
        bytes[i]=(uint8_t)(i*43+13);
        encoded[i]=expected[i]=0xda;
    }
    W error=0;
    for (W i=lo; i<end; ++i) {
        if (i>(UINT64_MAX-prefix)/4) { error=75; break; }
        W at=prefix+4*i;
        if (at>229-4 || i+1>=52) { error=34; break; }
        wanted[i+1]=0;
        for (W j=0; j<4; ++j) {
            expected[at+j]=(uint8_t)(samples[i+1]>>(8*j));
            wanted[i+1]|=(uint32_t)bytes[at+j]<<(8*j);
        }
    }
    return encode(encoded,229,samples,52,prefix,lo,end)!=error ||
           decode(decoded,52,bytes,229,prefix,lo,end)!=error ||
           memcmp(encoded,expected,sizeof(encoded)) || memcmp(decoded,wanted,sizeof(decoded));
}

static int alias(W from, W to, W lo, W end) {
    uint8_t data[174], expected[174], cell[8];
    for (W i=0; i<174; ++i) data[i]=expected[i]=(uint8_t)(i*57+23);
    W error=0;
    for (W i=lo; i<end; ++i) {
        if (i>(UINT64_MAX-to)/8 || i>(UINT64_MAX-from)/8) { error=75; break; }
        W src=from+8*i, dst=to+8*i;
        if (src>165-8 || dst>165-8) { error=34; break; }
        memcpy(cell,expected+src,8);
        memcpy(expected+dst,cell,8);
    }
    return shift(data,165,from,to,lo,end)!=error || memcmp(data,expected,sizeof(data));
}

int main(void) {
    for (W prefix=0; prefix<50; ++prefix)
        for (W end=0; end<64; ++end)
            if (codec(prefix,end%5,end)) return 1;
    if (codec(5,0,UINT64_MAX) || codec(UINT64_MAX,1,12) ||
        codec(UINT64_MAX,0,16) || codec(0,UINT64_MAX/4+1,UINT64_MAX)) return 2;
    for (W from=0; from<=40; from+=5)
        for (W to=0; to<=40; ++to)
            for (W end=0; end<24; ++end)
                if (alias(from,to,end%3,end)) return 3;
    if (alias(0,UINT64_MAX,1,9) || alias(UINT64_MAX,0,1,9) ||
        alias(53,5,0,UINT64_MAX) || alias(0,32,UINT64_MAX/8+1,UINT64_MAX)) return 4;
    for (W n=0; n<90; ++n) {
        uint8_t b[154]={0};
        if (paint(b+1,149,n,0x873d)!=(n>74?34:0)) return 5;
        for (W i=0; i<154; ++i)
            if (b[i]!=(i>0 && i<=2*n && i<=148?(i%2?0x3d:0x87):0)) return 6;
    }
    return 0;
}
