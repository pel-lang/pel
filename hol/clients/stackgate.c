#include "stackgate.h"

static int pel_main(void) {
    volatile size_t guard[24];
    size_t digits[16];
    for (size_t j = 0; j < 24; ++j) guard[j] = SIZE_MAX - j;
    for (size_t pos = 0; pos < 16; ++pos) {
        for (size_t val = 0; val <= 255; ++val) {
            for (size_t j = 0; j < 16; ++j) digits[j] = j == pos ? val : 0;
            size_t a = digits[0], b = digits[1], c = digits[2], d = digits[3];
            size_t e = digits[4], f = digits[5], g = digits[6], h = digits[7];
            size_t i = digits[8], j = digits[9], k = digits[10], l = digits[11];
            size_t m = digits[12], n = digits[13], o = digits[14], p = digits[15];
            if (stackgate_stripe(a,b,c,d,e,f,g,h,i) != (pos < 9 ? (pos + 1)*val : 0)) return 1;
            size_t expected = pos < 7 ? pos + 1 : pos <= 8 ? 17 : 16 - pos;
            if (stackgate_exchange(a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p) != expected*val) return 2;
        }
    }
    const size_t edge[] = {0, 1, 255, 256, 0xffffffff, (size_t)1 << 63, SIZE_MAX};
    for (size_t i = 0; i < 7; ++i) {
        for (size_t j = 0; j < 7; ++j) {
            size_t a = edge[i], b = edge[j];
            if (stackgate_border(0,1,2,3,4,5,a,b,a,~b) != b) return 3;
            if (stackgate_border(0,1,2,3,4,5,a,b,~a,~b) != ~b) return 4;
            if (stackgate_adjust(a,b) != (a < b ? a : b)) return 5;
            for (size_t k = 0; k < 7; ++k) {
                size_t c = edge[k];
                size_t got = stackgate_offset(a,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,b,17,c,~a);
                if (got != (b <= a ? b : (~a < c ? ~a : c))) return 6;
            }
        }
    }
    for (size_t j = 0; j < 24; ++j) if (guard[j] != SIZE_MAX - j) return 7;
    return 0;
}

#include "pel_main.h"
