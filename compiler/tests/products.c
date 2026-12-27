#define main old_suite
#include "faults.c"
#undef main
extern Pair catalog_probe(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t);
extern Pair make_fail(uint64_t);
extern Pair borrow_again(uint64_t);
extern Pair indexed(uint64_t);

static size_t records(uint8_t *payload,size_t n) {
    size_t at=0;
    for (size_t i=0;i<n;i++){
        memset(payload+at,0,17);
        payload[at+1]=3;
        payload[at+5]=5;
        at+=17;
        for (size_t k=0;k<8;k++)payload[at++]=(uint8_t)(k+1);
    }
    return at;
}

int main(void) {
    uint8_t a[8000],b[8000],ac[8000],bc[8000];
    size_t n=records(a,15),m=records(b,231);
    b[m]=5;
    memcpy(ac,a,n);
    memcpy(bc,b,m+1);
    size_t runs=0;
    uint64_t value=1+1+2+3+2*(4+5+6+7+8);
    for (size_t mode=0;mode<6;mode++){
        size_t attempts_needed=0;
        size_t before=mode==4?n-1:n, extra=mode==5?m+1:m;
        size_t index=mode==1?15:mode==2?245:mode==3?246:0;
        for(size_t fail=0;fail<=attempts_needed;fail++){
            reset(fail);
            uint64_t status=fail?12:mode>=4?1:mode==3?2:0;
            uint64_t want=status?0:mode==0?2*value:value;
            pair(catalog_probe(a,before,b,extra,index),want,status);
            if (!fail)attempts_needed=attempts;
            require(attempts_needed>=6);
            require(attempts==(fail?fail:attempts_needed));
            require(releases<=2);
            if(!fail)require(releases==2);
            require(memcmp(a,ac,n)==0 && memcmp(b,bc,m+1)==0);
            runs++;
        }
        printf("catalog mode=%zu allocation sites=%zu\n",mode,attempts_needed);
    }
    for(size_t mode=0;mode<4;mode++) {
        size_t limit=0;
        for(size_t fail=0;fail<=limit;fail++){
            reset(fail);
            Pair p=make_fail(mode);
            pair(p,fail||mode?0:2,fail?12:mode==1?13:mode==2?34:mode==3?18:0);
            if(!fail)limit=attempts;
            require(limit==2);
            if(!fail)require(releases==2);
            runs++;
        }
    }
    for(size_t i=0;i<=4;i++){
        reset(0);
        pair(borrow_again(i),i<4?25:0,i<4?0:34);
        reset(0);
        pair(indexed(i),i<4?i+3:0,i<4?0:34);
        runs+=2;
    }
    printf("aggregate and return tests passed %zu histories\n",runs);
    return 0;
}
