#include "host.h"

typedef uint64_t W;
typedef struct{W n,error;} Status;
Status nested(W);
Status deep(W);
Status tiny(W);
Status groups(const W*,W,W*,W);
W exchange_bytes(uint8_t*,W,W,W);

static W histories;

static W label(W n) {
    return 3005010+5*n;
}

static void verify(Status (*fn)(W),W n,W value,W expected) {
    reset(0);
    Status a=fn(n);
    require(a.error==0 && a.n==value && attempts==expected);
    ++histories;
    clean();
    for(size_t fail=1;fail<=expected;++fail) {
        reset(fail);
        a=fn(n);
        require(a.n==0 && a.error==12 && attempts==fail);
        clean();
        ++histories;
    }
}

static void table(void){
    W input[2048], out[512], wanted[512], original[512];
    for(size_t i=0;i<512;++i)original[i]=wanted[i]=UINT64_MAX-i;
    size_t s=0, counted=3;
    for(W i=0;i<21;++i){
        input[s++]=0;
        input[s++]=i;
        input[s++]=0;
        counted+=1+(i+2>8)+(i+2>16);
        for(W j=0;j<i+2;++j) {
            input[s++]=1;
            input[s++]=i;
            input[s++]=i*1000+j;
        }
    }
    input[s++]=2; input[s++]=8; input[s++]=9;
    input[s++]=3; input[s++]=1; input[s++]=0;
    input[s++]=0; input[s++]=76; input[s++]=0;
    input[s++]=1; input[s++]=20; input[s++]=77;
    ++counted;
    size_t n=0;
    for(W i=0;i<20;++i) {
        W tag=i==1?20:i==8?9:i==9?8:i;
        wanted[n++]=tag;
        wanted[n++]=tag+2;
        for(W j=0;j<tag+2;++j) wanted[n++]=tag*1000+j;
    }
    wanted[n++]=76; wanted[n++]=1; wanted[n++]=77;
    for(size_t fail=0;fail<=counted;++fail) {
        reset(fail);
        memcpy(out,original,sizeof out);
        Status a=groups(input,s,out,512);
        if(!fail) {
            require(a.n==n && a.error==0 && attempts==counted);
            require(!memcmp(wanted,out,sizeof out));
            require(moved>0 && releases==23);
        } else {
            require(!a.n && a.error==12 && attempts==fail);
            require(!memcmp(original,out,sizeof out));
        }
        clean();
        ++histories;
    }
    W extra[]={4,UINT64_MAX,UINT64_MAX};
    memcpy(input+s,extra,sizeof extra);
    for(size_t error=0;error<2;++error){
        reset(0);
        memcpy(out,original,sizeof out);
        Status a=groups(input,s+error*3,out,n-1);
        require(!a.n && a.error==(error?22:28) && attempts==counted);
        require(!memcmp(out,original,sizeof out));
        clean();
        ++histories;
    }
}

int main(void){
    for(W n=1;n<=252;++n) {
        verify(nested,n,7*label(n+3)+2*label(n+1)+3*label(n+2),11);
        require(releases==10 && failed_unchanged==112);
    }
    verify(deep,0,0,1);
    verify(deep,96,1,97);
    verify(tiny,65007,65007,1);
    uint8_t words[]={3,4,5};
    require(!exchange_bytes(words,3,0,2) && words[0]==5 && words[2]==3);
    require(!exchange_bytes(words,3,1,1) && words[1]==4);
    require(exchange_bytes(words,3,0,3)==34 && words[0]==5);
    table();
    printf("%llu nested ownership and allocation histories\n",(unsigned long long)histories);
    return 0;
}
