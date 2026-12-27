#include "host.h"
typedef uint64_t W;
typedef struct{W n,error;} Status;
Status matrix(W);

int main(void) {
    W total=0;
    for(W n=0;n<40;++n){
        W expect=0;
        for(W i=0;i<n;++i)for(W j=0;j<=i;++j)expect+=i+j+70000;
        reset(0);
        Status a=matrix(n);
        require(a.n==expect && !a.error);
        size_t count=attempts;
        ++total;
        clean();
        for(size_t f=1;f<=count;++f) {
            reset(f);
            Status b=matrix(n);
            require(!b.n && b.error==12 && attempts==f);
            ++total;
            clean();
        }
    }
    printf("%llu nested generic histories\n",(unsigned long long)total);
    return 0;
}
