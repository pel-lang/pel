#include "host.h"

uint64_t exercise(uint64_t,uint64_t);

static uint64_t base;

void observe(uint64_t count) {
    require(live==base+count);
}

int main(void) {
    for (uint64_t n=0;n<17;n++) {
        base=n ? 2 : 0;
        for (uint64_t keep=0;keep<=n+1;keep++) {
            reset(0);
            require(exercise(n,keep)==0);
            require(attempts==n+base);
            for (uint64_t j=0;j<n;j++) require(release_order[j]==n-j);
            clean();
        }
        for (uint64_t f=1;f<=n+base;f++) {
            reset(f);
            require(exercise(n,n/2)==12);
            require(attempts==f);
            clean();
        }
    }
    return 0;
}
