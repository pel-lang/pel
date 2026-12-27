#include "host.h"
typedef uint64_t W;
typedef struct{W n,error;} Status;
extern Status order(W);
extern Status loop_owners(W);
extern Status pass_owners(W);

static size_t cases;

static void run(Status (*fn)(W),W input,W n,W error){
    reset(0);
    Status a=fn(input);
    require(a.n==n && a.error==error);
    size_t tries=attempts;
    clean();
    if(fn==order) {
        require(tries==2 && releases==2);
        require(sizes[0]==37 && sizes[1]==61);
        require(release_order[0]==61 && release_order[1]==37);
    }
    if(fn==loop_owners){
        require(tries==input+6+!input);
        require(high<=23);
    }
    ++cases;
    for(size_t i=1;i<=tries;++i) {
        reset(i);
        Status b=fn(input);
        require(!b.n && b.error==12 && attempts==i);
        clean();
        if(fn==order && i==2)require(releases==1 && release_order[0]==37);
        ++cases;
    }
}

int main(void){
    run(order,0,98,0);
    run(order,39,0,39);
    for(W i=0;i<72;++i){
        run(loop_owners,i,i+15,0);
        run(pass_owners,i,i*(i?i-1:0)/2+9,0);
    }
    printf("%zu value transfer, propagation and unwind histories\n",cases);
}
