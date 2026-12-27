#include "host.h"

typedef struct {
    size_t start, size;
} Span;

extern uint64_t sort_all(void);
extern uint64_t sort_unique(void);
extern uint64_t sort_spans(const uint8_t *, size_t, Span *, size_t);

static const uint8_t data[] = "z\n\nx\nalpha\n\na\nalpha\n\xff\nx\nz\nz\n\0\n\x7f\n\0\n\nzz\na\nalpha";
static const uint8_t all[] = "\n\n\n\0\n\0\na\na\nalpha\nalpha\nalpha\nx\nx\nz\nz\nz\nzz\n\x7f\n\xff\n";
static const uint8_t once[] = "\n\0\na\nalpha\nx\nz\nzz\n\x7f\n\xff\n";
static const size_t offsets[] = {2,11,34,28,32,12,38,5,14,40,3,22,0,24,26,35,30,20};

static void stable(void) {
    Span rows[20];
    size_t start=0, count=0;
    for(size_t k=0;k<sizeof(data);k++) {
        if (k+1==sizeof(data)||data[k]==10) {
            rows[count++]=(Span){start,k-start};
            start=k+1;
        }
    }
    require(count==sizeof offsets/sizeof offsets[0]);
    Span initial[20];
    memcpy(initial,rows,count*sizeof(*rows));
    reset(1);
    require(sort_spans(data,sizeof(data)-1,rows,count)==12 && !memcmp(initial,rows,count*sizeof(*rows)));
    clean();
    reset(0);
    require(!sort_spans(data,sizeof(data)-1,rows,count));
    clean();
    for(size_t k=0;k<count;k++) {
        require(rows[k].start==offsets[k]);
        size_t n=0;
        while(n+offsets[k]+1<sizeof(data) && data[n+offsets[k]]!=10)n++;
        require(rows[k].size==n);
    }
}

static size_t exercise(uint64_t (*sort)(void),const uint8_t *expect,size_t want,size_t count,size_t step) {
    size_t tested=0;
    static const int errors[]={0,0,EIO,5,EPIPE,5,5};
    for(int mode=0;mode<=6;mode++){
        size_t points=0;
        for(size_t fall=0;fall<=points;fall++){
            reset(fall);
            read_size=step;
            write_size=3;
            io_mode=mode;
            end=count;
            uint64_t status=sort();
            clean();
            if(!fall) {
                require(status==(uint64_t)errors[mode]);
                if (mode==4)require(first_write>0 && first_write<=write_size && writes==2);
                require(written==(mode<2 ? want : mode==4?first_write:0u));
                require(!memcmp(to,expect,written));
                points=attempts;
                if(!mode)printf("input=%zu output=%zu requested=%zu high=%zu moved=%zu\n",count,want,points,high,moved);
            } else {
                require(status==12 && attempts==fall && !written);
            }
            tested++;
        }
    }
    return tested;
}

int main(void){
    stable();
    size_t count=0;
    memcpy(from,data,sizeof(data)-1);
    count+=exercise(sort_all,all,sizeof(all)-1,sizeof(data)-1,7);
    count+=exercise(sort_unique,once,sizeof(once)-1,sizeof(data)-1,7);
    size_t len=145000;
    memcpy(from,"z\n\nx\n",5);
    memset(from+5,'p',len);
    static uint8_t expect[150000];
    expect[0]=10;
    memset(expect+1,'p',len);
    memcpy(expect+1+len,"\nx\nz\n",5);
    count+=exercise(sort_all,expect,len+6,len+5,9500);
    count+=exercise(sort_unique,expect,len+6,len+5,9500);
    printf("18 stable spans, %zu stream and allocation histories\n",count);
}
