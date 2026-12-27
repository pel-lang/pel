#include "host.h"

typedef struct {
    uint64_t result, error;
} Pair;

extern Pair starts(const uint8_t *, size_t, uint64_t *,size_t);
extern Pair adjust(uint64_t);
extern Pair scope(uint64_t);
extern Pair borrow_slice(void);
extern uint64_t reverse(void);

static void pair(Pair p,uint64_t x,uint64_t status) {
    require(p.result==x && p.error==status);
    clean();
}

static void index_faults(void) {
    uint8_t bytes[33];
    uint64_t words[33];
    memset(bytes,10,sizeof bytes);
    for(size_t fail=0;fail<=4;fail++){
        for(size_t room=32;room<=33;room++){
            reset(fail);
            memset(words,0xff,sizeof words);
            Pair p=starts(bytes,33,words,room);
            size_t status=fail?12:room<33?28:0;
            pair(p,status?0:33,status);
            for(size_t i=0;i<33;i++)require(words[i]==(status?UINT64_MAX:32-i));
            require(attempts==(fail?fail:4));
            for(size_t i=0;i<attempts;i++)require(sizes[i]==(64u<<i));
            require(releases==(fail==1?0:1));
            if (fail>=2) require(failed_unchanged==release_order[0]);
            if (!fail)require(high==512 && moved==448);
            printf("index fail=%zu room=%zu attempts=%zu high=%zu moved=%zu live=%zu\n",fail,room,attempts,high,moved,live);
        }
    }
    reset(0);
    pair(starts(bytes,0,words,0),0,0);
    require(!attempts);
}

static void ownership_faults(void) {
    reset(0);
    pair(adjust(0),0,0);
    pair(adjust(UINT64_C(1)<<60),0,75);
    pair(adjust(UINT64_MAX),0,75);
    require(!attempts);
    reset(0);
    pair(borrow_slice(),180,0);
    require(attempts==2 && releases==1 && moved==4 && high==4096);
    reset(0);
    pair(scope(0),77,0);
    size_t count=attempts;
    require(count==6 && releases==4);
    require(release_order[0]==1 && release_order[1]==2 && release_order[2]==3 && release_order[3]==80);
    for(size_t fail=1;fail<=count;fail++){
        reset(fail);
        pair(scope(0),0,12);
        require(attempts==fail);
    }
    size_t codes[]={0,65,34,75,33,75,0,34,34,75,75,75,34,33,75};
    for(size_t i=1;i<sizeof codes/sizeof *codes;i++){
        reset(0);
        pair(scope(i),i==6?UINT64_C(1)<<63:0,codes[i]);
        require(releases==3);
        require(release_order[0]==1 && release_order[1]==2 && release_order[2]==24);
    }
    puts("ownership transfer, rollback, cleanup, overflow, alias and byte conversion passed");
}

static void stream_faults(void){
    memcpy(from,"\xff\nx\n",4);
    memset(from+4,0x61,145000);
    size_t errors[]={0,0,EIO,5,EPIPE,5,5};
    size_t count=0;
    for(int mode=0;mode<=6;mode++){
        reset(0);
        io_mode=mode;
        end=145004;
        read_size=mode==1?1:9000;
        write_size=mode==1?1:777;
        require(reverse()==errors[mode]);
        clean();
        if(mode<2) {
            require(written==end+1);
            for(size_t i=0;i<145000;i++)require(to[i]=='a');
            require(!memcmp(to+145000,"\nx\n\xff\n",5));
            count=attempts;
        }
        if (mode==2 || mode==3)require(written==0);
        if (mode==4)require(written==write_size);
        printf("stream mode=%d reads=%zu writes=%zu high=%zu moved=%zu\n",mode,reads,writes,high,moved);
    }
    require(count>10 && count<80);
    for(size_t fail=1;fail<=count;fail++){
        reset(fail);
        end=145004;
        require(reverse()==12 && attempts==fail && written==0);
        clean();
    }
    printf("stream rollback through %zu acquisition events passed\n",count);
}

int main(void){
    index_faults();
    ownership_faults();
    stream_faults();
    return 0;
}
