#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>

typedef struct {uint64_t value, error;} Pair;
extern Pair replace_half(uint16_t *,size_t,uint64_t,uint64_t);
extern Pair replace_int(uint32_t *,size_t,uint64_t,uint64_t);
extern Pair storage(uint64_t);

static void match(Pair p,uint64_t v,uint64_t e) {
    if(p.value!=v||p.error!=e)abort();
}

int main(void) {
    uint16_t half[4]={7,8,9,10};
    uint32_t word[4]={3,4,5,6};
    match(replace_half(half,4,1,65535),65535,0);
    match(replace_int(word,4,1,4294967295),4294967295,0);
    match(replace_half(half,4,1,65536),0,34);
    match(replace_int(word,4,1,4294967296),0,34);
    match(replace_half(half,4,4,1),0,34);
    match(replace_int(word,4,4,2),0,34);
    if(half[0]!=7||half[1]!=65535||half[2]!=9||half[3]!=10)abort();
    if(word[0]!=3||word[1]!=4294967295||word[2]!=5||word[3]!=6)abort();
    match(storage(65535),196606,0);
    match(storage(65536),0,34);
    puts("integer widths passed");
    return 0;
}
