#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef uint64_t U;
typedef struct { U value, err; } Result;
typedef struct { uint8_t key; uint16_t seq; uint8_t group; } Code;
typedef struct { U saved; Code data; uint8_t active; U count; } Entry;

_Static_assert(sizeof(Entry)==24 && offsetof(Entry,active)==14, "entry");
extern U trigger(const U *,U);
extern Result evaluation(U);
extern Result project_entry(Entry *, U, U);

static void equal(Result actual, U value, U err) {
    if(actual.value!=value || actual.err!=err)
        fprintf(stderr,"%llu,%llu versus %llu,%llu\n",
          (unsigned long long)actual.value, (unsigned long long)actual.err,
          (unsigned long long)value, (unsigned long long)err);
    assert(actual.value==value && actual.err==err);
}

int main(void) {
    equal(evaluation(0),191,0);
    equal(evaluation(1),75,0);
    equal(evaluation(2),366,0);
    equal(project_entry(NULL,0,29),0,34);
    for(U i=3;i<=260;i++){
        U error=i>255?34:i==14?39:0;
        equal(evaluation(i),error?0:357+i,error);
        Entry item={5,{11,300,7},12,31};
        equal(project_entry(&item,1,i),error?0:357+i,error);
        assert(item.saved==5 && item.count==31 && item.active==12);
        assert(item.data.seq==300 && item.data.key==(i>255?11:i));
        assert(item.data.group==(error?7:9));
    }
    const U data[]={23,36,45};
    assert(trigger(NULL,0)==5);
    for(U i=0;i<3;i++) assert(trigger(data,i+1)==data[i]);
    puts("524 record calls and observable state after exits");
    return 0;
}
