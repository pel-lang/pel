#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t U;
typedef struct { U value, error; } Result;
typedef struct { uint8_t tag; uint32_t lot; uint16_t end; } Code;
typedef struct { uint16_t k; Code who; U when; uint8_t status; } Ticket;
_Static_assert(sizeof(Code)==12 && sizeof(Ticket)==32, "element stride");
_Static_assert(offsetof(Ticket,who)==4 && offsetof(Ticket,when)==16 && offsetof(Ticket,status)==24,"nested offsets");
extern Result unstable(U);
extern Result append_spans(U);
extern Result update(Ticket *,U,U,U,U);
extern Result zero_tickets(U);

static void equal(Result result,U value,U error) {
    assert(result.error==error && result.value==value);
}

int main(void) {
    equal(unstable(0),777,0);
    equal(unstable(1),888,0);
    equal(unstable(2),0,34);
    equal(unstable(UINT64_MAX),0,34);
    equal(zero_tickets(UINT64_MAX/32+1),0,75);
    equal(zero_tickets(INT64_MAX/32+1),0,75);
    U ntests=0;
    for(U n=0;n<4100;n+=n<258 ? 1 : 97) {
        U total=n*n+n;
        for(U i=0;i<n;i++)total+=i&255;
        equal(append_spans(n),total,0);
        equal(zero_tickets(n),n?99:0,0);
        ntests+=2;
    }
    Ticket data[15],ref[15];
    for(U len=0;len<=10;len++)for(U i=0;i<12;i++)for(U j=0;j<12;j++)for(U k=65534;k<65538;k++) {
        for(U m=0;m<sizeof(data);m++)((uint8_t*)data)[m]=(uint8_t)(m*67+i*97+j*13);
        for(U m=0;m<15;m++)data[m].when=m*73+7;
        memcpy(ref,data,sizeof data);
        Result got=update(data+2,len,i,j,k);
        if(i>=len || j>=len) {
            equal(got,0,34);
        } else {
            Ticket *a=ref+2+i,*b=ref+2+j;
            b->k=a->k;
            b->who.tag=17;
            b->who.lot=a->who.lot;
            b->who.end=a->who.end;
            b->when=a->when;
            b->status=a->status;
            if(k>65535) {
                equal(got,0,34);
            } else {
                b->who.end=k;
                a->who.tag=b->who.tag;
                a->who.end=b->who.end;
                a->who.lot=123456;
                equal(got,b->when+b->status,0);
            }
        }
        assert(!memcmp(ref,data,sizeof data));
        ntests++;
    }
    printf("record storage passed %llu calls including all guards and padding\n",(unsigned long long)(ntests+6));
}
