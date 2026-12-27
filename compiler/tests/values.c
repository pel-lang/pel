#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { uint64_t value, error; } Pair;
extern Pair stamp(uint8_t *, size_t, uint64_t);
extern Pair literal(uint64_t);
extern uint64_t shadow(uint64_t);

static void expect(Pair result, uint64_t value, uint64_t error) {
    assert(result.value == value && result.error == error);
}

int main(void) {
    uint8_t data[16];
    memset(data,0x19,sizeof data);
    expect(stamp(data+1,4,0),0,22);
    expect(stamp(data+1,5,256),0,34);
    for (size_t i = 0; i < sizeof data; i++) assert(data[i] == 0x19);
    expect(stamp(data+1,5,UINT64_MAX),5,0);
    assert(!memcmp(data,"\x19\xa1\x1c\x02\x01\xfe\x19",7));
    expect(stamp(data+1,6,255),5,0);
    assert(!memcmp(data,"\x19\xa1\x1c\x02\x01\xff\x19",7));
    expect(literal(0),UINT64_MAX,0);
    expect(literal(1),0,75);
    expect(literal(2),0,34);
    assert(shadow(0)==20 && shadow(3)==23 && shadow(5)==15);
    puts("named constants, width checks and lexical scopes passed");
    return 0;
}
