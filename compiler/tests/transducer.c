#include <assert.h>
#include <setjmp.h>
#include <string.h>

typedef W Filter(uint8_t *, W);
extern Filter untag, printable, casefold, unsafe_adjust;
static Filter *filters[] = {untag, printable, casefold};

static void check(W op, W n) {
    uint8_t data[546], expected[546];
    W offset = 1 + n % 32;
    for (W i = 0; i < sizeof data; ++i) data[i] = i * 71 + n * 19;
    memcpy(expected, data, sizeof data);
    W count = 0;
    for (W i = offset; i < offset + n; ++i) {
        W b = data[i];
        if (op == 0 && b >= 160) expected[offset + count++] = b - 160;
        if (op == 1 && b <= 94) expected[offset + count++] = 32 + b;
        if (op == 2 && ((b >= 65 && b <= 90) || (b >= 97 && b <= 122)))
            expected[offset + count++] = b | 32;
    }
    assert(filters[op](data + offset, n) == count);
    assert(!memcmp(data, expected, sizeof data));
}

static sigjmp_buf checkpoint;
static void failed(int sig) {
    siglongjmp(checkpoint, sig);
}

int main(void) {
    for (W op = 0; op < sizeof filters / sizeof *filters; ++op) {
        assert(filters[op](NULL, 0) == 0);
        for (W n = 0; n <= 512; ++n) check(op, n);
    }
    static uint8_t bad[] = {255, 37, 224, 99};
    signal(SIGTRAP, failed);
    if (sigsetjmp(checkpoint, 1) == 0) {
        unsafe_adjust(bad, 4);
        return 1;
    }
    assert(!memcmp(bad, (uint8_t[]){37, 37, 224, 99}, 4));
}
