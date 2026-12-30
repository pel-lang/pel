#include <assert.h>
#include <errno.h>
#include <string.h>

typedef struct { W result, status; } Reply;
W fresh(W, W, W *, W);
W dead(W);
Reply relay(W);

static W writes;
W pel_read(W fd, uint8_t *data, W n) {
    assert(n == 33);
    for (W i = 0; i < n; ++i) assert(!data[i]);
    memset(data, 0xcd, n);
    if (fd > n) {
        errno = 9;
        return UINT64_MAX;
    }
    return fd;
}

W pel_write(W fd, const uint8_t *data, W n) {
    assert(fd == 5 && n <= 33);
    ++writes;
    for (W i = 0; i < n; ++i) assert(data[i] == 0xcd);
    return n;
}

int main(void) {
    for (W i = 0; i < 256; ++i) {
        W out[7] = {0};
        W status = fresh(i, i, out + 1, 5);
        assert(dead(i) == i && status == (i >= 244 ? 34 : 0));
        if (status) {
            for (W j = 0; j < 7; ++j) assert(!out[j]);
        } else {
            assert(!out[0] && !out[6]);
            assert(out[1] == i && out[2] == i + 1 && out[3] == i + 256);
            assert(out[4] == i + 65536);
            assert(out[5] == (i == 243 ? i : i + (UINT64_C(1) << 32)));
        }
        W count = i % 35;
        writes = 0;
        Reply r = relay(count);
        assert(r.status == (count > 33 ? 9 : 0));
        assert(r.result == (count > 33 ? 0 : count));
        assert(writes == (count <= 33));
    }
    return 0;
}
