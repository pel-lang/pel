#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <unistd.h>

extern W trade(W, W);

static int fail, starts, joins;
static pthread_t parent;
static int pipes[2][2];

W pel_host_exchange(W side, W value) {
    W got;
    assert(!fail && side < 2);
    assert(!!pthread_equal(parent, pthread_self()) == side);
    assert(write(pipes[side][1], &value, sizeof value) == sizeof value);
    assert(read(pipes[!side][0], &got, sizeof got) == sizeof got);
    return got;
}

int launch(pthread_t *thread, const pthread_attr_t *attrs, void *(*start)(void *), void *args) {
    starts++;
    if (fail) return EAGAIN;
    return pthread_create(thread, attrs, start, args);
}

int finish(pthread_t thread, void **value) {
    joins++;
    return pthread_join(thread, value);
}

int main(void) {
    alarm(10);
    parent = pthread_self();
    assert(pipe(pipes[0]) == 0 && pipe(pipes[1]) == 0);
    fail = 1;
    assert(trade(4, 7) == EAGAIN);
    assert(starts == 1 && joins == 0);
    fail = 0;
    assert(trade(0, 0) == 0);
    assert(trade(33, 11) == 33);
    assert(trade(0, UINT64_MAX) == UINT64_MAX);
    assert(starts == 4 && joins == 3);
    return 0;
}
