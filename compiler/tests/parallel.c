#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <unistd.h>

extern W paired(W, W);
typedef struct { W value, code; } Reading;
typedef struct { W total, code, visits; } Tally;

static int mode, started, joined;
static int arrived;
static pthread_t parent;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;

static void rendezvous(int left) {
    if (mode == 1) {
        assert(pthread_equal(parent, pthread_self()));
        assert(arrived == (left ? 0 : 1));
        arrived++;
        return;
    }
    assert(!!pthread_equal(parent, pthread_self()) == !left);
    assert(!pthread_mutex_lock(&lock));
    ++arrived;
    assert(!pthread_cond_broadcast(&ready));
    while (arrived != 2) assert(!pthread_cond_wait(&ready, &lock));
    assert(!pthread_mutex_unlock(&lock));
}

W checked_measure(Reading *a) {
    rendezvous(1);
    ++a->value;
    return a->code;
}

W checked_record(Tally *b) {
    rendezvous(0);
    b->total += 7;
    ++b->visits;
    return b->code;
}

int checked_create(pthread_t *t, const pthread_attr_t *att, void *(*entry)(void *), void *arg) {
    ++started;
    assert(!att);
    if (mode == 1) return EAGAIN;
    return pthread_create(t, att, entry, arg);
}

int checked_join(pthread_t t, void **result) {
    ++joined;
    assert(!result);
    assert(!pthread_join(t, result));
    return mode == 2 ? EINVAL : 0;
}

int main(void) {
    alarm(10);
    parent = pthread_self();
    W codes[] = {0, 1, 19, 1234, UINT64_MAX};
    for (mode = 0; mode < 2; ++mode) {
        for (int i = 0; i != 5; ++i) {
            for (int j = 0; j != 5; ++j) {
                arrived = started = joined = 0;
                W result = paired(codes[i], codes[j]);
                assert(result == (codes[i] ? codes[i] : codes[j]));
                assert(arrived == 2 && started == 1 && joined == !mode);
            }
        }
    }
    mode = 2;
    arrived = 0;
    signal(SIGTRAP, trapped);
    paired(0, 0);
    return 1;
}
