#include "pel_atomic.h"

extern pel_atomic_fn pel_atomicfifo;
extern pel_atomic_fn pel_atomicrefs;

typedef struct {
    uint64_t left;
    pel_atomic_word word;
    uint64_t right;
} guarded;

static int values(void) {
    guarded g = {0xaba1, 0, 0xcab1};
    for (uint64_t n = 0; n < 65536; n++) {
        uint64_t item = 1 + n % 255;
        atomic_store(&g.word, n);
        if (pel_atomicfifo(&g.word, 1, item) != n) return 1;
        uint64_t queued = n > 255 ? n : (n << 8) | item;
        if (atomic_load(&g.word) != queued) return 2;
        if (pel_atomicfifo(&g.word, 0, UINT64_MAX) != queued) return 3;
        if (atomic_load(&g.word) != (queued > 255 ? queued & 255 : 0)) return 4;
        uint64_t generation = (UINT64_MAX >> 16) - (n & 31);
        uint64_t state = (generation << 16) | n;
        atomic_store(&g.word, state);
        if (pel_atomicrefs(&g.word, 1, generation) != state) return 5;
        uint64_t added = state + (n > 0 && n < 65535);
        if (pel_atomicrefs(&g.word, 0, generation ^ 1) != added) return 6;
        if (pel_atomicrefs(&g.word, 0, generation) != added) return 7;
        if (atomic_load(&g.word) != added - (n > 0)) return 8;
        if (g.left != 0xaba1 || g.right != 0xcab1) return 9;
    }
    return 0;
}

#ifndef PEL_FREESTANDING
#include <pthread.h>
#include <sched.h>

enum { EACH = 8192, WORKERS = 4, TOTAL = EACH * WORKERS };
static pel_atomic_word refs = 1;
static atomic_uint arrived;
static uint16_t tickets[WORKERS][EACH];
static unsigned char seen[TOTAL + 1];
static int acquiring;

static void *run(void *data) {
    uint16_t *row = data;
    atomic_fetch_add(&arrived, 1);
    while (atomic_load(&arrived) < WORKERS) sched_yield();
    for (int i = 0; i < EACH; ++i) {
        row[i] = (uint16_t)pel_atomicrefs(&refs, acquiring, 0);
    }
    return NULL;
}

static int contend(int up) {
    pthread_t workers[WORKERS];
    atomic_store(&arrived, 0);
    acquiring = up;
    for (int t = 0; t < WORKERS; ++t) {
        if (pthread_create(&workers[t], NULL, run, tickets[t])) return 10;
    }
    for (int t = 0; t < WORKERS; ++t) {
        if (pthread_join(workers[t], NULL)) return 11;
        for (int i = 0; i < EACH; ++i) {
            unsigned prior = tickets[t][i];
            if (prior == 0 || prior > TOTAL || seen[prior] != !up) return 12;
            seen[prior] = up;
        }
    }
    return 0;
}
#endif

static int pel_main(void) {
    int rc = values();
    if (rc) return rc;
#ifndef PEL_FREESTANDING
    rc = contend(1);
    if (rc) return rc;
    if (pel_atomicrefs(&refs, 0, 0) != TOTAL + 1) return 13;
    rc = contend(0);
    if (rc) return rc;
    if (pel_atomicrefs(&refs, 1, 0) != 0 || atomic_load(&refs) != 0) return 14;
#endif
    return 0;
}

#include "pel_main.h"
