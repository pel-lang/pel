#ifndef PEL_LEDGER_H_INCLUDED
#define PEL_LEDGER_H_INCLUDED
#include "ledger.h"

typedef struct {
    uint8_t state[1023];
} pel_ledger;

static inline void pel_ledger_init(pel_ledger *l) {
    const uint8_t empty = 0;
    ledger_init(&empty, 0, l->state, sizeof l->state);
}

static inline size_t pel_ledger_get(pel_ledger *l, uint8_t k, uint8_t epoch) {
    const uint8_t q[] = {k, epoch};
    return ledger_lookup(q, 2, l->state, sizeof l->state);
}

static inline int pel_ledger_change(pel_ledger *l, uint8_t k, uint8_t epoch, uint8_t x) {
    const uint8_t q[] = {k, epoch, x};
    return (int)ledger_change(q, 3, l->state, sizeof l->state);
}

static inline size_t pel_ledger_put(pel_ledger *l, uint8_t k, uint8_t x) {
    uint8_t epoch = (uint8_t)(pel_ledger_get(l, k, 0) >> 8);
    if (epoch) return pel_ledger_change(l, k, epoch, x) ? epoch : 0;
    const uint8_t q[] = {k, x};
    return ledger_insert(q, 2, l->state, sizeof l->state);
}

static inline int pel_ledger_erase(pel_ledger *l, uint8_t k, uint8_t epoch) {
    const uint8_t q[] = {k, epoch};
    return (int)ledger_erase(q, 2, l->state, sizeof l->state);
}
#endif
