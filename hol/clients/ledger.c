#include "ledger.h"

enum { N = 256, SIZE = 1054, NONE = 256 };
static uint8_t memory[SIZE + 2], before[SIZE], epoch[N];
static uint8_t *const h = memory + 1;
static size_t value[N], count;
static uint32_t state = 3171819;

static uint32_t roll(void) {
    state = 22695477u * state + 1u;
    return state >> 8;
}

static void save(void) {
    for (size_t i = 0; i < SIZE; i++) before[i] = h[i];
}

static int changed(void) {
    for (size_t i = 0; i < SIZE; i++) if (h[i] != before[i]) return 1;
    return 0;
}

static int inspect(void) {
    if (memory[0] != 189 || h[256] != count) return 1;
    for (size_t i = 1023; i <= SIZE; i++) if (h[i] != 189) return 2;
    size_t n = 0;
    save();
    for (size_t i = 0; i < N; i++) {
        uint8_t q[] = {(uint8_t)i, 0};
        size_t expected = value[i] == NONE ? 0 : 256u * epoch[i] + value[i];
        if (ledger_lookup(q, 2, h, SIZE) != expected || h[257 + i] != epoch[i]) return 3;
        q[1] = epoch[i];
        if (ledger_lookup(q, 2, h, SIZE) != expected) return 4;
#ifdef ORDERED
        if (h[i] != n) return 5;
        if (value[i] != NONE && (h[513 + n] != i || h[768 + n] != value[i])) return 6;
#else
        size_t j = (i << 4 & 255) | (i >> 4);
        if ((h[j] != 0) != (value[i] != NONE)) return 7;
        if (value[i] != NONE && h[513 + j] != value[i]) return 8;
#endif
        n += value[i] != NONE;
    }
    return n != count || changed() ? 9 : 0;
}

static int reset(void) {
    for (size_t j = 0; j < sizeof memory; j++) memory[j] = 189;
    for (size_t j = 0; j < N; j++) {
        value[j] = NONE;
        epoch[j] = 0;
    }
    count = 0;
    const uint8_t q = 0;
    return ledger_init(&q, 0, h, SIZE) == 0 ? inspect() : 10;
}

static int stale(uint8_t k, uint8_t old) {
    uint8_t q[] = {k, old, 77};
    save();
    if (old && (ledger_lookup(q, 2, h, SIZE) != 0 || changed())) return 11;
    if (ledger_change(q, 3, h, SIZE) != 0 || changed()) return 12;
    if (ledger_erase(q, 2, h, SIZE) != 0 || changed()) return 13;
    return 0;
}

static int add(uint8_t k, uint8_t x) {
    if (value[k] != NONE) return 14;
    uint8_t q[] = {k, x}, old = epoch[k];
    save();
    size_t result = ledger_insert(q, 2, h, SIZE);
    if (count == 255) return result == 256 && !changed() ? 0 : 15;
    if (old == 255) return result == 257 && !changed() ? 0 : 16;
    if (result != (size_t)old + 1) return 17;
    epoch[k]++;
    value[k] = x;
    count++;
    return stale(k, old);
}

static int drop(uint8_t k) {
    uint8_t q[] = {k, epoch[k]};
    if (value[k] == NONE || ledger_erase(q, 2, h, SIZE) != 1) return 18;
    value[k] = NONE;
    count--;
    return stale(k, q[1]);
}

static int pel_main(void) {
    if (reset()) return 19;
    for (size_t i = 0; i < 255; i++) if (add(254 - i, i) || inspect()) return 20;
    if (add(255, 0) || drop(0) || add(255, 255) || inspect()) return 21;
    for (size_t i = 1; i < N; i++) if (drop(i) || inspect()) return 22;
    if (reset()) return 23;
    for (size_t i = 0; i < 255; i++) if (add(33, i) || drop(33)) return 24;
    if (add(33, 128) || inspect() || reset()) return 25;
    for (size_t i = 0; i < 131072; i++) {
        uint8_t k = roll(), x = roll();
        int failure;
        if (value[k] == NONE) failure = add(k, x);
        else if (roll() & 1) failure = drop(k);
        else {
            uint8_t q[] = {k, epoch[k], x};
            failure = ledger_change(q, 3, h, SIZE) == 1 ? 0 : 26;
            value[k] = x;
        }
        if (failure) return failure;
        if (i % 113 == 0 && inspect()) return 27;
    }
    return inspect();
}

#include "pel_main.h"
