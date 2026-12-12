#include "pool.h"

enum { META = 1279, KEYS = 256, IDS = 511, LIMIT = 255 };
static uint8_t buf[META + LIMIT + 2], prior[META + LIMIT];
static uint8_t live[IDS], generation[IDS], value[IDS], seen[LIMIT];
static uint8_t *const h = buf + 1;
static size_t size, used, length;
static uint32_t seed = 33114729;

static uint32_t roll(void) {
    seed = 1664525u * seed + 1013904223u;
    return seed >> 8;
}

static void save(void) {
    for (size_t j = 0; j < size; j++) prior[j] = h[j];
}

static int unchanged(void) {
    for (size_t j = 0; j < size; j++) if (h[j] != prior[j]) return 0;
    return 1;
}

static int audit(void) {
    if (h[-1] != 78 || h[size] != 78 || h[0] != used || h[1] != length) return 1;
    for (size_t j = 0; j < LIMIT; j++) seen[j] = 0;
    size_t count = 0;
    for (size_t id = 0; id < IDS; id++) {
        if (id >= KEYS && live[id] != (id - KEYS < length)) return 2;
        uint8_t q[] = {(uint8_t)id, (uint8_t)(id >> 8), generation[id]};
        size_t result = pool_fetch(q, 3, h, size);
        if (result != (live[id] ? value[id] : 256)) return 3;
        if (h[513 + id] != generation[id] || (h[2 + id] != 0) != live[id]) return 4;
        if (live[id]) {
            size_t slot = h[2 + id] - 1;
            if (slot >= size - META || seen[slot]++ || h[META + slot] != value[id]) return 5;
            count++;
        }
    }
    if (count != used) return 6;
    for (size_t j = used; j < size - META; j++) {
        size_t slot = h[1024 + j];
        if (slot >= size - META || seen[slot]++) return 7;
    }
    return 0;
}

static int init(size_t cap) {
    size = META + cap;
    used = length = 0;
    for (size_t i = 0; i < sizeof buf; i++) buf[i] = 78;
    for (size_t i = 0; i < IDS; i++) live[i] = generation[i] = value[i] = 0;
    uint8_t empty = 0;
    if (pool_init(&empty, 0, h, size) != cap) return 8;
    return audit();
}

static int stale(size_t id, uint8_t old) {
    uint8_t q[] = {(uint8_t)id, (uint8_t)(id >> 8), old, 253};
    save();
    if (pool_fetch(q, 3, h, size) != 256 || !unchanged()) return 9;
    if (pool_release(q, 3, h, size) != 0 || !unchanged()) return 10;
    if (pool_replace(q, 4, h, size) != 0 || !unchanged()) return 11;
    return 0;
}

static int insert(size_t id, uint8_t x) {
    uint8_t q[] = {(uint8_t)id, (uint8_t)(id >> 8), x};
    if (live[id] || (id >= KEYS && id != KEYS + length)) return 12;
    uint8_t old = generation[id];
    save();
    size_t result = pool_insert(q, 3, h, size);
    if (used == size - META) return result == 256 && unchanged() ? 0 : 13;
    if (old == 255) return result == 257 && unchanged() ? 0 : 14;
    if (result != (size_t)old + 1 || h[id + 2] != prior[1024 + used] + 1) return 15;
    generation[id]++;
    value[id] = x;
    live[id] = 1;
    used++;
    if (id >= KEYS) length++;
    return stale(id, old);
}

static int update(size_t id, uint8_t x, int erase) {
    uint8_t q[] = {(uint8_t)id, (uint8_t)(id >> 8), generation[id], x};
    if (!live[id]) return 16;
    if (!erase) {
        if (pool_replace(q, 4, h, size) != 1) return 17;
        value[id] = x;
        return 0;
    }
    if (id >= KEYS && id + 1 != KEYS + length) return 18;
    size_t slot = h[id + 2];
    if (pool_release(q, 3, h, size) != 1) return 19;
    live[id] = 0;
    used--;
    if (id >= KEYS) length--;
    if (h[1024 + used] + 1u != slot) return 20;
    return stale(id, generation[id]);
}

static int series(unsigned cap) {
    if (init(cap)) return 21;
    for (size_t i = 0; i < cap; i++) if (insert(KEYS + i, (uint8_t)i)) return 22;
    if (insert(255, 88) || audit()) return 23;
    while (length) {
        if (update(KEYS + length - 1, 0, 1) || insert(length, (uint8_t)length)) return 24;
    }
    if (audit()) return 25;
    for (size_t j = 0; j < 32768; j++) {
        size_t id = roll() % KEYS;
        uint8_t x = (uint8_t)roll();
        int rc;
        switch (roll() % 5) {
            case 0:
                rc = length < LIMIT ? insert(KEYS + length, x) : update(KEYS + length - 1, 0, 1);
                break;
            case 1:
                rc = length ? update(KEYS + length - 1, 0, 1) : stale(KEYS, 0);
                break;
            case 2:
                rc = length ? update(KEYS + roll() % length, x, 0) : stale(KEYS, 0);
                break;
            default:
                rc = live[id] ? update(id, x, roll() % 2) : insert(id, x);
                break;
        }
        if (rc) return rc;
        if (j % 97 == 0 && audit()) return 26;
    }
    return audit();
}

static int pel_main(void) {
    if (init(1)) return 27;
    for (unsigned i = 0; i < 255; i++) {
        if (insert(255, (uint8_t)i) || update(255, 0, 1)) return 28;
    }
    if (insert(255, 6) || live[255] || insert(KEYS, 29) || audit()) return 29;
    for (unsigned g = 0; g < 256; g++) if (stale(255, (uint8_t)g)) return 30;
    unsigned caps[] = {0, 1, 2, 7, 15, 64, 127, 128, 254, 255};
    for (size_t i = 0; i < sizeof caps / sizeof *caps; i++) {
        int rc = series(caps[i]);
        if (rc) return rc;
    }
    return 0;
}

#include "pel_main.h"
