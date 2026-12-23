#ifndef BTREE_H
#define BTREE_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t status, size; } Answer;
#define STORE uint64_t *t, uint64_t cells, uint8_t *area, uint64_t bytes
#define STORE_AND STORE,

uint64_t btree_open(STORE_AND const uint8_t *path, uint64_t size, uint64_t mode);
uint64_t btree_close(STORE);
Answer btree_get(STORE_AND const uint8_t *key, uint64_t n, uint8_t *out, uint64_t room);
uint64_t btree_put(STORE_AND const uint8_t *key, uint64_t n, const uint8_t *value, uint64_t size);
uint64_t btree_delete(STORE_AND const uint8_t *key, uint64_t n);
uint64_t btree_commit(STORE);
uint64_t btree_undo(STORE);
uint64_t btree_keep(uint64_t *t, uint64_t cells, uint64_t *c, uint64_t words);
uint64_t btree_leave(uint64_t *t, uint64_t cells, uint64_t *c, uint64_t words);
uint64_t btree_seek(STORE_AND uint64_t *c, uint64_t words, const uint8_t *key, uint64_t n);
uint64_t btree_edge(STORE_AND uint64_t *c, uint64_t words, uint64_t last);
uint64_t btree_step(STORE_AND uint64_t *c, uint64_t words, uint64_t back);
uint64_t btree_value(STORE_AND const uint64_t *c, uint64_t words, uint8_t *out, uint64_t room);
uint64_t btree_check(STORE_AND uint8_t *marks, uint64_t room);

enum {
    DAMAGED = 1000, ABSENT, SMALL, STALE, FULL, READ_ONLY, LARGE, BROKEN, CLOSED, CROWDED
};
enum { EDITS = 1, READS = 2, CURSOR = 64 };
enum { T_TXN = 4, T_ROOT, T_STAMP, T_DEPTH, T_PAGES, T_KEYS, T_READY, T_READY_STAMP, T_USED, T_HELD,
       T_HELD_STAMP, T_FREES, T_RECORD = 35, T_SPILLED, T_FRAMES = 43, T_MASK = 45, T_LOADS = 49, T_WRITES, T_SYNCS, T_FELL };
enum { C_KEY = 6, C_KEY_SIZE, C_VALUE, C_VALUE_SIZE, C_LONG, C_FOUND = 12 };

#endif
