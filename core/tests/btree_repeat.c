#include "btree.h"

typedef struct { uint64_t first, second; } Statuses;
Statuses btree_repeat(STORE_AND const uint8_t *keys, uint64_t n, uint8_t *out, uint64_t room);

enum { KEYS = 512, LONG = 12345 };
static uint64_t t[512 + 7 * 128];
static uint8_t area[(68 + 128) * 4096], value[LONG], out[LONG];
#define DB t, sizeof(t) / sizeof(*t), area, sizeof(area)

static void check(int ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "%s\n", what);
        exit(1);
    }
}

static void pair(uint64_t a, uint64_t b, uint64_t room, uint64_t first, uint64_t second) {
    uint64_t keys[] = {a, b};
    uint64_t stamp = t[T_STAMP], depth = t[T_DEPTH];
    Statuses result = btree_repeat(DB, (const uint8_t *)keys, sizeof(keys), out, room);
    check(result.first == first && result.second == second, "unexpected lookup status");
    check(t[T_STAMP] == stamp && t[T_DEPTH] == depth, "lookup changed the root stamp or depth");
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const uint8_t *path = (const uint8_t *)argv[1];
    uint64_t length = strlen(argv[1]) + 1;
    check(btree_open(DB, path, length, EDITS) == 0, "could not create store");
    pair(0, 1, LONG, ABSENT, ABSENT);
    for (uint64_t k = 0; k < KEYS; k++) {
        uint64_t size = k % 8 == 0 ? LONG : 400;
        check(btree_put(DB, (const uint8_t *)&k, sizeof(k), value, size) == 0, "put failed");
    }
    pair(0, 1, LONG, 0, 0);
    check(btree_commit(DB) == 0, "commit failed");
    check(btree_close(DB) == 0, "close failed");
    check(btree_open(DB, path, length, READS) == 0, "could not reopen store");
    check(t[T_DEPTH] > 1, "expected a tree with internal pages");
    for (uint64_t k = 0; k < KEYS; k += 8) {
        pair(k, k + 1, LONG, 0, 0);
        pair(k, k + 1, 400, SMALL, 0);
        pair(KEYS, k, LONG, ABSENT, 0);
        pair(k, KEYS, LONG, 0, ABSENT);
    }
    t[T_STAMP] = UINT32_MAX;
    t[T_DEPTH] = 16;
    pair(0, 1, LONG, DAMAGED, DAMAGED);
    check(btree_close(DB) == 0, "close failed");
    pair(0, 1, LONG, CLOSED, CLOSED);
    return 0;
}
