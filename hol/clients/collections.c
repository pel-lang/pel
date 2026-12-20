#include "collections.h"

#ifndef PEL_HIGH
#define PEL_HIGH 0
#endif

enum { N = 5, A = PEL_HIGH ? 4 : 1, B = PEL_HIGH ? 3 : 2 };

static int map_and_graph(void) {
    uint64_t slots[N] = {0}, keys[N] = {0}, edges[N] = {0}, pairs[2 * N] = {0};
    uint8_t data[N] = {0};
    if (collections_put8(slots, N, keys, N, data, N, 0, 255) != A) return 1;
    if (collections_put8(slots, N, keys, N, data, N, SIZE_MAX, 0) != B) return 2;
    if (collections_find(slots, N, keys, N, 0) != A || collections_resolve(slots, N, 2) != B) return 3;
    if (collections_put8(slots, N, keys, N, data, N, 0, 33) != A || slots[0] != 2) return 4;
    if (collections_read8(slots, N, data, N, A, 1, 256) != 33) return 5;
    if (collections_connect(slots, N, edges, N, pairs, 2 * N, 1, 2) != A) return 6;
    if (collections_target(slots, N, edges, N, pairs, 2 * N, A, 1) != 2) return 7;
    if (collections_prune(slots, N, edges, N, pairs, 2 * N, A, 1)) return 8;
    if (collections_erase(slots, N, keys, N, SIZE_MAX) != B) return 9;
    if (collections_put8(slots, N, keys, N, data, N, SIZE_MAX, 7) != B || slots[B] != 3) return 10;
    if (collections_read8(slots, N, data, N, B, 2, 256) != 256) return 11;
    if (collections_change8(slots, N, data, N, B, 2, 55) || data[B] != 7) return 12;
    if (collections_target(slots, N, edges, N, pairs, 2 * N, A, 1)) return 13;
    if (!collections_prune(slots, N, edges, N, pairs, 2 * N, A, 1)) return 14;
    if (collections_connect(slots, N, edges, N, pairs, 2 * N, 2, 1)) return 15;
    if (collections_connect(slots, N, edges, N, pairs, 2 * N, 3, 3) != A) return 16;
    if (collections_detach(edges, N, A, 1) || !collections_detach(edges, N, A, 2)) return 17;
    return 0;
}

static int queues(void) {
    uint64_t tags[N] = {SIZE_MAX - 3}, data[N] = {0}, out[2] = {7, 8}, keys[N] = {0};
    if (collections_enqueue64(tags, N, data, N, SIZE_MAX) != A) return 18;
    if (collections_enqueue64(tags, N, data, N, 0) != B) return 19;
    if (collections_dequeue64(tags, N, data, N, out, 2) != A || out[0] != SIZE_MAX || out[1] != 8) return 20;
    if (collections_enqueue64(tags, N, data, N, 93) != A || collections_front(tags, N) != B) return 21;
    if (collections_enqueue64(tags, N, data, N, 32) || tags[0] != SIZE_MAX) return 22;
    if (!collections_change64(tags, N, data, N, A, SIZE_MAX, 44)) return 23;
    if (collections_read64(tags, N, data, N, A, SIZE_MAX, 0) != 44) return 24;
    if (collections_dequeue64(tags, N, data, N, out, 2) != B || out[0] != 0) return 25;
    if (collections_dequeue64(tags, N, data, N, out, 2) != A || out[0] != 44) return 26;
    if (collections_dequeue64(tags, N, data, N, out, 2) || out[0] != 44) return 27;
    if (collections_put64(tags, N, keys, N, data, N, 10, 4)) return 28;
    uint64_t small[2] = {0};
    uint8_t bytes[2] = {0}, byte[1] = {0};
    if (collections_enqueue8(small, 2, bytes, 2, 254) != 1) return 29;
    if (collections_enqueue8(small, 2, bytes, 2, 1)) return 30;
    if (collections_dequeue8(small, 2, bytes, 2, byte, 1) != 1 || *byte != 254) return 31;
    return 0;
}

static int pel_main(void) {
    int code = map_and_graph();
    return code ? code : queues();
}

#include "pel_main.h"
