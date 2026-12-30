#include <assert.h>
#include <string.h>

enum { MAX = 257 };
typedef struct { W key, tag; } Row;
W order(const W *, W, Row *, W, Row *, W, W *, W);

static Row rows[MAX + 2], initial[MAX + 2], sorted[MAX + 2], scratch[MAX + 2];
static W offsets[258], rank[257];
static size_t count, attempts, fail;
static void *live;

void *pel_realloc(void *old, size_t bytes) {
    assert(!old && !attempts && !live);
    assert(bytes == count * sizeof(Row));
    assert(!memcmp(rows, initial, sizeof rows));
    if (++attempts == fail) return NULL;
    live = malloc(bytes);
    assert(live);
    return live;
}

void pel_free(void *p) {
    assert(p && p == live);
    live = NULL;
    free(p);
}

static void check(W mode, W error, W capacity, W bins) {
    Row saved[MAX + 2];
    W previous[258], keys[257];
    rank[0] = mode;
    memcpy(keys, rank, sizeof keys);
    memcpy(rows, initial, sizeof rows);
    memcpy(saved, scratch, sizeof scratch);
    memcpy(previous, offsets, sizeof offsets);
    attempts = 0;
    W result = order(rank, 257, rows + 1, count, scratch + 1, capacity, offsets + 1, bins);
    assert(result == error && !live);
    assert(attempts == (count >= 2 && mode < 2));
    assert(!memcmp(rank, keys, sizeof rank));
    assert(!memcmp(rows, error ? initial : sorted, sizeof rows));
    W work = mode >= 2 && !error && count >= 2;
    for (W i = 0; i < MAX + 2; ++i) {
        if (!work || !i || i > count) assert(!memcmp(scratch + i, saved + i, sizeof(Row)));
    }
    for (W i = 0; i < 258; ++i) {
        if (!work || !i || i > 256) assert(offsets[i] == previous[i]);
    }
}

static void test(W mask, W descending) {
    for (W i = 1; i <= 256; ++i) {
        W value = i == 1 ? 0 : i == 2 ? UINT64_MAX : i * UINT64_C(0x9e3779b97f4a7c15);
        rank[i] = (value & mask) | (~mask & UINT64_C(0x672f1234abba09ad));
    }
    for (W i = 0; i < MAX + 2; ++i) initial[i] = (Row){(i - 1) & 255, i};
    memcpy(sorted, initial, sizeof sorted);
    for (W i = 1; i <= count; ++i) {
        W key = rank[1 + initial[i].key];
        W j = i;
        while (j > 1) {
            W prior = rank[1 + sorted[j - 1].key];
            if (descending ? prior >= key : prior <= key) break;
            sorted[j] = sorted[j - 1];
            --j;
        }
        sorted[j] = initial[i];
    }
    for (fail = 0; fail <= 1; ++fail) {
        check(descending, fail && count >= 2 ? 12 : 0, 0, 0);
    }
    if (count >= 2) {
        check(descending + 2, 28, count - 1, 256);
        check(descending + 2, 28, count, 255);
    } else {
        check(descending + 2, 0, 0, 0);
    }
    check(descending + 2, 0, count, 256);
    check(descending + 2, 0, MAX, 256);
}

int main(void) {
    const W masks[] = {0, 1, 255, UINT64_C(0xff00000000000000),
        UINT64_C(0xff000000ff00), UINT64_C(0xff0000ffff00), UINT64_MAX};
    const W lengths[] = {0, 1, 2, 3, 15, 64, 255, 256, MAX};
    memset(offsets, 0xff, sizeof offsets);
    for (W i = 0; i < sizeof lengths / sizeof *lengths; ++i) {
        count = lengths[i];
        for (W j = 0; j < sizeof masks / sizeof *masks; ++j) {
            test(masks[j], 0);
            test(masks[j], 1);
        }
    }
    return 0;
}
