#include "host.h"

typedef struct { size_t revision; uint16_t position; uint8_t writer; } Cell;
typedef struct { size_t slot, length; } Edit;
typedef struct { size_t value, code; } Pair;
extern size_t trace(Cell *, size_t, uint8_t *, size_t, const Edit *, size_t, size_t *, size_t);
extern Pair turnover(size_t *, size_t, uint8_t *, size_t);

enum { Space = 97, Steps = 120, Slots = 4 };
static Cell desired[Space + 2], actual[Space + 2];
static size_t expected[Steps], observed[Steps], start[Slots], count[Slots];
static uint8_t tags[Space + 2];
static size_t calls, applied, shifts, overlaps, denied, filled_holes;
static uint32_t seed = 12609;

static uint32_t random_word(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static int fits(size_t skipped, size_t left, size_t n, size_t capacity) {
    if (n > capacity - left) return 0;
    for (size_t j = 0; j < Slots; j++) {
        if (j != skipped && count[j] && start[j] < left + n && left < start[j] + count[j])
            return 0;
    }
    return 1;
}

static void assign(Cell *cell, size_t r, size_t i, size_t slot) {
    cell->revision = r;
    cell->position = (uint16_t)i;
    cell->writer = (uint8_t)slot;
}

static size_t model(const Edit *ops, size_t steps, size_t capacity) {
    memset(start, 0, sizeof start);
    memset(count, 0, sizeof count);
    memset(desired, 0x3d, sizeof desired);
    memset(expected, 0xa5, sizeof expected);
    for (size_t k = 0; k < steps; k++) {
        size_t s = ops[k].slot, n = ops[k].length;
        if (s >= Slots) return 22;
        size_t old = count[s], left = start[s], dst = left;
        if (n > old && (!old || !fits(s, left, n, capacity))) {
            for (dst = 0; dst < capacity && !fits(s, dst, n, capacity); dst++) {}
            if (dst == capacity) return 28;
            for (size_t j = 0; j < Slots; j++) {
                if (j != s && count[j] && dst < start[j]) {
                    filled_holes++;
                    break;
                }
            }
        }
        size_t sum = 0;
        for (size_t j = 0; j < old && j < n; j++) {
            const Cell *old_cell = &desired[left + 1 + j];
            sum += (old_cell->revision + old_cell->position * 8192 + old_cell->writer) * (j + 1);
        }
        if (old && left != dst) {
            shifts++;
            if (dst < left + old && left < dst + old) overlaps++;
            for (size_t j = 0; j < old; j++) assign(&desired[1 + left + j], 0, 0, 0);
        }
        for (size_t j = 0; j < n; j++) assign(&desired[1 + dst + j], k + 1, j + 1, s + 1);
        start[s] = dst;
        count[s] = n;
        expected[k] = sum;
        applied++;
    }
    return 0;
}

static void check(const Edit *ops, size_t length, size_t space) {
    size_t code = model(ops, length, space);
    reset(1);
    memset(actual, 0x3d, sizeof actual);
    memset(tags, 8, sizeof tags);
    memset(observed, 0xa5, sizeof observed);
    require(trace(actual + 1, space, tags + 1, space + 1, ops, length, observed, Steps) == code);
    clean();
    require(!attempts && !releases);
    require(!memcmp(observed, expected, sizeof observed));
    require(!memcmp(actual, desired, sizeof actual));
    for (size_t i = 0; i < Space + 2; i++) require(tags[i] == (i && i <= space ? 0 : 8));
    denied += code == 28;
    calls++;
}

int main(void) {
    const Edit left_overlap[] = {{0,4}, {1,8}, {2,4}, {3,2}, {1,6}, {2,6}, {3,2}};
    const Edit fragmented[] = {{0,3}, {1,3}, {2,3}, {3,3}, {0,0}, {2,0}, {0,5}};
    const Edit reuse[] = {{0,9}, {1,7}, {2,9}, {0,0}, {3,6}, {3,9}, {0,1}};
    const Edit excessive[] = {{0,5}, {1,1}, {0,SIZE_MAX}};
    check(left_overlap, sizeof left_overlap / sizeof *left_overlap, 18);
    require(overlaps == 1);
    check(fragmented, sizeof fragmented / sizeof *fragmented, 12);
    require(denied == 1);
    check(reuse, sizeof reuse / sizeof *reuse, 26);
    check(excessive, sizeof excessive / sizeof *excessive, 10);
    check((Edit[]){{1,4}, {5,1}}, 2, 10);
    check((Edit[]){{0,0}, {1,0}}, 2, 0);
    for (size_t i = 0; i < 1200; i++) {
        Edit ops[Steps];
        size_t space = random_word() % (Space + 1);
        for (size_t k = 0; k < Steps; k++) {
            size_t slot = random_word() % Slots;
            size_t n = random_word() % (space / 5 + i % 8 + 1);
            ops[k] = (Edit){slot, n};
        }
        check(ops, Steps, space);
    }
    for (size_t n = 0; n <= 10; n++) {
        size_t cells[10];
        reset(1);
        memset(tags, 8, sizeof tags);
        Pair r = turnover(cells, n, tags, n);
        require(r.value == (n < 7 ? 0 : 244) && r.code == (n < 7 ? 28 : 0));
        for (size_t i = 0; i < n; i++) require(!tags[i]);
        require(!attempts);
        clean();
    }
    printf("traces %zu, edits %zu, shifts %zu, overlaps %zu, hole fills %zu, denied %zu\n",
           calls, applied, shifts, overlaps, filled_holes, denied);
}
