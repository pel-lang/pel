#include <assert.h>
#include <string.h>

enum { MAX = 257 };
typedef struct { W key, tag; } Row;
W order(const uint16_t *, W, Row *, W, uint16_t *, W);

static Row rows[MAX + 2], initial[MAX + 2], sorted[MAX + 2];
static uint16_t words[MAX + 2], input[MAX + 2], descending[MAX + 2];
static size_t attempts, requested;
static int fail;
static void *scratch;

void *pel_realloc(void *old, size_t bytes) {
    assert(!old && !scratch && !attempts && bytes == requested);
    assert(!memcmp(rows, initial, sizeof rows));
    assert(!memcmp(words, input, sizeof words));
    ++attempts;
    if (fail) return NULL;
    scratch = malloc(bytes);
    assert(scratch);
    return scratch;
}

void pel_free(void *data) {
    assert(data && data == scratch);
    free(data);
    scratch = NULL;
}

static void check(const uint16_t *rank, W n) {
    for (W i = 0; i < MAX + 2; ++i) {
        W value = (n + 1 + i) * UINT64_C(0x9e3779b97f4a7c15);
        initial[i] = (Row){value >> 61, value};
        input[i] = (uint16_t)(value >> 16);
    }
    memcpy(sorted, initial, sizeof sorted);
    memcpy(descending, input, sizeof descending);
    for (W i = 1; i <= n; ++i) {
        W j = i;
        while (j > 1 && rank[initial[i].key] < rank[sorted[j-1].key]) {
            sorted[j] = sorted[j-1];
            --j;
        }
        sorted[j] = initial[i];
        j = i;
        while (j > 1 && input[i] > descending[j-1]) {
            descending[j] = descending[j-1];
            --j;
        }
        descending[j] = input[i];
    }
    for (int scalar = 0; scalar <= 1; ++scalar) {
        requested = n * (scalar ? sizeof(uint16_t) : sizeof(Row));
        for (fail = 0; fail <= 1; ++fail) {
            memcpy(rows, initial, sizeof rows);
            memcpy(words, input, sizeof words);
            attempts = 0;
            W error = order(rank, 8, rows + 1, scalar ? 0 : n, words + 1, scalar ? n : 0);
            assert(error == (fail && n > 1 ? 12 : 0));
            assert(attempts == (n > 1) && !scratch);
            assert(!memcmp(rows, fail || scalar ? initial : sorted, sizeof rows));
            assert(!memcmp(words, fail || !scalar ? input : descending, sizeof words));
        }
    }
}

int main(void) {
    const uint16_t rank[] = {900, 1, 257, 900, 257, 0, 1, 65535};
    const uint16_t equal[8] = {0};
    for (W n = 0; n <= MAX; ++n) {
        check(rank, n);
        check(equal, n);
    }
    return 0;
}
