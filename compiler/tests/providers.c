#include "host.h"

typedef struct { size_t value, code; } Pair;
typedef Pair Solver(const size_t *, size_t, const size_t *, size_t, size_t, size_t *, size_t);
extern Solver dynamic, pooled;
#ifdef DIRECT
extern Solver direct;
#endif
extern Pair bounded(size_t *, size_t, uint8_t *, size_t, const size_t *, size_t,
                    const size_t *, size_t, size_t, size_t *, size_t);

enum { N = 192, Cells = 4 * N + 12, Arcs = N * 16 };
static size_t head[N + 1], adj[Arcs], want[N], output[N + 2], cells[Cells + 2];
static uint8_t tags[Cells + 2];
static size_t cases, refused, injected;
static uint32_t state = 706345;

static size_t sample(size_t limit) {
    state = state * 1664525u + 1013904223u;
    return (state >> 5) % limit;
}

static size_t solve(size_t n, size_t root) {
    size_t fifo[N], used = 1;
    fifo[0] = root;
    memset(want, 255, n * sizeof *want);
    want[root] = 0;
    for (size_t i = 0; i < used; i++) {
        size_t v = fifo[i];
        for (size_t j = head[v]; j < head[v + 1]; j++) {
            size_t w = adj[j];
            if (want[w] == SIZE_MAX) {
                fifo[used++] = w;
                want[w] = want[v] + 1;
            }
        }
    }
    return used;
}

static void prepare(size_t fail) {
    reset(fail);
    memset(output, 0x34, sizeof output);
    memset(cells, 0x34, sizeof cells);
    memset(tags, 0x45, sizeof tags);
}

static void expect(Pair r, size_t n, size_t reached, size_t code) {
    require(r.code == code && r.value == (code ? 0 : reached));
    if (code) refused++;
    clean();
    for (size_t i = 0; i < N + 2; i++)
        require(output[i] == (i < n && !code ? want[i] : UINT64_C(0x3434343434343434)));
    cases++;
}

static void arena_case(size_t room, size_t heads, size_t arcs, size_t root,
                       size_t result_space, size_t reached, size_t code) {
    prepare(1);
    Pair r = bounded(room ? cells + 1 : NULL, room, tags + 1, room + 1,
                     heads ? head : NULL, heads, arcs ? adj : NULL, arcs,
                     root, output, result_space);
    expect(r, heads ? heads - 1 : 0, reached, code);
    require(!attempts && !releases);
    require(cells[0] == UINT64_C(0x3434343434343434));
    require(cells[room + 1] == cells[0]);
    require(tags[0] == 0x45 && tags[room + 1] == 0x45);
    for (size_t i = 1; i <= room; i++) require(tags[i] == 0);
}

static void heap_case(Solver *f, size_t n, size_t root, size_t reached, int fault) {
    prepare(0);
    expect(f(head, n + 1, adj, head[n], root, output, n + 2), n, reached, 0);
    require(attempts > 0 && releases >= 2 && releases <= 3);
    if (fault) {
        size_t total = attempts;
        for (size_t i = 1; i <= total; i++) {
            prepare(i);
            expect(f(head, n + 1, adj, head[n], root, output, n + 2), n, 0, 12);
            require(attempts == i);
            injected++;
        }
    }
}

static void exercise(size_t n, size_t root, int fault) {
    size_t reached = solve(n, root);
    arena_case(4 * n + 8, n + 1, head[n], root, n + 2, reached, 0);
    heap_case(dynamic, n, root, reached, fault);
    heap_case(pooled, n, root, reached, fault);
#ifdef DIRECT
    heap_case(direct, n, root, reached, fault);
#endif
}

static void star(void) {
    size_t n = 64;
    head[0] = 0;
    for (size_t i = 1; i <= n; i++) head[i] = n - 1;
    for (size_t i = 1; i < n; i++) adj[i - 1] = i;
    exercise(n, 0, 1);
    for (size_t room = 0; room <= 2 * n + 2; room++)
        arena_case(room, n + 1, n - 1, 0, n, n, room < 2 * n + 1 ? 28 : 0);
    prepare(0);
    expect(bounded(cells, n, tags, n - 1, head, n + 1, adj, n - 1, 0, output, n), n, 0, 28);
    for (size_t i = 0; i < n; i++) require(tags[i] == 0x45);
    arena_case(300, n + 1, n - 1, n, n, 0, 22);
    arena_case(300, n + 1, n - 1, 0, n - 1, 0, 28);
    arena_case(300, n + 1, n - 2, 0, n, 0, 22);
    arena_case(300, 0, 0, 0, n, 0, 22);
    head[5]--;
    arena_case(300, n + 1, n - 1, 0, n, 0, 22);
    head[5]++;
    adj[33] = SIZE_MAX;
    arena_case(300, n + 1, n - 1, 0, n, 0, 22);
}

int main(void) {
    star();
    for (size_t k = 0; k < 700; k++) {
        size_t n = 1 + sample(N);
        size_t root = sample(n);
        size_t arcs = 0, fanout = sample(17);
        for (size_t i = 0; i < n; i++) {
            head[i] = arcs;
            size_t degree = sample(fanout + 1);
            for (size_t j = 0; j < degree; j++) adj[arcs++] = sample(n);
        }
        head[n] = arcs;
        exercise(n, root, k < 24);
    }
    printf("breadth cases %zu, refusals %zu, injected allocations %zu\n", cases, refused, injected);
}
