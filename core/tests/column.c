#include "column.h"
#include <time.h>

enum { AREA = 1 << 23, ROWS = 2600, CASES = 8 };

typedef struct {
    int kind, small, nulls;
    uint64_t rows, step;
    int64_t value[ROWS];
    uint8_t known[ROWS];
} Column;

static uint64_t seed = 88172645463325252u;
static uint8_t *data, *data_end, *work_end, *plan_end;
static uint64_t *out_end;
static size_t used;
static const int widths[] = {1, 2, 4, 8, 1, 2, 4, 4};
static const char *words[CASES] = {"", "a", "ab", "b", "abcdefg", "abcdefgh", "abcdefghijklmnop", "abcdefghijklmnoq"};

static uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (seed * 0x9E3779B97F4A7C15u >> 20) % n;
}

static uint64_t seeded(uint64_t log) { return draw(4) ? log | draw(1ull << 44) << 20 : log; }

static void fail(const char *what, const Plan *p, Result r) {
    printf("%s: answer %d at %d\n", what, (int)r.answer, (int)r.value);
    for (size_t i = 0; p && i < p->n; i++) {
        const Step *s = p->steps + i;
        printf("%2d: %2d to %llx a %llx b %llx c %llx d %llx\n", (int)i, (int)s->op,
               (unsigned long long)s->to, (unsigned long long)s->a, (unsigned long long)s->b,
               (unsigned long long)s->c, (unsigned long long)s->d);
    }
    exit(1);
}

static size_t room(size_t n) {
    size_t at = used;
    used += n;
    if (used > AREA) exit(3);
    return at;
}

static int64_t least(int k) { return k > 3 ? 0 : k == 3 ? INT64_MIN : -(1ll << (widths[k] * 8 - 1)); }
static int64_t most(int k) {
    return k == 3 ? INT64_MAX : (1ll << (widths[k] * 8 - (k < 4))) - 1;
}

static void fill(Column *c, Plan *p, int kind, uint64_t rows, int small, int nulls) {
    c->kind = kind, c->rows = rows, c->small = small, c->nulls = nulls;
    size_t valid = nulls ? room((rows + 7) / 8) : 0, at = room(widths[kind] * (rows + (kind == TEXT)));
    size_t bytes = used;
    uint32_t end = 0;
    if (nulls) memset(data + valid, 0, (rows + 7) / 8);
    for (uint64_t i = 0; i < rows; i++) {
        c->known[i] = !nulls || (nulls == 2 ? draw(64) == 0 : draw(4) != 0);
        if (nulls) data[valid + i / 8] |= (uint8_t)(c->known[i] << i % 8);
        if (kind == TEXT) {
            uint64_t w = draw((uint64_t)small);
            size_t n = strlen(words[w]);
            c->value[i] = (int64_t)w;
            memcpy(data + at + 4 * i, &end, 4);
            memcpy(data + room(n), words[w], n);
            end += (uint32_t)n;
            continue;
        }
        int64_t v = small ? (int64_t)draw((uint64_t)small) - (kind < 4 ? small / 2 : 0)
                          : draw(2) ? least(kind) + (int64_t)draw(2) : most(kind) - (int64_t)draw(2);
        int drop = 64 - 8 * widths[kind];
        v = (int64_t)((uint64_t)v << drop);
        c->value[i] = v = kind < 4 ? v >> drop : (int64_t)((uint64_t)v >> drop);
        memcpy(data + at + (uint64_t)widths[kind] * i, &v, (size_t)widths[kind]);
    }
    if (kind == TEXT) memcpy(data + at + 4 * rows, &end, 4);
    c->step = put(p, COLUMN, (uint64_t)kind, at, nulls ? valid + 1 : 0, kind == TEXT ? bytes : 0, rows);
}

static uint64_t *out;
#ifdef THREADS
Result column_threads(uint64_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint64_t *, uint64_t,
                      uint64_t, void *, uint64_t);
#endif

static Result run(const Plan *p, uint64_t outs, int exact) {
    uint64_t need = work_size(p);
    Step *steps = (Step *)plan_end - p->n;
    memcpy(steps, p->steps, p->n * sizeof *steps);
    memcpy(data_end - used, data, used);
    out = out_end - outs;
    if (need > AREA) exit(4);
    if (exact) {
        Result r = column_run(out, outs, work_end - need + 1, need - 1, data_end - used, used, steps, p->n);
        if (r.answer != SPACE) fail("small work accepted", p, r);
        memset(work_end - need, (int)draw(256), need);
    }
    Result r = column_run(out, outs, work_end - need, need, data_end - used, used, steps, p->n);
    if (memcmp(data_end - used, data, used)) fail("input changed", p, r);
#ifdef THREADS
    static uint64_t *most, *kept, most_words = 5 * 200 * ROWS + 408;
    static uint8_t *threads;
    if (!most) most = (uint64_t *)guarded(8 * most_words), kept = malloc(8 * most_words), threads = guarded(8 << 17) - (8 << 17);
    uint64_t *whole = most - outs - 408, words = draw(9) << 14, room = need + draw(AREA - need + 1) / 8 * 8;
    memset(whole, (int)draw(256), 8 * outs), memset(work_end - room, (int)draw(256), room), memcpy(kept, out, 8 * outs);
    Result s = column_threads(whole, outs + 408, work_end - room, room, data_end - used, used, (uint64_t *)steps, 6 * p->n, draw(12), threads, words);
    if (!r.answer != !s.answer) fail("threads answer differently", p, s);
    uint64_t wide = 0;
    for (size_t i = 0; i < p->n; i++) if (p->steps[i].op == EMIT) wide = p->steps[i].c + 1;
    if (!r.answer && (r.value != s.value || memcmp(whole, kept, 8 * wide * r.value))) fail("threads give other rows", p, s);
    if (memcmp(data_end - used, data, used)) fail("threads changed the input", p, s);
    if (words && *(uint64_t *)(threads + 264)) fail("a block did not run on threads", p, s);
#endif
    return r;
}

static void fresh(Plan *p) {
    used = 0;
    p->n = 0;
}

static void totals(void) {
    static Column a, b, k;
    Plan p;
    fresh(&p);
    static const uint64_t sizes[] = {0, 1, 5, 1023, 1024, 1025, 2047, 2600};
    uint64_t rows = sizes[draw(8)];
    int groups = (int)draw(3) * 10, size = draw(3) ? 100 : 0;
    fill(&a, &p, (int)draw(7), rows, size, (int)draw(2));
    fill(&b, &p, (int)draw(7), rows, 9, (int)draw(2));
    fill(&k, &p, (int)draw(7), rows, groups ? groups : 1, (int)draw(2));
    int64_t low = a.value[rows ? draw(rows) : 0], high = a.value[rows ? draw(rows) : 0];
    uint64_t not = draw(2);
    put(&p, STORE, 0, 64, 6, groups ? seeded(1 + draw(8)) : 0, 0);
    put(&p, SCAN, 0, rows, 0, 0, 0);
    put(&p, RANGE, 0, a.step, not, (uint64_t)low, (uint64_t)high);
    put(&p, LOAD, 0, a.step, 0, 0, 0);
    put(&p, LOAD, 1, b.step, 0, 0, 0);
    put(&p, LOAD, 2, k.step, 0, 0, 0);
    put(&p, GROUP, 0, 0, 2, groups ? 1 : 0, 0);
    put(&p, SUM, 1, 0, 0, 0, 0);
    put(&p, COUNT, 3, 1, 1, 0, 0);
    put(&p, LEAST, 4, 1, 0, 0, 0);
    put(&p, MOST, 5, 1, 0, 0, 0);
    if (!groups) p.steps[4].b = 5, p.steps[p.n - 4].to = 0, p.steps[p.n - 3].to = 2, p.steps[p.n - 2].to = 3, p.steps[p.n - 1].to = 4;
    if (!groups) p.steps[3].b = 5;
    uint64_t first = groups ? 1 : 0;
    put(&p, WALK, 0, 0, 0, 0, 0);
    if (groups) put(&p, FETCH, 0, 0, 0, 0, 0); else put(&p, FIXED, 0, 0, 0, 0, 0);
    put(&p, TOTAL, 1, first, 1, 0, 0);
    put(&p, TOTAL, 2, first, 2, 0, 0);
    put(&p, FETCH, 3, first + 2, 0, 0, 0);
    put(&p, FETCH, 4, first + 3, 0, 0, 0);
    put(&p, FETCH, 5, first + 4, 0, 0, 0);
    put(&p, EMIT, 0, 0x050403020100, 0, 6, 0);
    if (!groups) p.steps[4] = (Step){SCAN, 0, rows, 0, 0, 0};
    Result r = run(&p, 7 * 64, 1);
    if (r.answer != OK) fail("totals refused", &p, r);
    uint64_t found = 0;
    for (int g = -10; g <= 20; g++) {
        __int128 sum = 0;
        int64_t small = INT64_MAX, large = INT64_MIN;
        uint64_t n = 0, some = 0, counted = 0;
        for (uint64_t i = 0; i < rows; i++) {
            int in = a.value[i] >= low && a.value[i] <= high;
            int key = !groups ? -10 : k.known[i] ? (int)k.value[i] : 20;
            if (!a.known[i] || in == (int)not || key != g) continue;
            n++, some++, sum += a.value[i];
            if (!b.known[i]) continue;
            counted++;
            if (b.value[i] < small) small = b.value[i];
            if (b.value[i] > large) large = b.value[i];
        }
        if (!n && (groups || g != -10)) continue;
        uint64_t *row = NULL;
        for (uint64_t i = 0; i < r.value; i++) {
            uint64_t *o = out + 7 * i;
            if (!groups || (g == 20 ? o[0] & 1 : !(o[0] & 1) && (int64_t)o[1] == g)) row = o;
        }
        found++;
        if (!row) fail("missing group", &p, r);
        __int128 got = (__int128)((unsigned __int128)row[3] << 64 | row[2]);
        if (row[0] >> 1 != (some ? 0u : 3u) + (counted ? 0u : 24u) || row[4] != counted) fail("wrong nulls", &p, r);
        if (some && got != sum) fail("wrong sum", &p, r);
        if (counted && ((int64_t)row[5] != small || (int64_t)row[6] != large)) fail("wrong bounds", &p, r);
    }
    if (found != r.value) fail("wrong number of groups", &p, r);
}

static void arithmetic(void) {
    static Column a, b;
    Plan p;
    fresh(&p);
    uint64_t rows = draw(4) ? 1 + draw(40) : ROWS, op = draw(3);
    static const int sizes[] = {0, 5, 1000, 1000};
    int kind = (int)draw(7);
    fill(&a, &p, draw(2) ? kind : I64, rows, sizes[draw(4)], (int)draw(2));
    fill(&b, &p, draw(2) ? kind : I64, rows, sizes[draw(4)], (int)draw(2));
    uint64_t test = draw(6);
    test += test >= PREFIX;
    put(&p, SCAN, 0, rows, 0, 0, 0);
    put(&p, LOAD, 0, a.step, 0, 0, 0);
    put(&p, LOAD, 1, b.step, 0, 0, 0);
    put(&p, COMPARE, 2, 0, 1, test, 0);
    put(&p, MISSING, 3, 0, 0, 0, 0);
    put(&p, OR, 4, 2, 3, 0, 0);
    put(&p, NOT, 5, 2, 0, 0, 0);
    put(&p, AND, 6, 5, 3, 0, 0);
    put(&p, MATH, 7, 0, 1, op, 0);
    put(&p, EMIT, 0, 0x0706050403020100, 0, 8, 0);
    Result r = run(&p, 9 * rows, 1);
    int over = 0;
    for (uint64_t i = 0; i < rows; i++) {
        int64_t x = a.value[i], y = b.value[i], z;
        int null = !a.known[i] || !b.known[i];
        int bad = op == ADD ? __builtin_add_overflow(x, y, &z)
                : op == SUBTRACT ? __builtin_sub_overflow(x, y, &z) : __builtin_mul_overflow(x, y, &z);
        if (!null && bad) over = 1;
        if (r.answer != OK) continue;
        uint64_t *o = out + 9 * i;
        int truth = test == EQUAL ? x == y : test == DIFFERENT ? x != y : test == LESS ? x < y
                  : test == AT_MOST ? x <= y : test == GREATER ? x > y : x >= y;
        int gone = !a.known[i], either = gone ? 1 : null ? -1 : truth, also = null ? (gone ? -1 : 0) : 0;
        uint64_t nulls = (uint64_t)gone | (uint64_t)!b.known[i] << 1 | (uint64_t)null << 2 |
                         (uint64_t)(either < 0) << 4 | (uint64_t)null << 5 | (uint64_t)(also < 0) << 6 | (uint64_t)null << 7;
        if (o[0] != nulls) fail("wrong missing values", &p, r);
        if (a.known[i] && (int64_t)o[1] != x) fail("wrong load", &p, r);
        if (!null && (o[3] != (uint64_t)truth || o[6] != (uint64_t)!truth || (int64_t)o[8] != z)) fail("wrong value", &p, r);
        if (o[4] != (uint64_t)gone || (either >= 0 && o[5] != (uint64_t)either) || (!also && o[7])) fail("wrong logic", &p, r);
    }
    if (r.answer != (over ? OVERFLOW : OK)) fail("wrong overflow", &p, r);
}

static int same(const Column *a, uint64_t i, const Column *b, uint64_t j) {
    return a->known[i] && b->known[j] && a->value[i] == b->value[j];
}

static void joins(void) {
    static Column a, b, c, d;
    static uint8_t seen[200][ROWS];
    Plan p;
    fresh(&p);
    uint64_t rows = draw(3) ? draw(200) : 200, others = draw(4) ? draw(60) : ROWS, mode = draw(3), keys = 1 + draw(2);
    int text = (int)draw(2), size = others == ROWS && draw(2) ? 1 : text ? CASES : 20;
    fill(&a, &p, text ? TEXT : (int)draw(7), rows, size, (int)draw(2));
    fill(&b, &p, text ? TEXT : (int)draw(7), others, size, (int)draw(2));
    fill(&c, &p, (int)draw(7), rows, 3, (int)draw(2));
    fill(&d, &p, (int)draw(7), others, 3, (int)draw(2));
    put(&p, STORE, 0, others + 1, 3, seeded(1 + draw(10)), 0);
    put(&p, STORE, 1, CASES, 1, seeded(1 + draw(4)), 0);
    for (int side = 0; side < 2; side++) {
        put(&p, SCAN, 0, side ? rows : others, 0, 0, 0);
        put(&p, LOAD, 0, side ? a.step : b.step, 0, 0, 0);
        put(&p, LOAD, 1, side ? c.step : d.step, 0, 0, 0);
        put(&p, INTERN, 2, 0, 1, 0, 0);
        if (!text) p.steps[p.n - 1] = (Step){LOAD, 2, side ? a.step : b.step, 0, 0, 0};
        put(&p, FIXED, 3, 0, 0, 0, 0);
        if (!side) put(&p, KEEP, 0, LIST3(2, 1, 0), 0, 3, keys);
    }
    p.steps[p.n - 1].op = LOAD, p.steps[p.n - 1].a = c.step;
    put(&p, PROBE, 0, 0, LIST2(2, 1), keys, mode);
    put(&p, TAKE, 4, 0, 0, 0, 0);
    put(&p, TAKE, 5, 1, 0, 0, 0);
    put(&p, mode == INNER ? FETCH : TAKE, 6, mode == INNER ? 1 : 1, 0, 0, 0);
    put(&p, mode == INNER ? FETCH : TAKE, 7, mode == INNER ? 2 : 0, 0, 0, 0);
    put(&p, EMIT, 0, LIST4(4, 5, 6, 7), 0, 4, 0);
    uint64_t want = 0;
    memset(seen, 0, sizeof seen);
    for (uint64_t i = 0; i < rows; i++) {
        uint64_t n = 0;
        for (uint64_t j = 0; j < others; j++) n += same(&a, i, &b, j) && (keys == 1 || same(&c, i, &d, j));
        want += mode == INNER ? n : mode == SEMI ? n > 0 : n == 0;
    }
    Result r = run(&p, 5 * want, 1);
    if (r.answer != OK || r.value != want) fail("wrong size of a join", &p, r);
    if (want && run(&p, 5 * want - 1, 0).answer != FULL) fail("small output accepted", &p, r);
    uint64_t at = 0;
    run(&p, 5 * want, 0);
    for (uint64_t i = 0; i < rows; i++) {
        uint64_t n = 0, sum = 0, got = 0;
        for (uint64_t j = 0; j < others; j++)
            if (same(&a, i, &b, j) && (keys == 1 || same(&c, i, &d, j))) n++, sum += d.known[j] ? (uint64_t)d.value[j] + 7 : 99;
        if (mode != INNER) n = mode == SEMI ? n > 0 : n == 0;
        for (uint64_t k = 0; k < n; k++, at++) {
            uint64_t *o = out + 5 * at;
            int known = !(o[0] & 1);
            if (known != a.known[i] || (o[0] >> 1 & 1) == c.known[i]) fail("wrong row of a join", &p, r);
            if (known && text && (strlen(words[a.value[i]]) != (o[1] & 0xffffff) ||
                memcmp(words[a.value[i]], data + (o[1] >> 24), o[1] & 0xffffff))) fail("wrong text", &p, r);
            if (known && !text && (int64_t)o[1] != a.value[i]) fail("wrong key", &p, r);
            if (c.known[i] && (int64_t)o[2] != c.value[i]) fail("wrong second key", &p, r);
            if (mode == INNER) got += o[0] >> 2 & 1 ? 99 : o[3] + 7;
        }
        if (mode == INNER && got != sum) fail("wrong partners", &p, r);
    }
}

static Column first, second;
static uint64_t flags, half;

static int order(const Column *c, uint64_t i, uint64_t j, uint64_t f) {
    if (c->known[i] != c->known[j]) return (c->known[i] < c->known[j]) == ((f & NULLS_FIRST) != 0) ? -1 : 1;
    if (!c->known[i]) return 0;
    int d = c->kind == TEXT ? strcmp(words[c->value[i]], words[c->value[j]])
                            : (c->value[i] > c->value[j]) - (c->value[i] < c->value[j]);
    return f & DESCENDING ? -d : d;
}

static int compare(const void *a, const void *b) {
    uint32_t i = *(const uint32_t *)a, j = *(const uint32_t *)b;
    int d = order(&first, i % half, j % half, flags & 255);
    if (!d) d = order(&second, i % half, j % half, flags >> 8);
    return d ? d : (i > j) - (i < j);
}

static void sorts(void) {
    static uint32_t want[2 * ROWS];
    Plan p;
    fresh(&p);
    uint64_t rows = draw(3) ? draw(30) : draw(ROWS), limit = draw(2) ? 1 + draw(40) : 0, times = 1 + !draw(3);
    int kinds[] = {(int)draw(8), (int)draw(8)}, sizes[] = {0, 3, 1000};
    fill(&first, &p, kinds[0], rows, kinds[0] == TEXT ? CASES : sizes[draw(3)], (int)draw(3));
    fill(&second, &p, kinds[1], rows, kinds[1] == TEXT ? CASES : sizes[draw(3)], (int)draw(2));
    static Column place[2];
    half = rows;
    for (uint64_t k = 0; k < times; k++) {
        fill(place + k, &p, I16, rows, 1, 0);
        for (uint64_t i = k * rows; i < (k + 1) * rows; i++) {
            want[i] = (uint32_t)i;
            memcpy(data + p.steps[place[k].step].a + 2 * (i - k * rows), want + i, 2);
        }
    }
    flags = LIST2(draw(4), draw(4));
    size_t store = put(&p, STORE, 0, times * rows + 1, 3, 0, 1);
    for (uint64_t k = 0; k < times; k++) {
        put(&p, SCAN, 0, rows, 0, 0, 0);
        put(&p, LOAD, 0, first.step, 0, 0, 0);
        put(&p, LOAD, 1, second.step, 0, 0, 0);
        put(&p, LOAD, 2, place[k].step, 0, 0, 0);
        put(&p, KEEP, 0, LIST3(0, 2, 1), 0, 3, 0);
    }
    rows *= times;
    put(&p, SORT, limit, 0, LIST2(0, 2), flags, 2);
    put(&p, WALK, 0, 0, 1, 0, 0);
    put(&p, FETCH, 9, 1, 0, 0, 0);
    put(&p, EMIT, 0, 9, 0, 1, draw(2) ? limit : 0);
    uint64_t made = limit && limit < rows ? limit : rows;
    Result r = run(&p, 2 * made, 1);
    if (r.answer != OK || r.value != made) fail("wrong size of a sort", &p, r);
    qsort(want, rows, sizeof *want, compare);
    for (uint64_t i = 0; i < made; i++) if (out[2 * i + 1] != want[i]) fail("wrong order", &p, r);
    if (rows < 2) return;
    p.steps[store].a = rows - 1;
    r = run(&p, 2 * made, 0);
    if (r.answer != FULL) fail("more rows than room", &p, r);
}

static void spread(void) {
    Plan p;
    fresh(&p);
    uint64_t rows = 2 + draw(ROWS - 1), groups = draw(2) ? rows : 1 + draw(rows), mix = draw(1ull << 44) * 2 + 1;
    size_t at = room(8 * rows);
    for (uint64_t i = 0; i < rows; i++) {
        uint64_t x = i % groups * mix;
        memcpy(data + at + 8 * i, &x, 8);
    }
    put(&p, COLUMN, I64, at, 0, 0, rows);
    size_t store = put(&p, STORE, 0, groups, 3, seeded(1 + draw(12)), 0);
    put(&p, SCAN, 0, rows, 0, 0, 0);
    put(&p, LOAD, 0, 0, 0, 0, 0);
    put(&p, GROUP, 0, 0, 0, 1, 0);
    put(&p, COUNT, 1, 0, 0, 0, 0);
    put(&p, MOST, 2, 0, 0, 0, 0);
    put(&p, WALK, 0, 0, 0, 0, 0);
    for (int k = 0; k < 3; k++) put(&p, FETCH, k, k, 0, 0, 0);
    put(&p, EMIT, 0, 0x020100, 0, 3, 0);
    Result r = run(&p, 4 * groups, 1);
    if (r.answer != OK || r.value != groups) fail("many groups", &p, r);
    for (uint64_t g = 0; g < groups; g++) {
        const uint64_t *row = out + 4 * g;
        if (row[1] != g * mix || row[2] != rows / groups + (g < rows % groups) || row[3] != g * mix) fail("a group", &p, r);
    }
    if (groups < 2) return;
    p.steps[store].a = groups - 1;
    r = run(&p, 4 * groups, 0);
    if (r.answer != FULL) fail("more groups than room", &p, r);
}

static void texts(void) {
    static Column a;
    Plan p;
    fresh(&p);
    uint64_t rows = draw(ROWS), mode = draw(7), w = draw(CASES);
    fill(&a, &p, TEXT, rows, CASES, (int)draw(2));
    size_t n = strlen(words[w]), at = room(n);
    memcpy(data + at, words[w], n);
    put(&p, SCAN, 0, rows, 0, 0, 0);
    put(&p, MATCH, 0, a.step, mode, at, n);
    put(&p, LOAD, 0, a.step, 0, 0, 0);
    put(&p, EMIT, 0, 0, 0, 1, 0);
    Result r = run(&p, 2 * rows, 1);
    uint64_t k = 0;
    for (uint64_t i = 0; i < rows; i++) {
        int d = strcmp(words[a.value[i]], words[w]);
        int in = mode == EQUAL ? !d : mode == DIFFERENT ? d != 0 : mode == PREFIX ? !strncmp(words[a.value[i]], words[w], n)
               : mode == LESS ? d < 0 : mode == AT_MOST ? d <= 0 : mode == GREATER ? d > 0 : d >= 0;
        if (!a.known[i] || !in) continue;
        uint64_t t = out[2 * k++ + 1];
        if (k > r.value || (t & 0xffffff) != strlen(words[a.value[i]]) || memcmp(data + (t >> 24), words[a.value[i]], t & 0xffffff))
            fail("wrong text", &p, r);
    }
    if (r.answer != OK || r.value != k) fail("wrong match", &p, r);
    if (!rows) return;
    uint32_t bad = draw(2) ? UINT32_MAX : (uint32_t)used + 1 + (uint32_t)draw(9);
    memcpy(data + p.steps[a.step].a + 4 * draw(rows + 1), &bad, 4);
    r = run(&p, 2 * rows, 0);
    if (r.answer != DAMAGED && r.answer != OK) fail("wrong answer for damaged text", &p, r);
}

static void changed(void) {
    static Column a, b, c;
    Plan p;
    fresh(&p);
    uint64_t rows = draw(ROWS);
    fill(&a, &p, (int)draw(7), rows, draw(2) ? 100 : 0, (int)draw(2));
    fill(&b, &p, (int)draw(7), rows, 20, (int)draw(2));
    fill(&c, &p, TEXT, rows, CASES, (int)draw(2));
    put(&p, STORE, 0, ROWS, 3, seeded(1 + draw(8)), draw(2));
    put(&p, STORE, 1, 400, 5, seeded(1 + draw(8)), 1);
    put(&p, STORE, 2, CASES, 1, 3, 0);
    put(&p, SCAN, 0, rows, 0, 0, 0);
    put(&p, LOAD, 0, a.step, 0, 0, 0);
    put(&p, LOAD, 1, b.step, 0, 0, 0);
    put(&p, LOAD, 2, c.step, 0, 0, 0);
    put(&p, KEEP, 0, LIST3(0, 1, 2), 0, 3, 1);
    put(&p, SCAN, 0, rows / 9, 0, 0, 0);
    put(&p, RANGE, 0, b.step, 0, 3, 9);
    put(&p, MATCH, 0, c.step, DIFFERENT, 0, 1);
    put(&p, LOAD, 3, a.step, 0, 0, 0);
    put(&p, PROBE, 0, 0, 3, 1, draw(3));
    put(&p, TAKE, 4, 3, 0, 0, 0);
    put(&p, FETCH, 5, 2, 0, 0, 0);
    put(&p, INTERN, 6, 5, 2, 0, 0);
    put(&p, FETCH, 7, 1, 0, 0, 0);
    put(&p, MATH, 8, 7, 7, MULTIPLY, 0);
    put(&p, COMPARE, 9, 8, 7, LESS, 0);
    put(&p, WHERE, 0, 9, 0, 0, 0);
    put(&p, TAKE, 10, 6, 0, 0, 0);
    put(&p, TAKE, 11, 8, 0, 0, 0);
    put(&p, GROUP, 0, 1, LIST2(10, 11), 2, 0);
    put(&p, SUM, 2, 11, 0, 0, 0);
    put(&p, COUNT, 4, 0, 0, 0, 0);
    put(&p, SORT, draw(9), 1, LIST2(0, 1), LIST2(draw(4), draw(4)), 2);
    put(&p, WALK, 0, 1, 1, 0, 0);
    put(&p, FETCH, 0, 0, 0, 0, 0);
    put(&p, TOTAL, 1, 2, 0, 0, 0);
    put(&p, EMIT, 0, LIST2(0, 1), 0, 2, draw(5));
    for (uint64_t k = draw(4); k > 0; k--) {
        Step *s = p.steps + draw(p.n);
        uint64_t *field = (uint64_t *)s + draw(6);
        static const uint64_t odd[] = {~0ull, 1ull << 63, 1ull << 62, 1ull << 61, 1ull << 40, 1ull << 32, 1ull << 31, 255, 32, 31, 24, 16, 8};
        uint64_t was = *field, now = draw(3) == 0 ? odd[draw(13)] : draw(2) ? draw(30) : was + draw(5) - 2;
        if (s->op == STORE && now > 5000) now = field == &s->a ? 0 : now;
        *field = now;
        if (work_size(&p) > AREA || (s->op == STORE && (s->c & 255) > 16)) *field = was;
    }
    if (draw(8) == 0) memmove(p.steps + 8, p.steps + 9, sizeof(Step) * (p.n-- - 9));
    if (draw(4) == 0) for (uint64_t k = 0; k < 20; k++) data[draw(used)] = (uint8_t)draw(256);
    for (size_t i = 0; i < p.n; i++) if (p.steps[i].op == STORE && ((p.steps[i].c & 255) > 16 || p.steps[i].a > 5000 || p.steps[i].b > 99)) return;
    uint64_t outs = draw(2000), mark = 0x5555555555555555;
    for (uint64_t i = 1; i <= outs; i++) out_end[-(int64_t)i] = mark;
    Result r = run(&p, outs, 0);
    if (r.answer > DAMAGED) fail("no answer", &p, r);
    if (r.answer != PLAN && r.answer != SPACE) return;
    for (uint64_t i = 1; i <= outs; i++) if (out_end[-(int64_t)i] != mark) fail("refused and wrote", &p, r);
}

static void large(void) {
    uint64_t rows = 3000000, need, outs = 3;
    int64_t *v = (int64_t *)guarded(8 * rows) - rows;
    for (int form = 0; form < 4; form++) {
        Plan p = {0};
        __int128 sum = 0;
        for (uint64_t i = 0; i < rows; i++) sum += v[i] = form & 1 ? (1ll << 42) - 1 : draw(9) ? -(1ll << 42) : INT64_MIN;
        put(&p, COLUMN, I64, 0, 0, 0, rows);
        put(&p, STORE, 0, 1, 3, form & 2 ? 1 : 0, 0);
        put(&p, SCAN, 0, rows, 0, 0, 0);
        put(&p, LOAD, 0, 0, 0, 0, 0);
        put(&p, FIXED, 1, 0, 0, 0, 0);
        put(&p, GROUP, 0, 0, 1, form >> 1, 0);
        put(&p, SUM, 1, 0, 0, 0, 0);
        put(&p, WALK, 0, 0, 0, 0, 0);
        put(&p, TOTAL, 0, 1, 1, 0, 0);
        put(&p, TOTAL, 1, 1, 2, 0, 0);
        put(&p, EMIT, 0, LIST2(0, 1), 0, 2, 0);
        need = work_size(&p);
        out = out_end - outs;
        Result r = column_run(out, outs, work_end - need, need, (uint8_t *)v, 8 * rows, p.steps, p.n);
        if (r.answer != OK || out[1] != (uint64_t)sum || out[2] != (uint64_t)(sum >> 64)) fail("wrong large sum", &p, r);
        p.steps[8].b = 0;
        r = column_run(out, outs, work_end - need, need, (uint8_t *)v, 8 * rows, p.steps, p.n);
        if (r.answer != OVERFLOW) fail("large sum accepted", &p, r);
    }
}

static double seconds(void) {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

static void chosen(void) {
    enum { COUNT = 100000 };
    const uint64_t mix = 11400714819323198485u;
    uint64_t back = 1, *keys = malloc(8 * COUNT), *seen = malloc(16 * COUNT);
    for (int i = 0; i < 6; i++) back *= 2 - mix * back;
    for (uint64_t i = 0; i < COUNT; i++) keys[i] = i * back ^ i * back >> 32;
    Plan p = {0};
    put(&p, COLUMN, I64, 0, 0, 0, COUNT);
    put(&p, STORE, 0, COUNT, 1, 17 | (draw(1ull << 44) + 1) << 20, 0);
    put(&p, SCAN, 0, COUNT, 0, 0, 0);
    put(&p, LOAD, 0, 0, 0, 0, 0);
    put(&p, GROUP, 0, 0, 0, 1, 0);
    put(&p, WALK, 0, 0, 0, 0, 0);
    put(&p, FETCH, 0, 0, 0, 0, 0);
    put(&p, EMIT, 0, 0, 0, 1, 0);
    size_t need = work_size(&p);
    uint8_t *work = malloc(need);
    double from = seconds();
    Result r = column_run(seen, 2 * COUNT, work, need, (uint8_t *)keys, 8 * COUNT, p.steps, p.n);
    if (seconds() - from > 2) fail("chosen keys are slow", &p, r);
    if (r.answer || r.value != COUNT) fail("chosen keys", &p, r);
    for (uint64_t i = 0; i < COUNT; i++) if (seen[2 * i + 1] != keys[i]) fail("a chosen key", &p, r);
    free(keys), free(seen), free(work);
}

int main(int argc, char **argv) {
    uint64_t rounds = argc > 1 ? strtoull(argv[1], 0, 10) : 1500;
    data = malloc(AREA);
    data_end = guarded(AREA);
    work_end = guarded(AREA);
    out_end = (uint64_t *)guarded(5 * 8 * 200 * ROWS);
    plan_end = guarded(sizeof(((Plan *)0)->steps));
    for (uint64_t i = 0; i < rounds; i++) {
        totals();
        arithmetic();
        joins();
        sorts();
        spread();
        texts();
        for (int k = 0; k < 8; k++) changed();
    }
    large();
    chosen();
    puts("ok");
    return 0;
}
