#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint64_t u64;
typedef struct { u64 a, b; } Two;

u64 table_ok(const u64 *m, u64 n);
Two wasm_call(u64 *m, u64 n, u64 f);
Two wasm_run(u64 *m, u64 n, u64 *stack, u64 cells, uint8_t *mem, u64 bytes, u64 fuel);

enum { KIND, USED, TYPES, TYPE_COUNT, FUNCS, FUNC_COUNT, IMPORTED, TABLE_AT, TABLE_LEN, HAS_TABLE, GLOBALS, GLOBAL_COUNT, GLOBALS_IMPORTED, LEAST, MOST };
enum { CODE_AT = 22, PC = 24, FRAME, SIZE_NOW, LEFT, TOP, WIDEST, HEAD = 32 };
enum { MORE, DONE, HOST, TRAP, FLOAT, EXHAUSTED = 8, OPERATIONS = 138 };
enum { MEM = 2 << 16, STACK = 512, WORDS = 200 };

static u64 seed, code, end, wide, reached[256], copy[WORDS];

static u64 roll(void) { return seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17, seed; }
static u64 below(u64 n) { return (roll() >> 20) % n; }

static void *room(u64 n) {
    u64 page = getpagesize(), size = (n + page - 1) / page * page;
    char *p = mmap(0, size + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, size, PROT_READ | PROT_WRITE)) exit(2);
    return p + page + size - n;
}

static void must(int good, const char *what, u64 t) {
    if (good) return;
    printf("table %llu: %s\n", (unsigned long long)t, what);
    exit(1);
}

static u64 word(void) {
    static const u64 special[] = {16, 29, 72, 77, 132, 50, 53, 49, 19, 134, 135, 15, 84, 85, 14, 45, 129};
    u64 op = below(2) ? special[below(sizeof special / sizeof *special)] : below(OPERATIONS + 2);
    u64 a = below(wide + 2), b = below(4) ? below(wide + 2) : below(65536), d = code + below(end - code + 1);
    switch (below(6)) {
    case 0: d = below(wide + 2); break;
    case 1: d = below(4); break;
    case 2: d = roll() >> 40; break;
    }
    if (op == 50 || op == 53) return op | a << 8 | (30 + below(end)) << 24;
    if (op == 49 && below(2)) d = below(a + 2);
    return op | a << 8 | b << 24 | d << 40;
}

static int right(const u64 *m, u64 n) {
    memcpy(copy, m, 8 * n);
    memset(copy + m[TABLE_AT], 0, 8 * m[TABLE_LEN]);
    return table_ok(copy, n);
}

static void check(const u64 *m, u64 n, const u64 *stack, u64 cells, u64 bytes, u64 t) {
    u64 pc = m[PC], top = m[TOP], base = m[FRAME], back;
    must(pc >= code && pc < end, "place", t);
    must(top || (!base && pc <= code + 1), "rest", t);
    must(top <= cells && (!top || base + wide <= top), "frame", t);
    must(top != cells || (!base && pc <= code + 1), "empty", t);
    must(!top || top == cells || stack[cells - 1] == code + 1, "last", t);
    for (u64 k = top ? top : cells; k < cells; k++) {
        back = stack[k] & 0xffffff;
        must(back >= code && back < end && (stack[k] >> 24) + wide <= k, "return", t);
    }
    must(m[SIZE_NOW] <= bytes, "size", t);
    must(right(m, n), "table", t);
}

int main(int c, char **v) {
    u64 cases = strtoull(v[1], 0, 10), first = c > 2 ? strtoull(v[2], 0, 10) : 1, runs = 0;
    uint8_t *mem = room(MEM);
    u64 *all = room(8 * STACK), *whole = room(8 * WORDS);
    for (u64 t = 0; t < cases; t++) {
        seed = (first + t) * 0x9e3779b97f4a7c15ull | 1;
        for (int k = 0; k < 5; k++) roll();
        u64 types = 1 + below(3), funcs = 1 + below(4), globals = below(3), table = below(5), size = 8 + below(40);
        u64 at = HEAD, need = HEAD + 2 * types + 2 * funcs + 2 * globals + table + size;
        u64 *m = whole + WORDS - need;
        memset(m, 0, 8 * need);
        wide = 1 + below(12);
        m[TYPES] = at, m[TYPE_COUNT] = types;
        for (u64 k = 0; k < types; k++) m[at] = below(3) | below(3) << 16 | below(types) << 32, m[at + 1] = below(9), at += 2;
        m[FUNCS] = at, m[FUNC_COUNT] = funcs, at += 2 * funcs;
        m[GLOBALS] = at, m[GLOBAL_COUNT] = globals, m[GLOBALS_IMPORTED] = below(globals + 1), at += 2 * globals;
        m[TABLE_AT] = at, m[TABLE_LEN] = table, m[HAS_TABLE] = 1, at += table;
        code = m[CODE_AT] = at, end = m[USED] = at + size, m[WIDEST] = wide, m[LEAST] = 1, m[MOST] = 2;
        for (u64 k = code; k < end; k++) m[k] = 136;
        m[code] = m[code + 1] = 109;
        for (u64 k = 0; k < funcs; k++) {
            u64 place = code + 2 + below(size - 4);
            m[place] = 49 | below(wide) << 8, m[m[FUNCS] + 2 * k] = below(types), m[m[FUNCS] + 2 * k + 1] = place;
        }
        must(table_ok(m, need), "start", t);
        for (int k = 0; k < 400; k++) {
            u64 j = below(12) ? code + below(size) : below(HEAD + 2 * types + 2 * funcs), before = m[j], old = 0;
            int two = j > code && j + 2 < end && !below(4);
            if (j >= code) m[j] = word();
            else if (below(8)) continue;
            else m[j] = below(3) ? m[j] + below(3) - 1 : below(end + 3);
            if (two) old = m[j + 1], m[j + 1] = 136 | roll() >> below(50) << 8;
            if (table_ok(m, need)) continue;
            m[j] = before;
            if (two) m[j + 1] = old;
        }
        code = m[CODE_AT], end = m[USED], wide = m[WIDEST];
        u64 pages = below(3), n = below(wide + 80) + (below(8) ? wide : 0), *stack = all + STACK - n;
        if (m[MOST] > pages) m[MOST] = pages;
        if (m[LEAST] > pages) continue;
        m[KIND] = 0x6d736177206c6570ull, m[SIZE_NOW] = m[LEAST] << 16;
        for (u64 k = 0; k < m[TABLE_LEN]; k++) {
            u64 f = below(funcs + 1);
            m[m[TABLE_AT] + k] = f >= m[FUNC_COUNT] ? 0 : m[m[FUNCS] + 2 * f + 1] | below(3) << 32;
        }
        for (u64 k = 0; k < n; k++) stack[k] = below(3) ? below(20) : roll() >> below(64);
        for (int again = 0; again < 4; again++) {
            wasm_call(m, need, below(m[FUNC_COUNT] + 1));
            for (int part = 0; part < 6; part++) {
                u64 fuel = below(60);
                reached[m[m[PC]] & 255]++;
                Two e = wasm_run(m, need, stack, n, mem, pages << 16, fuel);
                runs++;
                must(m[LEFT] <= fuel, "fuel", t);
                check(m, need, stack, n, pages << 16, t);
                if (m[PC] > code + 1) reached[m[m[PC] - 1] & 255]++;
                if (e.a == HOST) stack[m[FRAME]] = roll();
                else if (e.a != MORE) break;
            }
        }
    }
    u64 seen = 0;
    for (int k = 0; k < OPERATIONS; k++) seen += reached[k] > 0;
    printf("%llu tables, %llu runs, %llu of %d operations\n", (unsigned long long)cases, (unsigned long long)runs, (unsigned long long)seen, OPERATIONS);
    must(cases < 20000 || seen == OPERATIONS, "reached", seen);
}
