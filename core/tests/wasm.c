#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef struct { u64 x, y; } Two;
enum { OK, INVALID, UNSUPPORTED, FULL, MISFIT };
enum { MORE, DONE, HOST, TRAP, FLOAT };
enum { REACHED = 1, BY_ZERO, OVERFLOW, OUTSIDE, UNDEFINED, UNINITIALIZED, MISMATCH, EXHAUSTED };
enum { WORDS = 1 << 16, WORK = 1 << 14, STACK = 4096, PAGE = 65536, PAGES = 3, TEXT = 1 << 17 };
enum { GLOBALS = 10, STATE = 27 };

Two wasm_load(u64 *m, u64 mn, u64 *work, u64 wn, const u8 *s, u64 sn);
Two wasm_open(u64 *m, u64 mn, u8 *mem, u64 size, const u8 *s, u64 sn);
Two wasm_find(const u64 *m, u64 mn, const u8 *s, u64 sn, const u8 *name, u64 nn);
Two wasm_call(u64 *m, u64 mn, u64 f);
Two wasm_run(u64 *m, u64 mn, u64 *stack, u64 depth, u8 *mem, u64 size, u64 fuel);

static u64 seed = 1;
static u64 roll(void) {
    seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
    return seed * 2685821657736338717ull >> 8;
}
static u32 below(u32 n) { return (u32)(roll() % n); }

static void *guarded(u64 n) {
    u64 page = (u64)getpagesize(), size = (n + page - 1) / page * page;
    u8 *p = mmap(0, size + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED) abort();
    mprotect(p + page, size, PROT_READ | PROT_WRITE);
    return p + page + size - n;
}

static u64 *m, *work, *stack;
static u8 *mem, *text;
static u8 *at(u64 n) { return text + TEXT - n; }

static u8 out[TEXT];
static u32 made;
static void put(int c) {
    if (made == TEXT) abort();
    out[made++] = (u8)c;
}
static void leb(u64 v) {
    while (v > 127) put((int)(v & 127) | 128), v >>= 7;
    put((int)v);
}
static void sleb(int64_t v) {
    for (;;) {
        int c = v & 127;
        v >>= 7;
        if ((v == 0 && !(c & 64)) || (v == -1 && c & 64)) { put(c); return; }
        put(c | 128);
    }
}
static u32 open_part(void) {
    made += 5;
    return made;
}
static void close_part(u32 from) {
    u32 size = made - from;
    for (int k = 0; k < 5; k++) out[from - 5 + (u32)k] = (u8)((size >> 7 * k & 127) | (k < 4 ? 128 : 0));
}

enum { I32 = 127, I64 = 126 };
enum { CONST, GET, TEE, GLOBAL, UNARY, BINARY, LOAD, PICK, CALL, THROUGH, CHOICE, EARLY, SIZE, GROW,
       SET, PUT, STORE, WHEN, LOOP, BLOCK, SWITCH, LEAVE, AGAIN, GIVE, DROP, STUCK, SEQUENCE };
typedef struct Node {
    int kind, type, op;
    u64 value;
    struct Node *a, *b, *c, *next;
} Node;
static Node pool[60000];
static int used;
static Node *node(int kind, int type, int op, u64 value, Node *a, Node *b, Node *c) {
    if (used == 60000) abort();
    pool[used] = (Node){kind, type, op, value, a, b, c, 0};
    return &pool[used++];
}

enum { FUNCS = 5, SHAPES = 4, NUMBERS = 7, WIDES = 3, COUNTERS = 4, EXTRA = 70, LOCALS = 83, ENTRIES = 8 };
static const struct { int count, types[3], result; } shapes[SHAPES] = {
    {2, {I32, I32}, I32}, {1, {I64}, I64}, {0, {0}, 0}, {3, {I32, I64, I32}, I32}};
static int shape_of[FUNCS], table[ENTRIES];
static Node *bodies[FUNCS], *gives[FUNCS];
static int here;

static int param_type(int k) {
    return k < shapes[shape_of[here]].count ? shapes[shape_of[here]].types[k] : 0;
}
static int first_local(int type) {
    int base = shapes[shape_of[here]].count;
    return type == I32 ? base : base + NUMBERS;
}
static int some_local(int type, int counters) {
    if (below(3) == 0)
        for (int k = 0; k < 3; k++)
            if (param_type(k) == type) return k;
    if (type == I64) return first_local(I64) + (int)below(WIDES);
    if ((here & 1) && below(12) == 0) return first_local(I64) + WIDES + (int)below(EXTRA);
    return first_local(I32) + (int)below(counters ? NUMBERS : NUMBERS - COUNTERS - 1);
}
static u64 some_value(int type) {
    static const u64 rare[] = {0, 1, 2, 31, 32, 33, 63, 64, 127, 128, 255, 65535, 65536, 0x7fffffff, 0x80000000,
                               0xffffffff, 0xfffffffe, 0xffffff80, 0x100000000, 0x7fffffffffffffff,
                               0x8000000000000000, 0xffffffffffffffff, 0xffffffffff000001, 16777199, 16777200, 16777215,
                               0xff000010, 0xff000011};
    u64 v = below(3) ? rare[below(sizeof rare / sizeof *rare)] : below(2) ? roll() * 2654435769u : below(300);
    return type == I32 ? (u32)v : v;
}

static Node *value(int type, int depth);
static Node *arguments(int shape, int depth) {
    Node *first = 0, **last = &first;
    for (int k = 0; k < shapes[shape].count; k++) {
        *last = node(SEQUENCE, 0, 0, 0, value(shapes[shape].types[k], depth), 0, 0);
        last = &(*last)->next;
    }
    return first;
}
static Node *number_of(u64 v) { return node(CONST, I32, 0, v, 0, 0, 0); }
static Node *two(int op, Node *a, Node *b) { return node(BINARY, I32, op, 0, a, b, 0); }
static Node *masked(int depth, u32 mask) { return two(0x71, value(I32, depth), number_of(mask)); }
static Node *address(int depth, u64 *more) {
    u32 k = below(60);
    *more = below(80) ? below(200) : some_value(I32);
    if (k == 0) return value(I32, depth);
    if (k == 1) return masked(depth, 0x1ffff);
    if (k < 20) return masked(depth, 0xfeff);
    if (k < 25) return two(0x74, masked(depth, 0x3eff), number_of(2));
    if (below(8)) *more = 0;
    if (k < 35) return two(0x6a, masked(depth, 0xf0ff), number_of(below(200)));
    if (k < 40) return two(0x6b, two(0x72, value(I32, depth), number_of(0xffffff00)), number_of(0xffffff00 - below(9000)));
    if (k < 45) return two(0x6a, two(0x72, value(I32, depth), number_of(0xffffff00)), number_of(0x100 + below(9000)));
    if (k < 48) return two(0x6a, node(GET, I32, 0, (u64)some_local(I32, 1), 0, 0, 0), number_of(below(5) ? below(9000) : some_value(I32)));
    if (k < 54) return two(0x6a, masked(depth, 0x7eff), masked(depth, 0x7eff));
    return two(0x6a, two(0x74, masked(depth, 0xfff), number_of(2)), masked(depth, 0x7fff));
}
static Node *value(int type, int depth) {
    if (depth <= 0 || below(6) == 0) {
        int k = (int)below(8);
        if (k < 3) return node(CONST, type, 0, some_value(type), 0, 0, 0);
        if (k == 3) return node(GLOBAL, type, 0, type == I32 ? 0 : 1, 0, 0, 0);
        return node(GET, type, 0, (u64)some_local(type, 1), 0, 0, 0);
    }
    depth--;
    u32 k = below(24);
    if (k < 10) {
        int op = (int)below(15), base = type == I32 ? 0x6a : 0x7c;
        if (op >= 3 && op < 7 && below(8)) {
            Node *positive = node(BINARY, type, base + 8, 0, value(type, 0), node(CONST, type, 0, 1 + below(9), 0, 0, 0), 0);
            return node(BINARY, type, base + op, 0, value(type, depth), positive, 0);
        }
        op += base;
        return node(BINARY, type, op, 0, value(type, depth), value(type, depth), 0);
    }
    if (k < 13 && type == I32) {
        int wide = (int)below(2);
        if (below(5) == 0) return node(UNARY, I32, wide ? 0x50 : 0x45, 0, value(wide ? I64 : I32, depth), 0, 0);
        int from = wide ? I64 : I32;
        return node(BINARY, I32, (wide ? 0x51 : 0x46) + (int)below(10), 0, value(from, depth), value(from, depth), 0);
    }
    if (k < 13) return node(UNARY, I64, 0xac + (int)below(2), 0, value(I32, depth), 0, 0);
    if (k == 13) return node(UNARY, type, (type == I32 ? 0x67 : 0x79) + (int)below(3), 0, value(type, depth), 0, 0);
    if (k == 14 && type == I32) return node(UNARY, I32, 0xa7, 0, value(I64, depth), 0, 0);
    if (k == 15) return node(TEE, type, 0, (u64)some_local(type, 0), value(type, depth), 0, 0);
    if (k < 18) {
        int op = type == I32 ? (int)below(5) : 5 + (int)below(7);
        static const u8 loads[] = {0x28, 0x2c, 0x2d, 0x2e, 0x2f, 0x29, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35};
        u64 more;
        Node *place = address(depth, &more);
        return node(LOAD, type, loads[op], more, place, 0, 0);
    }
    if (k == 18) return node(PICK, type, 0, 0, value(type, depth), value(type, depth), value(I32, depth));
    if (k == 19) return node(CHOICE, type, 0, 0, value(I32, depth), value(type, depth), value(type, depth));
    if (k == 20) return node(EARLY, type, 0, 0, value(type, depth), value(I32, depth), value(type, depth));
    if (k == 21 && type == I32) return below(3) ? node(SIZE, I32, 0, 0, 0, 0, 0) : node(GROW, I32, 0, 0, value(I32, 0), 0, 0);
    for (int tries = 0; tries < 4; tries++) {
        int f = (int)below(FUNCS);
        if (f < here && shapes[shape_of[f]].result == type)
            return node(CALL, type, 0, (u64)f, arguments(shape_of[f], depth), 0, 0);
    }
    if (type == I32 && here == FUNCS - 1 && below(2)) {
        Node *index = below(5) ? node(CONST, I32, 0, below(ENTRIES), 0, 0, 0) : value(I32, depth);
        return node(THROUGH, I32, 0, 0, arguments(0, depth), index, 0);
    }
    return node(BINARY, type, type == I32 ? 0x6a : 0x7c, 0, value(type, depth), value(type, depth), 0);
}

static Node *around[32];
static int inside, loops;
static Node *statements(int depth);
static Node *statement(int depth) {
    u32 k = below(depth > 0 ? 24 : 13);
    int type = below(2) ? I32 : I64, small = (int)below(4);
    if (k < 6) return node(SET, 0, 0, (u64)some_local(type, 0), value(type, small), 0, 0);
    if (k == 6) return node(PUT, 0, 0, type == I32 ? 0 : 1, value(type, small), 0, 0);
    if (k < 10) {
        static const u8 stores[] = {0x36, 0x3a, 0x3b, 0x37, 0x3c, 0x3d, 0x3e};
        int op = type == I32 ? (int)below(3) : 3 + (int)below(4);
        u64 more;
        Node *place = address(small, &more);
        return node(STORE, 0, stores[op], more, place, below(4) ? value(type, small) : node(CONST, type, 0, some_value(type), 0, 0, 0), 0);
    }
    if (k == 10) return node(DROP, 0, 0, 0, value(type, small), 0, 0);
    if (k < 13) {
        if (!inside) return node(DROP, 0, 0, 0, value(type, 1), 0, 0);
        Node *to = around[below((u32)inside)];
        Node *test = below(8) ? value(I32, small) : 0;
        if (below(12) == 0) return node(GIVE, 0, 0, 0, test, 0, 0);
        if (below(40) == 0) return node(STUCK, 0, 0, 0, test, 0, 0);
        return node(to->kind == LOOP && below(2) ? AGAIN : LEAVE, 0, 0, 0, test, to, 0);
    }
    depth--;
    if (k < 16) {
        Node *n = node(WHEN, 0, 0, 0, value(I32, small), 0, 0);
        around[inside++] = n;
        n->b = statements(depth);
        if (below(2)) n->c = statements(depth);
        inside--;
        return n;
    }
    if (k < 20 && loops < COUNTERS) {
        Node *n = node(LOOP, 0, 0, 1 + below(9), 0, 0, 0);
        n->op = first_local(I32) + NUMBERS - 1 - COUNTERS + loops++;
        n->type = (int)below(4);
        around[inside++] = n;
        n->b = statements(depth);
        inside--, loops--;
        return n;
    }
    Node *n = node(k < 22 ? BLOCK : SWITCH, 0, 0, 0, 0, 0, 0);
    if (n->kind == SWITCH) {
        n->a = node(BINARY, I32, 0x71, 0, value(I32, small), node(CONST, I32, 0, below(5) ? 7 : ~0u, 0, 0, 0), 0);
        n->value = below(6);
    }
    around[inside++] = n;
    Node **last = &n->b;
    for (u64 i = 0; i <= n->value; i++) {
        *last = node(SEQUENCE, 0, 0, 0, statements(depth), 0, 0);
        last = &(*last)->next;
    }
    inside--;
    return n;
}
static Node *statements(int depth) {
    Node *first = 0, **last = &first;
    for (u32 n = below(6); n; n--) *last = statement(depth), last = &(*last)->next;
    return first;
}

static int limit(void) { return first_local(I32) + NUMBERS - 1; }
static Node *labels[128];
static int kinds[128], label_count;
static void open_label(Node *n, int kind) { labels[label_count] = n, kinds[label_count++] = kind; }
static void jump(int op, Node *n, int kind) {
    int k = label_count - 1;
    while (k > 0 && (labels[k] != n || kinds[k] != kind)) k--;
    put(op), leb((u64)(label_count - 1 - k));
}
static void write_value(Node *n);
static void write_all(Node *n);
static void write_values(Node *n) {
    for (; n; n = n->next) write_value(n->a);
}
static void write_value(Node *n) {
    switch (n->kind) {
    case CONST:
        put(n->type == I32 ? 0x41 : 0x42);
        sleb(n->type == I32 ? (int32_t)n->value : (int64_t)n->value);
        return;
    case GET: put(0x20), leb(n->value); return;
    case TEE: write_value(n->a), put(0x22), leb(n->value); return;
    case GLOBAL: put(0x23), leb(n->value); return;
    case UNARY: write_value(n->a), put(n->op); return;
    case BINARY: write_value(n->a), write_value(n->b), put(n->op); return;
    case LOAD: write_value(n->a), put(n->op), put(0), leb(n->value); return;
    case PICK: write_value(n->a), write_value(n->b), write_value(n->c), put(0x1b); return;
    case CALL: write_values(n->a), put(0x10), leb(n->value); return;
    case THROUGH: write_values(n->a), write_value(n->b), put(0x11), put(0), put(0); return;
    case CHOICE:
        write_value(n->a), put(4), put(n->type), open_label(n, 0);
        write_value(n->b), put(5), write_value(n->c), put(11), label_count--;
        return;
    case EARLY:
        put(2), put(n->type), open_label(n, 0);
        write_value(n->a), write_value(n->b), put(13), put(0), put(0x1a), write_value(n->c);
        put(11), label_count--;
        return;
    case SIZE: put(0x3f), put(0); return;
    case GROW: write_value(n->a), put(0x40), put(0); return;
    }
    abort();
}
static void write_one(Node *n) {
    switch (n->kind) {
    case SET: write_value(n->a), put(0x21), leb(n->value); return;
    case PUT: write_value(n->a), put(0x24), leb(n->value); return;
    case STORE: write_value(n->a), write_value(n->b), put(n->op), put(0), leb(n->value); return;
    case DROP: write_value(n->a), put(0x1a); return;
    case WHEN:
        write_value(n->a), put(4), put(0x40), open_label(n, 0);
        write_all(n->b);
        if (n->c) put(5), write_all(n->c);
        put(11), label_count--;
        return;
    case BLOCK:
        put(2), put(0x40), open_label(n, 0);
        write_all(n->b->a);
        put(11), label_count--;
        return;
    case LOOP:
        put(0x41), sleb(n->type < 2 ? (int64_t)n->value : 0), put(0x21), leb((u64)n->op);
        if (n->type) {
            put(2), put(0x40), open_label(n, 0), put(3), put(0x40), open_label(n, 3), put(2), put(0x40), open_label(n, 1);
            write_all(n->b);
            put(11), label_count--;
            if (n->type == 3) put(0x41), sleb((int64_t)n->value), put(0x21), leb((u64)limit());
            if (n->type == 3) put(0x20), leb((u64)limit());
            put(0x20), leb((u64)n->op), put(0x41), put(1), put(n->type == 1 ? 0x6b : 0x6a), put(0x22), leb((u64)n->op);
            if (n->type == 2) put(0x41), sleb((int64_t)n->value);
            if (n->type > 1) put(0x47);
            put(13), put(0), put(11), put(11), label_count -= 2;
            return;
        }
        put(2), put(0x40), open_label(n, 0);
        put(3), put(0x40), open_label(n, 1);
        put(0x20), leb((u64)n->op), put(0x45), put(13), put(1);
        put(0x20), leb((u64)n->op), put(0x41), put(1), put(0x6b), put(0x21), leb((u64)n->op);
        write_all(n->b);
        put(12), put(0), put(11), put(11), label_count -= 2;
        return;
    case SWITCH: {
        int count = (int)n->value + 1;
        put(2), put(0x40), open_label(n, 0);
        for (int k = 0; k < count; k++) put(2), put(0x40), open_label(n, 2);
        write_value(n->a), put(14), leb((u64)count - 1);
        for (int k = 0; k < count; k++) leb((u64)k);
        for (Node *part = n->b; part; part = part->next) put(11), label_count--, write_all(part->a);
        put(11), label_count--;
        return;
    }
    case LEAVE:
    case AGAIN:
        if (n->a) write_value(n->a);
        jump(n->a ? 13 : 12, n->b, n->kind == AGAIN);
        return;
    case GIVE:
    case STUCK: {
        if (n->a) write_value(n->a), put(4), put(0x40), label_count++;
        if (n->kind == STUCK) put(0);
        else if (shapes[shape_of[here]].result) {
            if (shapes[shape_of[here]].result == I32) put(0x41), put(17), put(15);
            else put(0x42), put(17), put(15);
        } else put(15);
        if (n->a) put(11), label_count--;
        return;
    }
    }
    abort();
}
static void write_all(Node *n) {
    for (; n; n = n->next) write_one(n);
}

static void write_module(void) {
    made = 0;
    for (const char *c = "\0asm\1\0\0"; made < 8; c++) put(*c);
    put(1);
    u32 part = open_part();
    leb(SHAPES);
    for (int k = 0; k < SHAPES; k++) {
        put(0x60), leb((u64)shapes[k].count);
        for (int j = 0; j < shapes[k].count; j++) put(shapes[k].types[j]);
        leb(shapes[k].result != 0);
        if (shapes[k].result) put(shapes[k].result);
    }
    close_part(part), put(3), part = open_part();
    leb(FUNCS);
    for (int f = 0; f < FUNCS; f++) leb((u64)shape_of[f]);
    close_part(part);
    for (const char *c = "\4\4\1\160\0"; *c || c[-1] == 112; c++) put(*c);
    put(ENTRIES);
    put(5), put(4), put(1), put(1), put(1), put(PAGES);
    put(6), part = open_part();
    leb(2), put(I32), put(1), put(0x41), put(5), put(11), put(I64), put(1), put(0x42), put(0x79), put(11);
    close_part(part), put(7), part = open_part();
    leb(FUNCS + 1), put(6);
    for (const char *c = "memory"; *c; c++) put(*c);
    put(2), put(0);
    for (int f = 0; f < FUNCS; f++) put(2), put('f'), put('0' + f), put(0), leb((u64)f);
    close_part(part), put(9), part = open_part();
    int count = 0;
    for (int k = 0; k < ENTRIES; k++) count += table[k] >= 0;
    leb((u64)count);
    for (int k = 0; k < ENTRIES; k++)
        if (table[k] >= 0) put(0), put(0x41), put(k), put(11), put(1), leb((u64)table[k]);
    close_part(part), put(10), part = open_part();
    leb(FUNCS);
    for (here = 0; here < FUNCS; here++) {
        u32 whole = open_part();
        leb(here & 1 ? 3 : 2), leb(NUMBERS), put(I32), leb(WIDES), put(I64);
        if (here & 1) leb(EXTRA), put(I32);
        label_count = 1;
        write_all(bodies[here]);
        if (gives[here]) write_value(gives[here]);
        put(11);
        close_part(whole);
    }
    close_part(part), put(11), part = open_part();
    leb(1), put(0), put(0x41), put(3), put(11), put(5);
    for (int k = 0; k < 5; k++) put("wasm!"[k]);
    close_part(part);
}

static u8 image[PAGES * PAGE];
static u64 globals[2], size;
static jmp_buf stop;
static long budget;
static void fault(int why) { longjmp(stop, why); }

static u64 number(int op, u64 a, u64 b) {
    if (op >= 0x51 && op <= 0x5a) {
        int64_t x = (int64_t)a, y = (int64_t)b;
        switch (op - 0x51) {
        case 0: return a == b; case 1: return a != b; case 2: return x < y; case 3: return a < b; case 4: return x > y;
        case 5: return a > b; case 6: return x <= y; case 7: return a <= b; case 8: return x >= y; default: return a >= b;
        }
    }
    if (op >= 0x46 && op <= 0x4f) return number(op + 11, (u64)(int32_t)a, (u64)(int32_t)b);
    if (op >= 0x6a && op <= 0x78) {
        u32 x = (u32)a, y = (u32)b;
        if (op >= 0x6d && op <= 0x70 && y == 0) fault(BY_ZERO);
        switch (op) {
        case 0x6a: return x + y; case 0x6b: return x - y; case 0x6c: return x * y;
        case 0x6d: if (x == 1u << 31 && y == ~0u) fault(OVERFLOW); return (u32)((int32_t)x / (int32_t)y);
        case 0x6e: return x / y; case 0x6f: return y == ~0u ? 0 : (u32)((int32_t)x % (int32_t)y); case 0x70: return x % y;
        case 0x71: return x & y; case 0x72: return x | y; case 0x73: return x ^ y; case 0x74: return x << (y & 31);
        case 0x75: return (u32)((int32_t)x >> (y & 31)); case 0x76: return x >> (y & 31);
        case 0x77: return x << (y & 31) | x >> (-y & 31); default: return x >> (y & 31) | x << (-y & 31);
        }
    }
    if (op >= 0x7f && op <= 0x82 && b == 0) fault(BY_ZERO);
    switch (op) {
    case 0x7c: return a + b; case 0x7d: return a - b; case 0x7e: return a * b;
    case 0x7f: if (a == 1ull << 63 && b == ~0ull) fault(OVERFLOW); return (u64)((int64_t)a / (int64_t)b);
    case 0x80: return a / b; case 0x81: return b == ~0ull ? 0 : (u64)((int64_t)a % (int64_t)b); case 0x82: return a % b;
    case 0x83: return a & b; case 0x84: return a | b; case 0x85: return a ^ b; case 0x86: return a << (b & 63);
    case 0x87: return (u64)((int64_t)a >> (b & 63)); case 0x88: return a >> (b & 63);
    case 0x89: return a << (b & 63) | a >> (-b & 63); case 0x8a: return a >> (b & 63) | a << (-b & 63);
    case 0x45: case 0x50: return a == 0;
    case 0x67: return a ? (u64)__builtin_clz((u32)a) : 32; case 0x68: return a ? (u64)__builtin_ctz((u32)a) : 32;
    case 0x79: return a ? (u64)__builtin_clzll(a) : 64; case 0x7a: return a ? (u64)__builtin_ctzll(a) : 64;
    case 0x69: case 0x7b: return (u64)__builtin_popcountll(a);
    case 0xa7: return (u32)a; case 0xac: return (u64)(int32_t)a; case 0xad: return a;
    }
    abort();
}
static int width(int op) {
    static const u8 widths[] = {4, 8, 0, 0, 1, 1, 2, 2, 1, 1, 2, 2, 4, 4, 4, 8, 0, 0, 1, 2, 1, 2, 4};
    return widths[op - 0x28];
}
static u8 *reach(u64 a, int n) {
    if (a + (u64)n > size) fault(OUTSIDE);
    return image + a;
}

typedef struct { u64 v[LOCALS]; int f, how; Node *to; u64 given; } Frame;
static u64 invoke(int f, const u64 *args, int depth);
static u64 eval(Frame *r, Node *n, int depth) {
    u64 a, b, c, args[3];
    if (--budget < 0) fault(100);
    switch (n->kind) {
    case CONST: return n->value;
    case GET: return r->v[n->value];
    case TEE: return a = eval(r, n->a, depth), r->v[n->value] = a;
    case GLOBAL: return globals[n->value];
    case UNARY: return number(n->op, eval(r, n->a, depth), 0);
    case BINARY: return a = eval(r, n->a, depth), b = eval(r, n->b, depth), number(n->op, a, b);
    case LOAD: {
        int k = width(n->op);
        a = eval(r, n->a, depth) + n->value, b = 0;
        memcpy(&b, reach(a, k), (size_t)k);
        switch (n->op) {
        case 0x2c: return (u32)(int8_t)b; case 0x2e: return (u32)(int16_t)b;
        case 0x30: return (u64)(int8_t)b; case 0x32: return (u64)(int16_t)b; case 0x34: return (u64)(int32_t)b;
        }
        return b;
    }
    case PICK: return a = eval(r, n->a, depth), b = eval(r, n->b, depth), c = eval(r, n->c, depth), c ? a : b;
    case CHOICE: return eval(r, n->a, depth) ? eval(r, n->b, depth) : eval(r, n->c, depth);
    case EARLY: return a = eval(r, n->a, depth), eval(r, n->b, depth) ? a : eval(r, n->c, depth);
    case SIZE: return size / PAGE;
    case GROW:
        a = eval(r, n->a, depth), b = size / PAGE;
        if (a > PAGES - b) return ~0u;
        size += a * PAGE;
        return b;
    case CALL:
    case THROUGH: {
        int k = 0;
        for (Node *x = n->a; x; x = x->next) args[k++] = eval(r, x->a, depth);
        int f = (int)n->value;
        if (n->kind == THROUGH) {
            a = eval(r, n->b, depth);
            if (a >= ENTRIES) fault(UNDEFINED);
            f = table[a];
            if (f < 0) fault(UNINITIALIZED);
            if (shape_of[f] != 0) fault(MISMATCH);
        }
        return invoke(f, args, depth + 1);
    }
    }
    abort();
}
static int run(Frame *r, Node *n, int depth);
static int one(Frame *r, Node *n, int depth) {
    u64 a, b;
    if (--budget < 0) fault(100);
    switch (n->kind) {
    case SET: r->v[n->value] = eval(r, n->a, depth); return 0;
    case PUT: globals[n->value] = eval(r, n->a, depth); return 0;
    case STORE:
        a = eval(r, n->a, depth), b = eval(r, n->b, depth);
        memcpy(reach(a + n->value, width(n->op)), &b, (size_t)width(n->op));
        return 0;
    case DROP: eval(r, n->a, depth); return 0;
    case WHEN:
        if (run(r, eval(r, n->a, depth) ? n->b : n->c, depth)) return r->to != n || r->how != LEAVE;
        return 0;
    case BLOCK: return run(r, n->b->a, depth) && (r->to != n || r->how != LEAVE);
    case LOOP:
        if (n->type) {
            r->v[n->op] = n->type == 1 ? n->value : 0;
            do {
                if (run(r, n->b, depth)) {
                    if (r->to != n) return 1;
                    if (r->how == LEAVE) return 0;
                }
                r->v[n->op] = (u32)(n->type == 1 ? r->v[n->op] - 1 : r->v[n->op] + 1);
                if (n->type == 3) r->v[shapes[shape_of[r->f]].count + NUMBERS - 1] = n->value;
            } while (r->v[n->op] != (n->type == 1 ? 0 : n->value));
            return 0;
        }
        for (r->v[n->op] = n->value; r->v[n->op];) {
            r->v[n->op]--;
            if (!run(r, n->b, depth)) continue;
            if (r->to != n) return 1;
            if (r->how == LEAVE) return 0;
        }
        return 0;
    case SWITCH: {
        a = eval(r, n->a, depth);
        if (a > n->value) a = n->value;
        for (Node *part = n->b; part; part = part->next) {
            if (a) { a--; continue; }
            if (run(r, part->a, depth)) return r->to != n || r->how != LEAVE;
        }
        return 0;
    }
    case LEAVE: case AGAIN: case GIVE: case STUCK:
        if (n->a && !eval(r, n->a, depth)) return 0;
        if (n->kind == STUCK) fault(REACHED);
        r->how = n->kind, r->to = n->kind == GIVE ? 0 : n->b, r->given = 17;
        return 1;
    }
    abort();
}
static int run(Frame *r, Node *n, int depth) {
    for (; n; n = n->next)
        if (one(r, n, depth)) return 1;
    return 0;
}
static u64 invoke(int f, const u64 *args, int depth) {
    Frame r = {.f = f};
    for (int k = 0; k < shapes[shape_of[f]].count; k++) r.v[k] = args[k];
    if (run(&r, bodies[f], depth)) return r.given;
    return gives[f] ? eval(&r, gives[f], depth) : 0;
}

static void make_program(void) {
    used = 0;
    for (here = 0; here < FUNCS; here++) {
        shape_of[here] = here == FUNCS - 1 ? 0 : (int)below(SHAPES);
        inside = loops = 0;
        bodies[here] = statements(3);
        int result = shapes[shape_of[here]].result;
        gives[here] = result ? value(result, 3) : 0;
    }
    for (int k = 0; k < ENTRIES; k++) table[k] = below(4) ? (int)below(FUNCS - 1) : -1;
    write_module();
}

static void die(const char *what, u64 a, u64 b, u64 start) {
    printf("%s: %llu, expected %llu, seed %llu\n", what, (unsigned long long)a, (unsigned long long)b, (unsigned long long)start);
    exit(1);
}

static int compare(u64 start, int *trapped) {
    const u8 *s = memcpy(at(made), out, made);
    Two got = wasm_load(m, WORDS, work, WORK, s, made);
    if (got.x != OK) die("load", got.x, got.y, start);
    got = wasm_open(m, WORDS, mem, PAGES * PAGE, s, made);
    if (got.x != OK) die("open", got.x, OK, start);
    memset(image, 0, sizeof image), memcpy(image + 3, "wasm!", 5);
    globals[0] = 5, globals[1] = (u64)-7, size = PAGE;
    for (int turn = 0; turn < 4; turn++) {
        u8 name[2] = {'f', (u8)('0' + FUNCS - 1)};
        got = wasm_find(m, WORDS, s, made, name, 2);
        if (got.x != 0 || got.y != FUNCS - 1) die("find", got.y, FUNCS - 1, start);
        u64 args[3] = {some_value(I32), some_value(I32), 0};
        volatile u64 want = 0;
        wasm_call(m, WORDS, FUNCS - 1);
        stack[0] = args[0], stack[1] = args[1];
        budget = 200000;
        int why = setjmp(stop);
        if (!why) want = invoke(FUNCS - 1, args, 0);
        got = wasm_run(m, WORDS, stack, STACK, mem, PAGES * PAGE, 4000000);
        if (why == 100) return 0;
        if (why ? got.x != TRAP || got.y != (u64)why : got.x != DONE) die("end", got.x * 100 + got.y, (u64)why, start);
        if (!why && stack[0] != want) die("result", stack[0], want, start);
        if (m[m[GLOBALS]] != globals[0] || m[m[GLOBALS] + 2] != globals[1]) die("global", m[m[GLOBALS]], globals[0], start);
        if (memcmp(mem, image, size)) die("memory", 0, 0, start);
        *trapped += why != 0;
    }
    for (int turn = 0; turn < 4; turn++) {
        wasm_call(m, WORDS, FUNCS - 1);
        stack[0] = roll() << 20 ^ roll(), stack[1] = roll() << 20 ^ roll();
        wasm_run(m, WORDS, stack, STACK, mem, PAGES * PAGE, 100000);
    }
    return 1;
}

static void damage(long *counts) {
    u32 n = made;
    u8 *s = memcpy(at(n), out, n);
    for (u32 k = 1 + below(3); k; k--) {
        u32 place = below(4) ? below(n) : below(n < 120 ? n : 120);
        s[place] = below(3) ? (u8)roll() : s[place] ^ (u8)(1u << below(8));
    }
    if (below(20) == 0) n = below(n), memmove(at(n), s, n), s = at(n);
    u64 words = below(10) ? WORDS : below(WORDS), room = below(10) ? WORK : below(WORK);
    Two got = wasm_load(m + WORDS - words, words, work + WORK - room, room, s, n);
    counts[got.x]++;
    if (got.x != OK) return;
    u64 bytes = below(10) ? PAGES * PAGE : below(PAGES * PAGE), depth = below(10) ? STACK : below(STACK);
    got = wasm_open(m + WORDS - words, words, mem + PAGES * PAGE - bytes, bytes, s, n);
    if (got.x != OK) return;
    for (int f = 0; f < 9; f++) {
        wasm_call(m + WORDS - words, words, (u64)f);
        got = wasm_run(m + WORDS - words, words, stack + STACK - depth, depth, mem + PAGES * PAGE - bytes, bytes, 20000);
        counts[5 + got.x]++;
    }
}

static void bare(void) {
    static const u8 text[] = {0, 'a', 's', 'm', 1, 0, 0, 0, 1, 8, 2, 0x60, 0, 0, 0x60, 1, 0x7f, 0, 10, 1, 0};
    for (u32 n = 8; n <= sizeof text; n++) {
        Two got = wasm_load(m, WORDS, work, WORK, memcpy(at(n), text, n), n);
        u64 want = n == 8 || n == 18 || n == 21 ? OK : INVALID;
        if (got.x != want) die("bare", got.x, want, n);
        if (got.x == OK && wasm_open(m, WORDS, mem, 0, at(n), n).x != OK) die("bare open", 1, 0, n);
    }
}

static void large(void) {
    made = 0;
    for (const char *c = "\0asm\1\0\0"; made < 8; c++) put(*c);
    for (const char *c = "\1\4\1\140\0"; *c || c[-1] == 96; c++) put(*c);
    put(0), put(3), put(2), put(1), put(0), put(10);
    u32 part = open_part();
    put(1);
    u32 whole = open_part();
    put(0);
    for (int k = 0; k < 5000; k++) put(2), put(0x40);
    for (int k = 0; k < 5000; k++) put(0x20 + 1 - 1), put(0), put(0x1a);
    close_part(whole), close_part(part);
    Two got = wasm_load(m, WORDS, work, WORK, memcpy(at(made), out, made), made);
    if (got.x != FULL && got.x != INVALID) die("large", got.x, FULL, 0);
}

static const struct { u8 op, bytes, kind; } accesses[] = {
    {0x28, 4, 0}, {0x29, 8, 0}, {0x2c, 1, 1}, {0x2d, 1, 0}, {0x2e, 2, 1}, {0x2f, 2, 0}, {0x30, 1, 2}, {0x31, 1, 0},
    {0x32, 2, 2}, {0x33, 2, 0}, {0x34, 4, 2}, {0x35, 4, 0}, {0x36, 4, 3}, {0x37, 8, 4}, {0x3a, 1, 3}, {0x3b, 2, 3},
    {0x3c, 1, 4}, {0x3d, 2, 4}, {0x3e, 4, 4},
};
enum { ACCESSES = sizeof accesses / sizeof *accesses, FORMS = 6 };

static void high_bits(u64 start) {
    static const u32 offsets[] = {0, 1, 7, 300, PAGE - 4, 1 << 24, (1 << 24) + 5, 0x7fffffff, 0xfffffff8, 0xffffffff};
    static const u32 ends[] = {0, PAGES * PAGE, PAGE, 1u << 31, 1u << 24};
    u32 offset[ACCESSES * FORMS], more[ACCESSES * FORMS];
    made = 0;
    for (const char *c = "\0asm\1\0\0"; made < 8; c++) put(*c);
    put(1), put(8), put(1), put(0x60), put(3), put(I32), put(I32), put(I64), put(1), put(I64);
    put(3);
    u32 part = open_part();
    leb(ACCESSES * FORMS);
    for (int f = 0; f < ACCESSES * FORMS; f++) put(0);
    close_part(part), put(5), put(4), put(1), put(1), put(PAGES), put(PAGES), put(10), part = open_part();
    leb(ACCESSES * FORMS);
    for (int f = 0; f < ACCESSES * FORMS; f++) {
        int form = f % FORMS, kind = accesses[f / FORMS].kind;
        offset[f] = below(2) ? 0 : offsets[below(10)];
        more[f] = below(2) ? below(4096) : below(2) ? 0u - 1 - below(4096) : (u32)roll();
        u32 whole = open_part();
        put(0), put(0x20), put(0);
        if (form == 1) put(0x41), sleb((int32_t)more[f]), put(0x6a);
        if (form == 2) put(0x20), put(1), put(0x6a);
        if (form == 3) put(0x41), put(2), put(0x74);
        if (form == 4) put(0x20), put(1), put(0x6b);
        if (form == 5) put(0x20), put(1), put(0x6c);
        if (kind > 2) put(0x20), put(kind - 2);
        put(accesses[f / FORMS].op), put(0), leb(offset[f]);
        if (kind > 2) put(0x42), put(0);
        else if (accesses[f / FORMS].op < 0x30 && accesses[f / FORMS].op != 0x29) put(0xad);
        put(11), close_part(whole);
    }
    close_part(part);
    const u8 *s = memcpy(at(made), out, made);
    Two got = wasm_load(m, WORDS, work, WORK, s, made);
    if (got.x != OK) die("load of the accesses", got.x, got.y, start);
    if (wasm_open(m, WORDS, mem, PAGES * PAGE, s, made).x != OK) die("open of the accesses", 0, 0, start);
    memset(image, 0, sizeof image);
    for (int round = 0; round < 20 * ACCESSES * FORMS; round++) {
        int f = (int)below(ACCESSES * FORMS), form = f % FORMS, bytes = accesses[f / FORMS].bytes, kind = accesses[f / FORMS].kind;
        u32 want = ends[below(5)] + below(40) - 20, b = below(3) ? below(5) : (u32)roll(), a = (want - offset[f]);
        if (below(4) == 0) want = below(PAGES * PAGE), a = want - offset[f];
        if (form == 1) a -= more[f];
        if (form == 2) a -= b;
        if (form == 3) a = a >> 2 | (u32)below(4) << 30;
        if (form == 4) a += b;
        if (form == 5) b = below(4) ? 1 : b;
        u64 value = roll() << 20 ^ roll();
        u32 place = form == 1 ? a + more[f] : form == 2 ? a + b : form == 3 ? a << 2 : form == 4 ? a - b : form == 5 ? a * b : a;
        u64 here_now = (u64)place + offset[f], loaded = 0;
        int fits = here_now + (u64)bytes <= PAGES * PAGE;
        wasm_call(m, WORDS, (u64)f);
        stack[0] = a | (below(8) ? roll() << 32 : 0xffffffffull << 32), stack[1] = b | roll() << 32, stack[2] = value;
        u64 stored = kind == 4 ? value : b;
        got = wasm_run(m, WORDS, stack, STACK, mem, PAGES * PAGE, 100);
        if (got.x != (fits ? DONE : TRAP) || (!fits && got.y != OUTSIDE)) die("end of an access", got.x, (u64)f, start);
        if (!fits) continue;
        if (kind > 2) { memcpy(image + here_now, &stored, (size_t)bytes); continue; }
        memcpy(&loaded, image + here_now, (size_t)bytes);
        if (kind && loaded >> (8 * bytes - 1)) loaded |= ~0ull << (8 * bytes);
        if (kind == 1) loaded = (u32)loaded;
        if (stack[0] != loaded) die("loaded value", stack[0], loaded, (u64)f);
    }
    if (memcmp(mem, image, sizeof image)) die("memory of the accesses", 0, 0, start);
}

int main(int count, char **args) {
    m = guarded(8 * WORDS), work = guarded(8 * WORK), stack = guarded(8 * STACK);
    mem = guarded(PAGES * PAGE), text = guarded(TEXT);
    long rounds = count > 1 ? atol(args[1]) : 2000, whole = 0;
    u64 from = count > 2 ? strtoull(args[2], 0, 10) : 1;
    int trapped = 0;
    long counts[10] = {0};
    bare();
    large();
    for (u64 k = from; k < from + (u64)rounds; k++) {
        seed = k * 0x9e3779b97f4a7c15ull | 1;
        roll();
        if (k % 20 == 0) high_bits(k);
        make_program();
        if (count > 3) {
            char name[200];
            snprintf(name, sizeof name, "%s/%llu.wasm", args[3], (unsigned long long)k);
            FILE *file = fopen(name, "wb");
            fwrite(out, 1, made, file), fclose(file);
        }
        whole += compare(k, &trapped);
        for (int j = 0; j < 20; j++) damage(counts);
    }
    printf("%ld programs equal, %d calls trapped\ndamaged:", whole, trapped);
    for (int k = 0; k < 10; k++) printf(" %ld", counts[k]);
    printf("\n");
    return whole < rounds / 2 || trapped == 0 || counts[INVALID] == 0 || counts[5 + DONE] == 0;
}
