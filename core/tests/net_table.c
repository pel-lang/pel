#include "net.h"

uint64_t table_run(uint64_t *t, uint64_t tn, uint8_t *m, uint64_t mn, const uint8_t *p, uint64_t pn, const uint64_t *acts, uint64_t an);

enum { FIND_NEXT = 2, RNXT = 33, PLACE = 48, KEYS = 24 };
enum { NEW, READY, TELL, FINISH, STORE };
static const uint64_t BASE = 1ull << 32;

static uint64_t chain(const uint64_t *t, uint64_t c) {
    uint64_t n = 0;
    for (; c; c = t[c + FIND_NEXT]) {
        CHECK(c >= t[TABLE] && (c - t[TABLE]) % SLOT == 0 && (c - t[TABLE]) / SLOT < t[CONNS]);
        CHECK(++n <= t[CONNS]);
    }
    return n;
}

static void round_of(void) {
    uint64_t conns = 1 + draw(20), side = 2048ull << draw(4), many = draw(120), pn = draw(4) ? draw(3000) : draw(70000);
    uint64_t tn = cells(conns) + draw(3), mn = conns * side * 2 + draw(3), an = SETTINGS + many * 2 + draw(2);
    uint64_t *t = (uint64_t *)fenced(tn * 8), *acts = (uint64_t *)fenced(an * 8);
    uint8_t *m = fenced(mn), *p = fenced(pn);
    for (uint64_t i = 0; i < tn; i++) t[i] = draw(0);
    for (uint64_t i = 0; i < pn; i++) p[i] = (uint8_t)draw(256);
    memset(acts, 0, an * 8);
    acts[NOW] = draw(1000);
    acts[LOCAL - 1] = 1 + draw(1 << 30);
    acts[MTU - 1] = 576 + draw(60000);
    acts[KEY0 - 1] = draw(0), acts[KEY1 - 1] = draw(0);
    acts[CONNS - 1] = conns, acts[SIDE - 1] = side;
    int whole = !draw(4);
    for (uint64_t i = 0; i < many; i++) {
        uint64_t body = draw(pn + 1), position = body + 1, kind = draw(5);
        if (whole) kind = i ? STORE : NEW;
        else if (!draw(4)) position = draw(0) & 0xffffffff;
        if (whole && i == many - 1) body = 0, position = 1;
        acts[SETTINGS + 2 * i] = kind == STORE ? STORE | body << 3 | position << 19 : kind | draw(64) << 3;
        if (kind == STORE && !whole && !draw(5)) acts[SETTINGS + 2 * i] |= 1ull << 63;
        acts[SETTINGS + 2 * i + 1] = whole ? 7 : draw(KEYS);
    }
    CHECK(table_run(t, tn, m, mn, p, pn, acts, an) == many);
    uint64_t live = chain(t, t[FREE]);
    for (uint64_t i = 0; i <= t[BUCKET_MASK]; i++) live += chain(t, t[BUCKETS + i]);
    CHECK(live <= conns);
    if (whole && many > 1 && pn < 65536) {
        uint64_t c = 0;
        for (uint64_t i = 0; i <= t[BUCKET_MASK]; i++) c |= t[BUCKETS + i];
        uint64_t n = t[c + RNXT] - BASE - 1;
        CHECK(n == (pn < side ? pn : side));
        for (uint64_t i = 0; i < n; i++) CHECK(m[t[c + PLACE] + side + ((i + 1) & (side - 1))] == p[i]);
    }
    CHECK(!table_run(t, tn, m, conns * side * 2 - 1, p, pn, acts, an));
    CHECK(!table_run(t, cells(conns) - 1, m, mn, p, pn, acts, an));
    CHECK(!table_run(t, tn, m, mn, p, pn, acts, SETTINGS - 1));
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    struct { uint8_t *at; size_t n; } all[] = {{(uint8_t *)t, tn * 8}, {(uint8_t *)acts, an * 8}, {m, mn}, {p, pn}};
    for (int i = 0; i < 4; i++) {
        size_t size = (all[i].n + page - 1) / page * page;
        munmap(all[i].at + all[i].n - size - page, size + 2 * page);
    }
}

int main(void) {
    first_seed = seed;
    for (int i = 0; i < 4000; i++) round_of();
    return 0;
}
