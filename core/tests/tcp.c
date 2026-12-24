#include "net.h"
#include "rules.h"

enum { MOST = 9014, PORT = 80, LINKS = 1 << 14, STREAMS = 64 };

typedef struct {
    uint64_t *t, *was, tn;
    uint8_t *m, *d, *in;
    uint64_t mn, dn;
} Host;

typedef struct {
    uint64_t at, order;
    uint32_t size;
    int to;
    uint8_t *bytes;
} Packet;

typedef struct {
    uint64_t id, sent, got, goal;
    uint8_t *text;
    int open, shut, finished, ended, reason, left;
} End;

typedef struct {
    End end[2];
    int aborted;
} Stream;

static Host host[2];
static Packet line[LINKS];
static size_t lines;
static uint64_t now, order, packets, bytes, quit;
static Stream streams[STREAMS];
static size_t many;
static int loss, twice, damage, jitter, delay, noisy;
static const uint8_t address[2][4] = {{10, 0, 0, 1}, {10, 0, 0, 2}};

static int sooner(const Packet *a, const Packet *b) { return a->at < b->at || (a->at == b->at && a->order < b->order); }

static void add(Packet x) {
    CHECK(lines < LINKS);
    size_t i = lines++;
    while (i && sooner(&x, &line[(i - 1) / 2])) line[i] = line[(i - 1) / 2], i = (i - 1) / 2;
    line[i] = x;
}

static Packet take(void) {
    Packet top = line[0], x = line[--lines];
    size_t i = 0;
    for (;;) {
        size_t c = 2 * i + 1;
        if (c >= lines) break;
        if (c + 1 < lines && sooner(&line[c + 1], &line[c])) c++;
        if (!sooner(&line[c], &x)) break;
        line[i] = line[c];
        i = c;
    }
    line[i] = x;
    return top;
}

static void show(const char *what, int from, const uint8_t *p, uint32_t n) {
    const uint8_t *ip = p + host[0].t[LINK], *h = ip + 20;
    if (host[0].t[LINK] && get16(p + 12) != 0x800) {
        printf("%.6f %s %d arp\n", (double)now / 1e6, what, from);
        return;
    }
    size_t head = (size_t)(h[12] >> 4) * 4, size = get16(ip + 2) - 20 - head;
    printf("%.6f %s %d %u>%u %s%s%s%s seq %u ack %u win %u len %zu", (double)now / 1e6, what, from, get16(h), get16(h + 2), h[13] & 2 ? "S" : "",
           h[13] & 1 ? "F" : "", h[13] & 4 ? "R" : "", h[13] & 16 ? "." : "", get32(h + 4), get32(h + 8), get16(h + 14), size);
    for (size_t i = 24; i + 8 <= head && h[20] == 1 && h[22] == 5; i += 8) printf(" [%u %u]", get32(h + i), get32(h + i + 4));
    puts("");
    (void)n;
}

static void carry(int from, const uint8_t *p, uint32_t n) {
    packets++;
    if (noisy > 1) show("sends", from, p, n);
    for (int copies = (int)draw(100) < twice ? 2 : 1; copies--;) {
        if ((int)draw(100) < loss) {
            if (noisy > 1) show("lost", from, p, n);
            continue;
        }
        Packet x = {now + (uint64_t)delay + draw((uint64_t)jitter + 1), order++, n, !from, malloc(n)};
        memcpy(x.bytes, p, n);
        if ((int)draw(100) < damage) {
            size_t head = host[0].t[LINK];
            if (head && get16(p + 12) != 0x800) {
                free(x.bytes);
                continue;
            }
            x.bytes[head + draw(n - head)] ^= (uint8_t)(1 + draw(255));
        }
        add(x);
    }
}

static void give(int h, uint64_t used) {
    CHECK(used <= host[h].dn);
    for (uint64_t at = 0; at < used;) {
        uint32_t n = word32(host[h].d + at);
        CHECK(n > host[h].t[LINK] && n <= host[h].t[MTU] + host[h].t[LINK] && at + 4 + n <= used);
        carry(h, host[h].d + at + 4, n);
        at += (n + 7) / 4 * 4;
    }
}

static uint64_t states[11];

static uint64_t bucket(const uint64_t *t, uint64_t key) {
    uint64_t h = (key ^ t[KEY0]) * (t[KEY1] | 1);
    return BUCKETS + ((h ^ h >> 29) >> 32 & t[BUCKET_MASK]);
}

static uint64_t found(const uint64_t *t, uint64_t c) {
    uint64_t at = t[bucket(t, t[c + 1])];
    for (uint64_t i = 0; i < t[CONNS] && at && t[at + 1] != t[c + 1]; i++) at = t[at + 2];
    return at;
}

static void watch(int h) {
    Host *x = &host[h];
    N n = (N)x->tn;
    if (!rule_link_right(x->t, n) || !rule_base_right(x->t, n, x->m, (N)x->mn)) failed(__FILE__, __LINE__, "base");
    if (!rule_table_right(x->t, n) || !rule_heads_right(x->t, n)) failed(__FILE__, __LINE__, "table");
    uint64_t whole = 0, live = 0;
    for (uint64_t i = 0; i <= x->t[BUCKET_MASK]; i++)
        for (uint64_t c = x->t[BUCKETS + i]; c; c = x->t[c + 2]) CHECK(++whole <= x->t[CONNS]);
    for (uint64_t k = 0; k < x->t[CONNS]; k++) {
        N c = (N)(x->t[TABLE] + k * SLOT);
        states[x->t[c]]++;
        if (!rule_slot_safe(x->t, n, c) || !rule_links_safe(x->t, n, c)) {
            fprintf(stderr, "slot %llu state %llu numbers %d send %d receive %d end %d", (unsigned long long)k, (unsigned long long)x->t[c],
                rule_numbers_safe(x->t, n, c), rule_send_right(x->t, n, c), rule_receive_right(x->t, n, c), rule_end_right(x->t, n, c));
            failed(__FILE__, __LINE__, "safe");
        }
        if (x->t[c]) live++, CHECK(found(x->t, (uint64_t)c) == (uint64_t)c);
        if (rule_slot_right(x->t, n, c) && rule_slot_kept(x->was, n, x->t, n, c)) continue;
#define SAY(rule) fprintf(stderr, " " #rule " %d", rule_##rule(x->t, n, c))
        fprintf(stderr, "host %d slot %llu wake %llu now %llu:", h, (unsigned long long)k, (unsigned long long)x->t[WAKE], (unsigned long long)now);
        SAY(placed), SAY(links_right), SAY(lists_right), SAY(send_right), SAY(receive_right), SAY(end_right), SAY(numbers_right), SAY(holes_right);
        SAY(marks_right), SAY(begun), SAY(leaving), SAY(owes), SAY(state_right), SAY(sizes_right), SAY(timers_right);
        fprintf(stderr, " kept %d\n", rule_slot_kept(x->was, n, x->t, n, c));
        for (int i = 0; i < 75; i++) fprintf(stderr, "%d: %llx %llx%s", i, (unsigned long long)x->was[c + i], (unsigned long long)x->t[c + i], i % 6 == 5 ? "\n" : ", ");
        failed(__FILE__, __LINE__, "slot");
    }
    CHECK(whole == live);
    memcpy(x->was, x->t, x->tn * 8);
}

static void right(int h) {
    Host *x = &host[h];
    N n = (N)x->tn;
    watch(h);
    if (draw(200)) return;
    for (size_t i = 0; i < many; i++) {
        End *w = &streams[i].end[h], *other = &streams[i].end[!h];
        uint64_t c = x->t[TABLE] + (w->id & 65535) * SLOT;
        if (!w->id || x->t[c + 3] != w->id) continue;
        CHECK(rule_sender_holds(x->t, n, x->m, (N)x->mn, (N)c, w->text, (N)w->goal));
        CHECK(rule_receiver_holds(x->t, n, x->m, (N)x->mn, (N)c, other->text, (N)other->goal));
    }
}

static void step(int h, const uint8_t *p, size_t n) {
    Host *x = &host[h];
    x->t[NOW] = now;
    uint8_t *q = x->in + MOST - n;
    if (n) memcpy(q, p, n);
    for (int i = 0;; i++) {
        Two r = net_step(x->t, x->tn, x->m, x->mn, q, n, x->d, x->dn);
        give(h, r.a);
        right(h);
        if (!(r.b & MORE)) break;
        CHECK(i < 10000);
        n = 0;
    }
    CHECK(x->t[WAKE] > now);
}

static uint64_t end(int h, uint64_t id, uint64_t how) {
    uint64_t r = net_end(host[h].t, host[h].tn, id, how);
    watch(h);
    return r;
}

static End *whose(int h, uint64_t id) {
    for (size_t i = 0; i < many; i++)
        if (streams[i].end[h].id == id) return &streams[i].end[h];
    return 0;
}

static void events(int h) {
    Host *x = &host[h];
    for (;;) {
        Two e = net_event(x->t, x->tn);
        watch(h);
        if (!e.a) return;
        End *w = whose(h, e.a);
        if (e.b & ACCEPTED) {
            CHECK(h == 1 && !w);
            Two peer = net_peer(x->t, x->tn, e.a);
            CHECK(peer.b == PORT);
            for (size_t i = 0; i < many && !w; i++) {
                Two own = net_peer(host[0].t, host[0].tn, streams[i].end[0].id);
                if (own.b && own.b == peer.a >> 32 && !streams[i].end[1].id) w = &streams[i].end[1];
            }
            if (!w) {
                CHECK(end(h, e.a, ABORT) == OK);
                continue;
            }
            w->id = e.a;
        }
        CHECK(w);
        if (e.b & OPENED) {
            w->open = 1;
            if (!draw(3)) net_nodelay(x->t, x->tn, e.a, 1);
        }
        if (e.b & FINISHED) w->finished = 1;
        if (e.b & ENDED) w->ended = 1, w->reason = (int)(e.b >> 8);
    }
}

static void work(int h, Stream *s) {
    Host *x = &host[h];
    End *w = &s->end[h], *other = &s->end[!h];
    static uint8_t space[1 << 17];
    if (!w->id || w->left) return;
    size_t n = draw(3) ? draw(3000) : draw(sizeof space);
    if (w->sent < w->goal && !w->ended) {
        if (n > w->goal - w->sent) n = w->goal - w->sent;
        Two r = net_send(x->t, x->tn, x->m, x->mn, w->text + w->sent, n, w->id);
        CHECK(r.a <= n && (r.b == OK || r.b == AGAIN || r.b == OVER));
        w->sent += r.a;
        watch(h);
    }
    if (w->sent == w->goal && !w->shut && draw(2)) {
        w->shut = 1;
        uint64_t r = end(h, w->id, SHUT);
        CHECK(r == OK || r == OVER);
    }
    n = draw(3) ? draw(3000) : draw(sizeof space);
    Two r = net_receive(x->t, x->tn, x->m, x->mn, space, n, w->id);
    CHECK(r.a <= n && r.b != UNKNOWN);
    CHECK(w->got + r.a <= other->sent);
    CHECK(!memcmp(space, other->text + w->got, r.a));
    w->got += r.a;
    watch(h);
    bytes += r.a;
    if (s->aborted) {
        if (w->ended) {
            CHECK(end(h, w->id, LEAVE) == OK);
            w->left = 1;
        } else if (s->aborted == 1 + h && w->open && !draw(20)) {
            CHECK(end(h, w->id, ABORT) == OK);
            w->left = 1;
        } else if (other->left && !draw(500)) {
            CHECK(end(h, w->id, ABORT) == OK);
            w->left = 1;
        }
        return;
    }
    if (r.b == OVER && n) {
        if (w->ended && w->reason) CHECK(w->got <= other->goal);
        else CHECK(w->got == other->goal);
    }
    if (w->shut && w->got == other->goal && w->finished && draw(2)) {
        CHECK(end(h, w->id, LEAVE) == OK);
        w->left = 1;
    }
    int gone = other->left && x[h ? -1 : 1].t[x[h ? -1 : 1].t[TABLE] + (other->id & 65535) * SLOT + 3] != other->id;
    if (loss >= 10 && (w->ended ? w->reason == BY_TIME : gone && !w->finished && !draw(500))) {
        quit++;
        CHECK(end(h, w->id, ABORT) == OK);
        w->left = 1;
        s->aborted = 1 + h;
        return;
    }
    if (w->ended && w->reason) {
        fprintf(stderr, "stream %zu side %d ended with %d, got %llu of %llu\n", (size_t)(s - streams), h, w->reason,
                (unsigned long long)w->got, (unsigned long long)other->goal);
        CHECK(0);
    }
}

static int complete(void) {
    for (size_t i = 0; i < many; i++) {
        Stream *s = &streams[i];
        if (!s->end[0].left || (!s->end[1].left && s->end[1].id)) return 0;
        if (!s->aborted && !s->end[1].left) return 0;
    }
    return 1;
}

static size_t vacant(const Host *x) {
    size_t n = 0;
    for (uint64_t c = x->t[FREE]; c; c = x->t[c + 2]) n++;
    return n;
}

static void prepare(int h, uint64_t conns, uint64_t side, uint64_t mtu, uint64_t head) {
    Host *x = &host[h];
    uint8_t mac[6] = {2, 0, 0, 0, 0, (uint8_t)(h + 1)};
    uint64_t k[SETTINGS] = {now, word32(address[h]), 0x00ffffff, 0, word48(mac), mtu, head, draw(1ull << 40), draw(1ull << 40), conns, side};
    x->tn = cells(conns);
    x->mn = conns * side * 2;
    x->dn = draw(2) ? 1 << 16 : mtu + 100;
    x->t = (uint64_t *)(void *)fenced(x->tn * 8);
    x->was = calloc(x->tn, 8);
    x->m = fenced(x->mn);
    x->d = fenced(x->dn);
    x->in = fenced(MOST);
    CHECK(net_open(x->t, x->tn, x->m, x->mn, k, SETTINGS) == OK);
    x->t[SYNS_MOST] = 20;
}

static void drop_host(Host *x) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    struct { void *p; size_t n; } all[] = {{x->t, x->tn * 8}, {x->m, x->mn}, {x->d, x->dn}, {x->in, MOST}};
    for (int i = 0; i < 4; i++) {
        size_t whole = (all[i].n + page - 1) / page * page;
        munmap((uint8_t *)all[i].p + all[i].n - whole - page, whole + 2 * page);
    }
}

static void run(uint64_t number) {
    first_seed = seed = number * 0x9e3779b97f4a7c15u | 1;
    now = 1 + draw(1000000);
    order = lines = 0;
    many = 1 + draw(draw(3) ? 4 : 30);
    static const int losses[] = {0, 0, 1, 3, 10, 20};
    loss = losses[draw(6)];
    twice = draw(2) ? 0 : (int)draw(10);
    damage = draw(2) ? 0 : (int)draw(10);
    delay = (int)draw(draw(2) ? 200 : 50000);
    jitter = draw(2) ? 0 : (int)draw(draw(2) ? 300 : 60000);
    uint64_t head = draw(3) ? 14 : 0;
    static const uint64_t mtus[] = {576, 1500, 1500, 9000};
    for (int h = 0; h < 2; h++) prepare(h, many + 2, 2048ull << draw(8), mtus[draw(4)], head);
    CHECK(net_listen(host[1].t, host[1].tn, PORT) == OK);
    memset(streams, 0, sizeof streams);
    uint64_t size = draw(4) ? 30000 : 1000000;
    for (size_t i = 0; i < many; i++) {
        Stream *s = &streams[i];
        for (int h = 0; h < 2; h++) {
            End *w = &s->end[h];
            w->goal = draw(4) ? draw(size) : draw(3);
            w->text = malloc(w->goal + 8);
            for (uint64_t j = 0; j < w->goal; j += 8) draw(1), memcpy(w->text + j, &seed, 8);
        }
        if (!draw(8)) s->aborted = 1 + (int)draw(2);
    }
    size_t begun = 0;
    uint64_t next = now, rounds = 0;
    while (!complete()) {
        if (++rounds >= 50000000 || now >= 20000000000) {
            for (size_t i = 0; i < many; i++)
                for (int h = 0; h < 2; h++) {
                    End *w = &streams[i].end[h];
                    fprintf(stderr, "stream %zu side %d id %llx aborted %d sent %llu of %llu got %llu open %d shut %d finished %d ended %d left %d\n", i, h,
                            (unsigned long long)w->id, streams[i].aborted, (unsigned long long)w->sent, (unsigned long long)w->goal,
                            (unsigned long long)w->got, w->open, w->shut, w->finished, w->ended, w->left);
                }
            CHECK(0);
        }
        uint64_t at = next;
        int who = 2;
        for (int h = 0; h < 2; h++)
            if (host[h].t[WAKE] < at) at = host[h].t[WAKE], who = h;
        if (lines && line[0].at <= at) at = line[0].at, who = 3;
        if (at > now) now = at;
        if (who == 3) {
            Packet p = take();
            if (noisy > 1) show("gets", p.to, p.bytes, p.size);
            step(p.to, p.bytes, p.size);
            free(p.bytes);
            events(p.to);
        } else if (who < 2) {
            step(who, 0, 0);
            events(who);
        } else {
            next = now + 1 + draw(draw(20) ? 5000 : 300000);
            if (begun < many && draw(2)) {
                End *w = &streams[begun].end[0];
                int crossed = !draw(8);
                uint64_t a = crossed ? 2000 + begun : PORT, b = crossed ? 3000 + begun : 0;
                w->id = net_connect(host[0].t, host[0].tn, word32(address[1]), a, b);
                CHECK(w->id);
                watch(0);
                if (crossed) {
                    w[1].id = net_connect(host[1].t, host[1].tn, word32(address[0]), b, a);
                    CHECK(w[1].id);
                    watch(1);
                }
                begun++;
            }
            for (int h = 0; h < 2; h++) {
                for (size_t i = 0; i < many; i++) work(h, &streams[i]);
                step(h, 0, 0);
                events(h);
            }
        }
        if (begun < many) continue;
    }
    for (int i = 0; i < 100000 && (vacant(&host[0]) != many + 2 || vacant(&host[1]) != many + 2); i++) {
        uint64_t at = ~0ull;
        int who = 0;
        for (int h = 0; h < 2; h++)
            if (host[h].t[WAKE] < at) at = host[h].t[WAKE], who = h;
        if (lines && line[0].at <= at) {
            Packet p = take();
            if (p.at > now) now = p.at;
            step(p.to, p.bytes, p.size);
            free(p.bytes);
            events(p.to);
            continue;
        }
        if (at >= 1ull << 62) break;
        if (at > now) now = at;
        step(who, 0, 0);
        events(who);
    }
    for (int h = 0; h < 2; h++) CHECK(vacant(&host[h]) == many + 2);
    while (lines) free(take().bytes);
    if (noisy)
        printf("%llu: streams %zu loss %d twice %d damage %d delay %d jitter %d side %llu %llu mtu %llu %llu: %.3f s, resent %llu+%llu of %llu, timeouts %llu, recoveries %llu\n",
               (unsigned long long)number, many, loss, twice, damage, delay, jitter, (unsigned long long)host[0].t[SIDE],
               (unsigned long long)host[1].t[SIDE], (unsigned long long)host[0].t[MTU], (unsigned long long)host[1].t[MTU], (double)now / 1e6,
               (unsigned long long)host[0].t[RESENT], (unsigned long long)host[1].t[RESENT], (unsigned long long)(host[0].t[SEGMENTS] + host[1].t[SEGMENTS]),
               (unsigned long long)(host[0].t[TIMEOUTS] + host[1].t[TIMEOUTS]), (unsigned long long)(host[0].t[RECOVERIES] + host[1].t[RECOVERIES]));
    for (int h = 0; h < 2; h++) {
        drop_host(&host[h]);
        free(host[h].was);
        for (size_t i = 0; i < many; i++) free(streams[i].end[h].text);
    }
}

static uint32_t about(uint64_t c, int first, const int *cells_of, int n) {
    const uint64_t *t = host[1].t;
    if (!draw(12)) return (uint32_t)draw(1ull << 32);
    uint64_t x = t[c + (uint64_t)first] + t[c + (uint64_t)cells_of[draw((uint64_t)n)]];
    static const int near[] = {0, 0, 0, 0, 1, -1, 2, 100, -100, 1460, -1460, 70000, -70000};
    return (uint32_t)(x + (uint64_t)(int64_t)near[draw(13)]);
}

static size_t craft(uint8_t *p) {
    const uint64_t *t = host[1].t;
    size_t head = t[LINK];
    uint64_t c = t[TABLE] + draw(t[CONNS]) * SLOT, key = t[c + 1];
    if (!key || !draw(20)) key = word32(address[0]) | (uint64_t)((draw(20) + 1000) & 255) << 40 | (uint64_t)3 << 32 | (uint64_t)PORT << 56;
    if (head) memcpy(p, &t[MAC], 6), memset(p + 6, 2, 6), put16(p + 12, 0x800);
    uint8_t *ip = p + head, *h = ip + 20;
    static const int ours[] = {33, 33, 35, 36, 34}, theirs[] = {7, 8, 9, 9, 10, 11};
    uint32_t ports = (uint32_t)(key >> 32), source = (uint32_t)key;
    memset(ip, 0, 40);
    memcpy(h, &ports, 4);
    put32(h + 4, about(c, 6, ours, 5));
    put32(h + 8, about(c, 5, theirs, 6));
    static const uint8_t bits[] = {16, 16, 16, 16, 24, 17, 2, 18, 4, 20, 1, 0};
    h[13] = draw(20) ? bits[draw(12)] : (uint8_t)draw(256);
    put16(h + 14, draw(3) ? (unsigned)draw(65536) : 0);
    size_t extra = draw(3) ? 0 : draw(11), n = draw(2) ? 0 : draw(t[MTU] - 40 - extra * 4 + 1);
    h[12] = (uint8_t)((5 + extra) << 4);
    for (size_t i = 0; i < extra * 4 + n; i++) h[20 + i] = (uint8_t)draw(256);
    if (extra) {
        static const uint8_t forms[][4] = {{1, 1, 5, 10}, {2, 4, 5, 180}, {1, 3, 3, 9}, {1, 1, 4, 2}, {1, 1, 5, 18}, {1, 1, 5, 34}, {2, 4, 0, 1}, {5, 0, 5, 255}};
        memcpy(h + 20, forms[draw(8)], 4);
        for (size_t i = 1; i < extra; i++) put32(h + 20 + 4 * i, about(c, 5, theirs, 6));
    }
    size_t size = 20 + extra * 4 + n;
    ip[0] = 0x45;
    ip[8] = 64;
    ip[9] = 6;
    memcpy(ip + 12, &source, 4);
    memcpy(ip + 16, address[1], 4);
    put16(ip + 2, (unsigned)size + 20);
    put16(ip + 10, sum_ip(ip));
    put16(h + 16, sum_upper(ip));
    if (!draw(30)) {
        uint8_t inner[28];
        memcpy(inner, ip, 28);
        memcpy(inner + 12, address[1], 4);
        memcpy(inner + 16, &source, 4);
        ports = ports >> 16 | ports << 16;
        memcpy(inner + 20, &ports, 4);
        put32(inner + 24, about(c, 5, theirs, 6));
        h[0] = 3;
        h[1] = (uint8_t)draw(6);
        put32(h + 2, 0);
        put16(h + 6, (unsigned)draw(2000));
        memcpy(h + 8, inner, 28);
        put16(h + 2, close16(add16(0, h, 36)));
        ip[9] = 1;
        put16(ip + 2, 56);
        put16(ip + 10, 0);
        put16(ip + 10, sum_ip(ip));
        size = 36;
    }
    return head + 20 + size;
}

static void hostile(uint64_t number) {
    first_seed = seed = number * 0x9e3779b97f4a7c15u | 1;
    now = 1 + draw(1000000);
    lines = 0;
    many = 0;
    loss = 100;
    uint64_t names[64] = {0};
    size_t known = 0;
    prepare(1, 1 + draw(6), 2048ull << draw(4), draw(2) ? 1500 : 576, draw(2) ? 14 : 0);
    host[0].t = host[1].t;
    Host *x = &host[1];
    CHECK(net_listen(x->t, x->tn, PORT) == OK);
    static uint8_t p[MOST], space[1 << 16];
    for (int i = 0; i < 3000; i++) {
        now += draw(draw(50) ? 3000 : 5000000);
        size_t n = draw(8) ? craft(p) : 0;
        if (n && !draw(30)) n = draw(n);
        if (n && !draw(30)) p[draw(n)] ^= (uint8_t)draw(256);
        step(1, p, n);
        if (draw(4)) continue;
        Two e = net_event(x->t, x->tn);
        watch(1);
        if (e.a && (e.b & (OPENED | ACCEPTED))) names[known++ % 64] = e.a;
        uint64_t id = draw(20) ? names[draw(known < 64 ? known + 1 : 64) % 64] : draw(1ull << 20);
        switch (draw(8)) {
        case 0: case 1: net_send(x->t, x->tn, x->m, x->mn, space, draw(draw(2) ? 100 : 9000), id); break;
        case 2: case 3: case 4: net_receive(x->t, x->tn, x->m, x->mn, space, draw(9000), id); break;
        case 5: if (!draw(3)) net_end(x->t, x->tn, id, draw(3)); break;
        case 6:
            if (draw(3)) break;
            id = net_connect(x->t, x->tn, word32(address[0]), 3, 0);
            if (id) names[known++ % 64] = id;
        }
        right(1);
    }
    drop_host(x);
    free(x->was);
}

static uint8_t frame[MOST];
static unsigned offer = 1000;

static const uint8_t *exchange(unsigned from, uint32_t seq, uint32_t ack, int bits, size_t n) {
    Host *x = &host[1];
    size_t head = x->t[LINK];
    uint8_t *ip = frame + head, *h = ip + 20;
    if (head) memcpy(frame, &x->t[MAC], 6), memset(frame + 6, 2, 6), put16(frame + 12, 0x800);
    memset(ip, 0, 40);
    ip[0] = 0x45, ip[8] = 64, ip[9] = 6;
    memcpy(ip + 12, address[0], 4);
    memcpy(ip + 16, address[1], 4);
    put16(ip + 2, (unsigned)n + 40);
    put16(ip + 10, sum_ip(ip));
    put16(h, from);
    put16(h + 2, PORT);
    put32(h + 4, seq);
    put32(h + 8, ack);
    h[12] = 80;
    h[13] = (uint8_t)bits;
    put16(h + 14, offer);
    for (size_t i = 0; i < n; i++) h[20 + i] = (uint8_t)i;
    put16(h + 16, sum_upper(ip));
    x->t[NOW] = now += 100000;
    memcpy(x->in + MOST - n - 40 - head, frame, n + 40 + head);
    Two r = net_step(x->t, x->tn, x->m, x->mn, x->in + MOST - n - 40 - head, n + 40 + head, x->d, x->dn);
    right(1);
    if (!r.a) return 0;
    CHECK(!sum_ip(x->d + 4 + head) && !sum_upper(x->d + 4 + head));
    return x->d + 24 + head;
}

static uint64_t offered(const char *s, uint64_t n, uint64_t id) {
    Host *x = &host[1];
    CHECK(net_send(x->t, x->tn, x->m, x->mn, (const uint8_t *)s, n, id).a == n);
    return net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn).a;
}

static void undelayed(void) {
    first_seed = seed = 13;
    now = 1000;
    many = 0;
    prepare(1, 2, 4096, 1500, 0);
    Host *x = &host[1];
    CHECK(net_listen(x->t, x->tn, PORT) == OK);
    uint32_t iss = get32(exchange(9, 100, 0, 2, 0) + 4);
    CHECK(!exchange(9, 101, iss + 1, 16, 0));
    uint64_t id = net_event(x->t, x->tn).a;
    CHECK(offered("a", 1, id) == 48 && !offered("b", 1, id) && !offered("c", 1, id));
    CHECK(net_nodelay(x->t, x->tn, id, 1) == OK);
    CHECK(net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn).a == 48);
    CHECK(word32(x->d) == 42 && get32(x->d + 28) == iss + 2 && x->d[44] == 'b' && x->d[45] == 'c');
    CHECK(offered("d", 1, id) == 48 && x->d[44] == 'd');
    CHECK(net_nodelay(x->t, x->tn, id, 0) == OK && !offered("e", 1, id));
    const uint8_t *q = exchange(9, 101, iss + 5, 16, 0);
    CHECK(q && q[20] == 'e');
    CHECK(net_nodelay(x->t, x->tn, id + 1, 1) == UNKNOWN);
    CHECK(exchange(9, 101, 0, 4, 0) == 0 && net_nodelay(x->t, x->tn, id, 1) == OVER);
    drop_host(x);
    free(x->was);
}

static void parted(int state, uint64_t how) {
    first_seed = seed = 15;
    now = 1000;
    many = 0;
    prepare(1, 2, 4096, 1500, 0);
    Host *x = &host[1];
    CHECK(net_listen(x->t, x->tn, PORT) == OK);
    uint32_t iss = get32(exchange(9, 100, 0, 2, 0) + 4);
    CHECK(!exchange(9, 101, iss + 1, 16, 0));
    uint64_t id = net_event(x->t, x->tn).a, c = x->t[TABLE] + (id & 65535) * SLOT;
    if (state == LAST_ACK) CHECK(exchange(9, 101, iss + 1, 17, 10));
    CHECK(end(1, id, SHUT) == OK);
    CHECK(net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn).a == 44 && x->d[37] & 1);
    watch(1);
    if (state != LAST_ACK) CHECK(exchange(9, 101, iss + (state == CLOSING ? 1 : 2), 17, 10));
    CHECK(x->t[c] == (uint64_t)state);
    CHECK(end(1, id, how) == OK && x->t[c] == (uint64_t)(how == ABORT ? 0 : state));
    CHECK(!net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn).a);
    if (how == LEAVE && state == TIME_WAIT) x->t[NOW] = now += 100000000, net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn);
    if (how == LEAVE && state != TIME_WAIT) CHECK(!exchange(9, 112, iss + 2, 16, 0));
    if (how == LEAVE && state == CLOSING) x->t[NOW] = now += 100000000, net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn);
    watch(1);
    CHECK(!net_event(x->t, x->tn).a && vacant(x) == 2);
    drop_host(x);
    free(x->was);
}

static void unheard(void) {
    first_seed = seed = 11;
    now = 1000;
    many = 0;
    prepare(1, 2, 4096, 1500, 14);
    Host *x = &host[1];
    CHECK(net_listen(x->t, x->tn, PORT) == OK);
    static const uint8_t ask[8] = {0, 1, 8, 0, 6, 4, 0, 1};
    uint8_t *p = x->in + MOST - 42;
    memset(p, 2, 42);
    memset(p, 255, 6);
    put16(p + 12, 0x806);
    memcpy(p + 14, ask, 8);
    memcpy(p + 28, address[0], 4);
    memcpy(p + 38, address[1], 4);
    x->t[NOW] = now;
    CHECK(net_step(x->t, x->tn, x->m, x->mn, p, 42, x->d, x->dn).a == 48);
    offer = 0;
    uint32_t iss = get32(exchange(9, 100, 0, 2, 0) + 4);
    CHECK(!exchange(9, 101, iss + 1, 16, 0));
    uint64_t id = net_event(x->t, x->tn).a, begin = now += 100000000;
    x->t[NOW] = now;
    CHECK(net_send(x->t, x->tn, x->m, x->mn, frame, 10, id).a == 10);
    Two e = {0, 0};
    for (int i = 0; i < 1000 && !(e.b & ENDED); i++) {
        net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn);
        right(1);
        e = net_event(x->t, x->tn);
        if (x->t[WAKE] < 1ull << 62) now = x->t[NOW] = x->t[WAKE];
    }
    CHECK(e.a == id && e.b == (ENDED | BY_TIME << 8) && now - begin > 400000000);
    offer = 1000;
    drop_host(x);
    free(x->was);
}

static void probes(void) {
    first_seed = seed = 9;
    now = 1000;
    many = 0;
    prepare(1, 2, 4096, 1500, 0);
    Host *x = &host[1];
    CHECK(net_listen(x->t, x->tn, PORT) == OK);
    offer = 0;
    uint32_t iss = get32(exchange(9, 100, 0, 2, 0) + 4);
    CHECK(!exchange(9, 101, iss + 1, 16, 0));
    uint64_t id = net_event(x->t, x->tn).a;
    CHECK(net_send(x->t, x->tn, x->m, x->mn, (const uint8_t *)"0123456789", 10, id).a == 10);
    Two r = {0, 0};
    for (int i = 0; i < 10 && !r.a; i++) {
        x->t[NOW] = now += 1000000;
        r = net_step(x->t, x->tn, x->m, x->mn, 0, 0, x->d, x->dn);
    }
    CHECK(r.a == 48 && get32(x->d + 28) == iss + 1 && x->d[44] == '0');
    CHECK(!exchange(9, 101, iss + 1, 16, 1));
    offer = 1000;
    const uint8_t *q = exchange(9, 101, iss + 2, 16, 0);
    CHECK(q && get32(q + 4) == iss + 2 && !memcmp(q + 20, "123456789", 9));
    drop_host(x);
    free(x->was);
}

static void guarded(void) {
    first_seed = seed = 7;
    now = 1000;
    many = 0;
    prepare(1, 4, 4096, 1500, 0);
    Host *x = &host[1];
    CHECK(net_listen(x->t, x->tn, PORT) == OK);
    const uint8_t *q = exchange(9, 100, 0, 2, 0);
    CHECK(q && q[13] == 18 && get32(q + 8) == 101 && get16(q + 14) == 4096);
    uint32_t iss = get32(q + 4);
    q = exchange(10, 100, 0, 2, 0);
    CHECK(q && get32(q + 4) - iss != 25000);
    CHECK(exchange(9, 100, 0, 2, 0) && exchange(9, 102, 0, 4, 0));
    q = exchange(9, 101, iss, 16, 0);
    CHECK(q && q[13] == 4 && get32(q + 4) == iss);
    CHECK(!exchange(9, 101, iss + 1, 16, 0));
    Two e = net_event(x->t, x->tn);
    CHECK(e.a && e.b == (OPENED | ACCEPTED));
    static const struct { uint32_t seq, ack; int bits; size_t n; } bad[] = {
        {102, 0, 4, 0}, {4196, 0, 4, 0}, {101, 0, 2, 0}, {200, 0, 2, 0}, {101, 2, 16, 0}, {101, 2, 16, 10}, {4197, 1, 16, 10},
        {91, 1, 16, 10}, {101, 0x80000000u, 16, 10}, {4198, 1, 16, 0},
    };
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
        q = exchange(9, bad[i].seq, iss + bad[i].ack, bad[i].bits, bad[i].n);
        CHECK(q && q[13] == 16 && get32(q + 4) == iss + 1 && get32(q + 8) == 101);
        CHECK(!net_event(x->t, x->tn).a);
    }
    CHECK(!exchange(9, 4300, 0, 4, 0) && !exchange(9, 90, 0, 4, 0) && !exchange(9, 101, 0, 0, 10));
    uint8_t space[100];
    CHECK(net_receive(x->t, x->tn, x->m, x->mn, space, 100, e.a).b == AGAIN);
    q = exchange(9, 111, iss + 1, 16, 10);
    CHECK(q && get32(q + 8) == 101);
    q = exchange(9, 101, iss + 1, 16, 10);
    CHECK(q && get32(q + 8) == 121);
    Two r = net_receive(x->t, x->tn, x->m, x->mn, space, 100, e.a);
    CHECK(r.a == 20 && r.b == OK && space[0] == 0 && space[9] == 9 && space[10] == 0 && space[19] == 9);
    q = exchange(9, 131, iss + 1, 16, 10);
    CHECK(q && get32(q + 8) == 121);
    q = exchange(9, 136, iss + 1, 16, 10);
    CHECK(q && get32(q + 8) == 121);
    q = exchange(9, 121, iss + 1, 16, 10);
    CHECK(q && get32(q + 8) == 146);
    r = net_receive(x->t, x->tn, x->m, x->mn, space, 100, e.a);
    CHECK(r.a == 25 && space[9] == 9 && space[10] == 0 && space[15] == 0 && space[24] == 9);
    CHECK(!exchange(9, 146, 0, 4, 0));
    Two gone = net_event(x->t, x->tn);
    CHECK(gone.a == e.a && gone.b == (ENDED | READABLE | BY_RESET << 8));
    CHECK(net_receive(x->t, x->tn, x->m, x->mn, space, 100, e.a).b == OVER);
    CHECK(net_end(x->t, x->tn, e.a, LEAVE) == OK && net_end(x->t, x->tn, e.a, LEAVE) == UNKNOWN);
    q = exchange(9, 500, 700, 16, 3);
    CHECK(q && q[13] == 4 && get32(q + 4) == 700);
    q = exchange(9, 500, 0, 0, 3);
    CHECK(q && q[13] == 20 && get32(q + 4) == 0 && get32(q + 8) == 503);
    drop_host(x);
    free(x->was);
}

int main(int argc, char **argv) {
    uint64_t from = argc > 1 ? strtoull(argv[1], 0, 10) : 1, end = argc > 2 ? strtoull(argv[2], 0, 10) : 200;
    noisy = argc > 3 ? atoi(argv[3]) : 0;
    guarded();
    probes();
    unheard();
    undelayed();
    for (int state = CLOSING; state <= TIME_WAIT; state++) parted(state, LEAVE), parted(state, ABORT);
    for (uint64_t i = from; i <= end; i++) {
        if (noisy) fprintf(stderr, "run %llu\n", (unsigned long long)i);
        if (argc < 5) run(i);
        hostile(i);
    }
    printf("%llu runs, %llu packets, %llu bytes, %llu streams given up\n", (unsigned long long)(end - from + 1), (unsigned long long)packets, (unsigned long long)bytes, (unsigned long long)quit);
    CHECK(quit * 1000 <= end - from + 1000);
    for (int i = 0; noisy && i < 11; i++) printf("state %d seen %llu times\n", i, (unsigned long long)states[i]);
    return 0;
}
