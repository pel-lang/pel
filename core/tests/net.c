#include "net.h"
#if __has_include("rules.h")
#include "rules.h"
#define RIGHT(t) rule_link_right(t, CELLS)
#else
#define RIGHT(t) 1
#endif

enum { CELLS = 512, FRAME = 1514, OUTPUT = 4096 };
static const uint8_t us[4] = {10, 0, 0, 2}, them[4] = {10, 0, 0, 1};
static const uint8_t our_mac[6] = {2, 0, 0, 0, 0, 2}, their_mac[6] = {2, 0, 0, 0, 0, 1};
static uint64_t *t;
static uint8_t *d, *edge;
static size_t link_size = 14;

static uint8_t *place(const uint8_t *p, size_t n) { return memcpy(edge - n, p, n); }

static Two step(const uint8_t *p, size_t n) {
    Two r = net_step(t, CELLS, 0, 0, place(p, n), n, d, OUTPUT);
    CHECK(r.a <= OUTPUT && RIGHT(t));
    return r;
}

static void start(size_t head) {
    uint64_t k[SETTINGS] = {1000, word32(us), 0x00ffffff, 0, word48(our_mac), 1500, head, 1, 2, 0, 0};
    link_size = head;
    CHECK(net_open(t, CELLS, 0, 0, k, SETTINGS) == OK);
    CHECK(net_bind(t, CELLS, 7) == OK);
}

static size_t ether(uint8_t *p, unsigned kind) {
    if (!link_size) return 0;
    memcpy(p, our_mac, 6);
    memcpy(p + 6, their_mac, 6);
    put16(p + 12, kind);
    return 14;
}

static size_t packet(uint8_t *p, unsigned protocol, size_t n) {
    size_t at = ether(p, 0x800);
    uint8_t *ip = p + at;
    memset(ip, 0, 20);
    ip[0] = 0x45;
    put16(ip + 2, (unsigned)n + 20);
    put16(ip + 4, (unsigned)draw(65536));
    ip[8] = 64;
    ip[9] = (uint8_t)protocol;
    memcpy(ip + 12, them, 4);
    memcpy(ip + 16, us, 4);
    put16(ip + 10, sum_ip(ip));
    return at + 20;
}

static size_t ping(uint8_t *p, size_t n) {
    size_t at = packet(p, 1, n + 8);
    p[at] = 8;
    p[at + 1] = p[at + 2] = p[at + 3] = 0;
    for (size_t i = 4; i < n + 8; i++) p[at + i] = (uint8_t)draw(256);
    put16(p + at + 2, close16(add16(0, p + at, n + 8)));
    return at + n + 8;
}

static size_t datagram(uint8_t *p, unsigned from, unsigned to, size_t n, int summed) {
    size_t at = packet(p, 17, n + 8);
    put16(p + at, from);
    put16(p + at + 2, to);
    put16(p + at + 4, (unsigned)n + 8);
    put16(p + at + 6, 0);
    for (size_t i = 0; i < n; i++) p[at + 8 + i] = (uint8_t)draw(256);
    if (summed) {
        unsigned sum = sum_upper(p + link_size);
        put16(p + at + 6, sum ? sum : 65535);
    }
    return at + 8 + n;
}

static const uint8_t *reply(Two r, size_t n) {
    CHECK(r.a == (n + 4 + 3) / 4 * 4);
    CHECK(word32(d) == n);
    const uint8_t *q = d + 4;
    if (link_size) CHECK(!memcmp(q, their_mac, 6) && !memcmp(q + 6, our_mac, 6));
    return q + link_size;
}

static const uint8_t *reply_ip(Two r, unsigned protocol, size_t n) {
    const uint8_t *ip = reply(r, link_size + 20 + n);
    if (link_size) CHECK(get16(ip - 2) == 0x800);
    CHECK(ip[0] == 0x45 && get16(ip + 2) == n + 20 && ip[9] == protocol && !sum_ip(ip));
    CHECK(!memcmp(ip + 12, us, 4) && !memcmp(ip + 16, them, 4));
    return ip + 20;
}

static size_t question(uint8_t *p, unsigned kind, const uint8_t *target) {
    size_t at = ether(p, 0x806);
    if (kind == 1) memset(p, 255, 6);
    static const uint8_t head[6] = {0, 1, 8, 0, 6, 4};
    memcpy(p + at, head, 6);
    put16(p + at + 6, kind);
    memcpy(p + at + 8, their_mac, 6);
    memcpy(p + at + 14, them, 4);
    memset(p + at + 18, 0, 6);
    memcpy(p + at + 24, target, 4);
    return at + 28;
}

static void addresses(void) {
    uint8_t p[FRAME], s[100] = {0};
    start(14);
    uint64_t peer = word32(them) | (uint64_t)9 << 32;
    Two r = net_datagram(t, CELLS, d, OUTPUT, s, 100, peer, 7);
    CHECK(r.b == AGAIN && word32(d) == 42 && d[4] == 255 && get16(d + 4 + 20) == 1 && !memcmp(d + 4 + 38, them, 4));
    r = net_datagram(t, CELLS, d, OUTPUT, s, 100, peer, 7);
    CHECK(r.b == AGAIN && r.a == 0);
    t[NOW] += 1000000;
    r = net_datagram(t, CELLS, d, OUTPUT, s, 100, peer, 7);
    CHECK(r.b == AGAIN && r.a);
    size_t n = question(p, 2, us);
    CHECK(step(p, n).a == 0);
    r = net_datagram(t, CELLS, d, OUTPUT, s, 100, peer, 7);
    CHECK(r.b == OK);
    reply_ip(r, 17, 108);
    n = question(p, 1, us);
    const uint8_t *q = reply(step(p, n), 42);
    CHECK(get16(q + 6) == 2 && !memcmp(q + 8, our_mac, 6) && !memcmp(q + 14, us, 4));
    CHECK(!memcmp(q + 18, their_mac, 6) && !memcmp(q + 24, them, 4));
    CHECK(step(p, question(p, 1, them)).a == 0);
    t[NOW] += 61000000;
    for (int i = 0; i < 5; i++) {
        r = net_datagram(t, CELLS, d, OUTPUT, s, 100, peer, 7);
        CHECK(r.b == (i < 4 ? OK : AGAIN) && get16(d + 4 + 12) == 0x806 && r.a == (i < 4 ? 196 : 48));
        t[NOW] += 1000000;
    }
    CHECK(step(p, question(p, 2, us)).a == 0);
    r = net_datagram(t, CELLS, d, OUTPUT, s, 100, peer, 7);
    CHECK(r.b == OK);
    reply_ip(r, 17, 108);
    start(14);
    CHECK(step(p, question(p, 2, us)).a == 0);
    CHECK(net_datagram(t, CELLS, d, OUTPUT, s, 100, peer, 7).b == AGAIN);
}

static void echoes(void) {
    uint8_t p[FRAME];
    for (size_t n = 0; n <= 1472; n++) {
        size_t size = ping(p, n);
        const uint8_t *q = reply_ip(step(p, size), 1, n + 8), *own = p + link_size + 20;
        CHECK(q[0] == 0 && q[1] == 0 && !close16(add16(0, q, n + 8)) && !memcmp(q + 4, own + 4, n + 4));
    }
}

static void datagrams(void) {
    uint8_t p[FRAME], s[1472];
    if (link_size) step(p, question(p, 1, us));
    for (size_t n = 0; n <= 1472; n++) {
        size_t size = datagram(p, 9, 7, n, n % 3 > 0);
        Two r = step(p, size);
        CHECK(r.a == 0 && r.b == DATAGRAM);
        CHECK(t[GRAM_SIZE] == n && t[GRAM_AT] == size - n && t[GRAM_PORT] == 7);
        CHECK(t[GRAM_PEER] == (word32(them) | (uint64_t)9 << 32));
        for (size_t i = 0; i < n; i++) s[i] = (uint8_t)draw(256);
        r = net_datagram(t, CELLS, d, OUTPUT, s, n, t[GRAM_PEER], 7);
        CHECK(r.b == OK);
        const uint8_t *q = reply_ip(r, 17, n + 8);
        CHECK(get16(q) == 7 && get16(q + 2) == 9 && get16(q + 4) == n + 8 && get16(q + 6));
        CHECK(!sum_upper(q - 20) && !memcmp(q + 8, s, n));
    }
    CHECK(net_datagram(t, CELLS, d, OUTPUT, s, 1473, t[GRAM_PEER], 7).b == LARGE);
    CHECK(net_datagram(t, CELLS, d, 100, s, 1000, t[GRAM_PEER], 7).b == LARGE);
    t[NOW] += 1000000;
    size_t size = datagram(p, 9, 8, 50, 1);
    const uint8_t *q = reply_ip(step(p, size), 1, 36);
    CHECK(q[0] == 3 && q[1] == 3 && !close16(add16(0, q, 36)) && !memcmp(q + 8, p + link_size, 28));
    CHECK(step(p, size).a == 0);
}

static void senders(void) {
    static const uint8_t bad[][4] = {{0, 0, 0, 0}, {10, 0, 0, 2}, {127, 0, 0, 1}, {224, 0, 0, 1}, {255, 255, 255, 255}, {10, 0, 0, 255}};
    uint8_t p[FRAME];
    for (size_t i = 0; i < sizeof bad / 4; i++) {
        size_t n = ping(p, 20);
        uint8_t *ip = p + link_size;
        memcpy(ip + 12, bad[i], 4);
        put16(ip + 10, 0);
        put16(ip + 10, sum_ip(ip));
        uint64_t before = t[STRANGE];
        CHECK(step(p, n).a == 0 && t[STRANGE] == before + 1);
    }
}

static void refusals(void) {
    uint8_t p[FRAME];
    for (unsigned code = 0; code < 6; code++) {
        size_t n = ping(p, 28), at = link_size + 20;
        uint8_t *q = p + at, *inner = q + 8;
        q[0] = 3;
        q[1] = (uint8_t)code;
        memset(inner, 0, 28);
        inner[0] = 0x45;
        inner[9] = 6;
        memcpy(inner + 12, us, 4);
        memcpy(inner + 16, them, 4);
        put16(q + 2, 0);
        put16(q + 2, close16(add16(0, q, n - at)));
        Two r = step(p, n);
        CHECK(r.a == 0 && r.b == 0);
    }
}

static uint64_t dropped(void) {
    uint64_t n = 0;
    for (int i = BAD_FRAME; i <= NO_ROUTE; i++) n += t[i];
    return n;
}

static void damaged(void) {
    uint8_t p[FRAME], q[FRAME];
    for (int kind = 0; kind < 2; kind++) {
        size_t n = kind ? datagram(p, 9, 7, 61, 1) : ping(p, 61);
        for (size_t bit = link_size * 8; bit < n * 8; bit++) {
            memcpy(q, p, n);
            q[bit / 8] ^= (uint8_t)(1 << bit % 8);
            uint64_t before = dropped();
            Two r = step(q, n);
            CHECK(r.a == 0 && r.b == 0 && dropped() == before + 1);
        }
        for (size_t cut = 0; cut < n; cut++) {
            Two r = step(p, cut);
            CHECK(r.a == 0 && r.b == 0);
        }
    }
}

static void noise(int rounds) {
    uint8_t p[FRAME];
    for (int i = 0; i < rounds; i++) {
        size_t n = draw(100);
        switch (draw(4)) {
        case 0: n = ping(p, n); break;
        case 1: n = datagram(p, 9, draw(2) ? 7 : 8, n, 1); break;
        case 2: n = question(p, 1 + (unsigned)draw(2), us); break;
        default: for (size_t j = 0; j < n; j++) p[j] = (uint8_t)draw(256);
        }
        for (uint64_t j = draw(4); j && n; j--) p[draw(n)] = draw(3) ? (uint8_t)draw(256) : draw(2) ? 255 : 0;
        if (n >= link_size + 24 && draw(4)) {
            uint8_t *ip = p + link_size;
            size_t head = (size_t)(ip[0] & 15) * 4, all = get16(ip + 2);
            if (ip[0] >> 4 == 4 && head >= 20 && head + 8 <= all && link_size + all <= n) {
                put16(ip + 10, 0);
                put16(ip + 10, sum_ip(ip));
                if (ip[9] == 1 && draw(2)) {
                    put16(ip + head + 2, 0);
                    put16(ip + head + 2, close16(add16(0, ip + head, all - head)));
                }
            }
        }
        if (!draw(3)) n = draw(n + 1);
        t[NOW] += draw(5000);
        step(p, n);
    }
}

int main(int argc, char **argv) {
    int rounds = argc > 1 ? atoi(argv[1]) : 200000;
    if (argc > 2) seed = strtoull(argv[2], 0, 10);
    first_seed = seed;
    t = (uint64_t *)(void *)fenced(CELLS * 8);
    d = fenced(OUTPUT);
    edge = fenced(FRAME) + FRAME;
    addresses();
    for (int i = 0; i < 2; i++) {
        start(i ? 0 : 14);
        echoes();
        datagrams();
        senders();
        refusals();
        damaged();
        noise(rounds);
    }
    return 0;
}
