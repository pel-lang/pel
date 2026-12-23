#pragma once
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct { uint64_t a, b; } Two;

enum { NOW, WAKE, LOCAL, MASK, GATE, MAC, MTU, LINK, KEY0, KEY1, CONNS, SIDE };
enum { GRAM_AT = 16, GRAM_SIZE, GRAM_PEER, GRAM_PORT };
enum { TAKEN = 128, GIVEN, BAD_FRAME, BAD_HEADER, BAD_SUM, FRAGMENTS, STRANGE, NO_PORT, NO_ROOM, NO_ROUTE };
enum { MORE = 1, EVENTS = 2, DATAGRAM = 4 };
enum { NO_CONNECTION = 138, TABLE_FULL, OUTSIDE, CHALLENGES, RESENT, TIMEOUTS, RECOVERIES, RESETS_GIVEN, RESETS_TAKEN, NO_RANGE, SEGMENTS };
enum { LEAST = 29, LINGER, DELAY, TRIES_MOST, SYNS_MOST };
enum { SLOT = 80, BUCKETS = 512, BUCKET_MASK = 20, TABLE, FREE = 22 };
enum { OPENED = 1, READABLE = 2, WRITABLE = 4, FINISHED = 8, ENDED = 16, ACCEPTED = 32 };
enum { BY_CLOSE, BY_RESET, BY_TIME, BY_REFUSAL };
enum { CLOSING = 7, LAST_ACK, TIME_WAIT };
enum { SHUT, LEAVE, ABORT };
enum { OK, REFUSED, AGAIN, LARGE, UNKNOWN, OVER };
enum { SETTINGS = 11 };

uint64_t net_open(uint64_t *t, uint64_t tn, uint8_t *m, uint64_t mn, const uint64_t *k, uint64_t kn);
uint64_t net_bind(uint64_t *t, uint64_t tn, uint64_t port);
Two net_step(uint64_t *t, uint64_t tn, uint8_t *m, uint64_t mn, const uint8_t *p, uint64_t pn, uint8_t *d, uint64_t dn);
Two net_datagram(uint64_t *t, uint64_t tn, uint8_t *d, uint64_t dn, const uint8_t *s, uint64_t sn, uint64_t peer, uint64_t port);
uint64_t net_listen(uint64_t *t, uint64_t tn, uint64_t port);
uint64_t net_connect(uint64_t *t, uint64_t tn, uint64_t ip, uint64_t port, uint64_t from);
Two net_send(uint64_t *t, uint64_t tn, uint8_t *m, uint64_t mn, const uint8_t *s, uint64_t sn, uint64_t id);
Two net_receive(uint64_t *t, uint64_t tn, const uint8_t *m, uint64_t mn, uint8_t *s, uint64_t sn, uint64_t id);
uint64_t net_end(uint64_t *t, uint64_t tn, uint64_t id, uint64_t how);
uint64_t net_nodelay(uint64_t *t, uint64_t tn, uint64_t id, uint64_t on);
Two net_event(uint64_t *t, uint64_t tn);
Two net_peer(const uint64_t *t, uint64_t tn, uint64_t id);

static inline uint64_t cells(uint64_t conns) {
    uint64_t wide = 1;
    while (wide < conns) wide *= 2;
    return BUCKETS + wide + conns * SLOT;
}

#define CHECK(x) ((x) ? (void)0 : failed(__FILE__, __LINE__, #x))
static uint64_t seed = 88172645463325252u, first_seed;
static void failed(const char *file, int line, const char *what) {
    fprintf(stderr, "%s:%d: %s (seed %llu)\n", file, line, what, (unsigned long long)first_seed);
    exit(1);
}

static inline uint64_t draw(uint64_t n) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return n ? (seed * 0x9e3779b97f4a7c15u >> 20) % n : 0;
}

static inline uint8_t *fenced(size_t size) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE), whole = (size + page - 1) / page * page;
    uint8_t *p = mmap(0, whole + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, whole, PROT_READ | PROT_WRITE)) exit(2);
    return p + page + whole - size;
}

static inline void put16(uint8_t *p, unsigned x) { p[0] = (uint8_t)(x >> 8); p[1] = (uint8_t)x; }
static inline void put32(uint8_t *p, uint32_t x) { put16(p, x >> 16); put16(p + 2, x & 65535); }
static inline unsigned get16(const uint8_t *p) { return (unsigned)p[0] << 8 | p[1]; }
static inline uint32_t get32(const uint8_t *p) { return (uint32_t)get16(p) << 16 | get16(p + 2); }

static inline uint64_t add16(uint64_t sum, const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) sum += i & 1 ? p[i] : (uint64_t)p[i] << 8;
    return sum;
}

static inline unsigned close16(uint64_t sum) {
    while (sum >> 16) sum = (sum & 65535) + (sum >> 16);
    return (unsigned)(~sum & 65535);
}

static inline unsigned sum_ip(const uint8_t *ip) { return close16(add16(0, ip, (size_t)(ip[0] & 15) * 4)); }

static inline unsigned sum_upper(const uint8_t *ip) {
    size_t head = (size_t)(ip[0] & 15) * 4, n = get16(ip + 2) - head;
    return close16(add16(ip[9] + n, ip + 12, 8) + add16(0, ip + head, n));
}

static inline uint32_t word32(const uint8_t *p) {
    uint32_t x;
    memcpy(&x, p, 4);
    return x;
}

static inline uint64_t word48(const uint8_t *p) {
    uint64_t x = 0;
    memcpy(&x, p, 6);
    return x;
}
