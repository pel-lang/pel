#define _GNU_SOURCE
#include "net.h"
#include <arpa/inet.h>
#include <fcntl.h>
#include <linux/if.h>
#include <linux/if_tun.h>
#include <poll.h>
#include <sys/ioctl.h>
#include <time.h>

enum { OUTPUT = 1 << 18, PORT = 80, SINK = 81, SOURCE = 82, ECHO = 7, PIECE = 1 << 16 };
static uint64_t *t, tn, mn;
static uint8_t *m, in[70000], d[OUTPUT], piece[PIECE], page[1 << 20];
static int tap;
static uint64_t conns = 1000, side = 1 << 18, page_size = 100000;

typedef struct {
    uint64_t id, sent, goal, got, echo_from, echo_to;
    uint64_t kind;
    int over, asked;
    uint8_t *echo;
} Slot;
static Slot *slots;
static uint64_t received, drop, dropped;

static uint64_t now(void) {
    struct timespec s;
    clock_gettime(CLOCK_MONOTONIC, &s);
    return (uint64_t)s.tv_sec * 1000000 + (uint64_t)s.tv_nsec / 1000;
}

static void give(uint64_t used) {
    for (uint64_t at = 0; at < used;) {
        uint32_t n = word32(d + at);
        int lose = draw(1000) < drop;
        dropped += (uint64_t)lose;
        while (!lose && write(tap, d + at + 4, n) < 0) {
            struct pollfd f = {tap, POLLOUT, 0};
            poll(&f, 1, 10);
        }
        at += (n + 7) / 4 * 4;
    }
}

static void leave(Slot *s, int how) {
    net_end(t, tn, s->id, how);
    free(s->echo);
    memset(s, 0, sizeof *s);
}

static void push(Slot *s) {
    while (s->sent < s->goal) {
        uint64_t at = s->sent % sizeof page, n = s->goal - s->sent;
        if (n > sizeof page - at) n = sizeof page - at;
        if (n > PIECE) n = PIECE;
        Two r = net_send(t, tn, m, mn, page + at, n, s->id);
        s->sent += r.a;
        if (r.a < n) return;
    }
    if (s->goal) net_end(t, tn, s->id, SHUT);
    if (s->over) leave(s, LEAVE);
}

static void pull(Slot *s) {
    for (;;) {
        if (s->kind == ECHO) {
            while (s->echo_from < s->echo_to) {
                Two r = net_send(t, tn, m, mn, s->echo + s->echo_from, s->echo_to - s->echo_from, s->id);
                s->echo_from += r.a;
                if (!r.a) return;
            }
        }
        Two r = net_receive(t, tn, m, mn, piece, PIECE, s->id);
        received += r.a;
        s->got += r.a;
        if (!r.a) {
            if (r.b != OVER) return;
            s->over = 1;
            if (s->kind == SINK || s->kind == ECHO || (s->sent == s->goal && s->goal)) leave(s, LEAVE);
            return;
        }
        if (s->kind == ECHO) {
            if (!s->echo) s->echo = malloc(PIECE);
            memcpy(s->echo, piece, r.a);
            s->echo_from = 0, s->echo_to = r.a;
        }
        if (s->kind == PORT && !s->asked && s->got >= 4) {
            char head[200];
            s->asked = 1;
            s->goal = page_size;
            int n = snprintf(head, sizeof head, "HTTP/1.1 200 OK\r\nContent-Length: %llu\r\nConnection: close\r\n\r\n", (unsigned long long)page_size);
            net_send(t, tn, m, mn, (uint8_t *)head, (uint64_t)n, s->id);
            push(s);
            if (!s->id) return;
        }
    }
}

static void events(void) {
    for (;;) {
        Two e = net_event(t, tn);
        if (!e.a) return;
        Slot *s = &slots[e.a & 65535];
        if (e.b & OPENED) {
            memset(s, 0, sizeof *s);
            s->id = e.a;
            s->kind = e.b & ACCEPTED ? net_peer(t, tn, e.a).b : SOURCE;
            if (s->kind == SOURCE) s->goal = page_size;
        }
        if (s->id != e.a) continue;
        if (e.b & ENDED) {
            if (e.b >> 8) printf("connection ended with %llu after %llu in, %llu out\n", (unsigned long long)(e.b >> 8), (unsigned long long)s->got, (unsigned long long)s->sent);
            fflush(stdout);
            leave(s, LEAVE);
            continue;
        }
        if (e.b & READABLE) pull(s);
        if (s->id && s->kind == ECHO) pull(s);
        if (s->id && s->goal && s->sent < s->goal) push(s);
    }
}

static uint64_t option(int argc, char **argv, const char *name, uint64_t or) {
    for (int i = 1; i + 1 < argc; i++)
        if (!strcmp(argv[i], name)) return strtoull(argv[i + 1], 0, 10);
    return or;
}

int main(int argc, char **argv) {
    uint64_t bare = option(argc, argv, "tun", 0), mtu = option(argc, argv, "mtu", 1500);
    conns = option(argc, argv, "conns", conns);
    side = option(argc, argv, "side", side);
    page_size = option(argc, argv, "size", page_size);
    drop = option(argc, argv, "drop", 0);
    uint64_t dial = option(argc, argv, "dial", 0), quit = option(argc, argv, "seconds", 0);
    struct ifreq r = {0};
    tap = open("/dev/net/tun", O_RDWR | O_NONBLOCK);
    r.ifr_flags = (short)((bare ? IFF_TUN : IFF_TAP) | IFF_NO_PI);
    strcpy(r.ifr_name, "pel0");
    if (tap < 0 || ioctl(tap, TUNSETIFF, &r)) return perror("tap"), 1;
    const uint8_t us[4] = {10, 9, 0, 2}, them[4] = {10, 9, 0, 1}, mac[6] = {2, 0, 0, 0, 0, 2};
    uint64_t key[2];
    if (getentropy(key, sizeof key)) return 1;
    uint64_t k[SETTINGS] = {now(), word32(us), 0x00ffffff, 0, word48(mac), mtu, bare ? 0 : 14, key[0], key[1], conns, side};
    tn = cells(conns);
    mn = conns * side * 2;
    t = calloc(tn, 8);
    m = mmap(0, mn, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    slots = calloc(conns, sizeof *slots);
    for (size_t i = 0; i < sizeof page; i++) page[i] = (uint8_t)(i * 7 + i / 251);
    CHECK(net_open(t, tn, m, mn, k, SETTINGS) == OK && net_bind(t, tn, ECHO) == OK);
    CHECK(net_listen(t, tn, PORT) == OK && net_listen(t, tn, SINK) == OK && net_listen(t, tn, SOURCE) == OK && net_listen(t, tn, ECHO) == OK);
    t[LEAST] = option(argc, argv, "least", t[LEAST]);
    puts("ready");
    fflush(stdout);
    uint64_t begin = now(), limit = option(argc, argv, "batch", 64);
    for (;;) {
        t[NOW] = now();
        if (quit && t[NOW] > begin + quit * 1000000) break;
        if (dial && t[NOW] > begin + 1000000) {
            CHECK(net_connect(t, tn, word32(them), dial, 0));
            dial = 0;
        }
        uint64_t wait = t[WAKE] > t[NOW] ? t[WAKE] - t[NOW] : 0;
        struct pollfd f = {tap, POLLIN, 0};
        poll(&f, 1, wait > 100000 ? 100 : (int)((wait + 999) / 1000));
        t[NOW] = now();
        for (uint64_t i = 0; i < limit; i++) {
            ssize_t n = read(tap, in, sizeof in);
            if (n <= 0) break;
            Two got = net_step(t, tn, m, mn, in, (uint64_t)n, d, OUTPUT);
            give(got.a);
            if (got.b & DATAGRAM) {
                got = net_datagram(t, tn, d, OUTPUT, in + t[GRAM_AT], t[GRAM_SIZE], t[GRAM_PEER], t[GRAM_PORT]);
                give(got.a);
            }
            if (got.b & EVENTS) events();
        }
        for (;;) {
            Two got = net_step(t, tn, m, mn, 0, 0, d, OUTPUT);
            give(got.a);
            events();
            if (!(got.b & MORE) && !t[23]) break;
        }
    }
    printf("received %llu; segments %llu resent %llu timeouts %llu recoveries %llu challenges %llu outside %llu dropped", (unsigned long long)received,
           (unsigned long long)t[SEGMENTS], (unsigned long long)t[RESENT], (unsigned long long)t[TIMEOUTS], (unsigned long long)t[RECOVERIES],
           (unsigned long long)t[CHALLENGES], (unsigned long long)t[OUTSIDE]);
    for (int i = BAD_FRAME; i <= TABLE_FULL; i++) printf(" %llu", (unsigned long long)t[i]);
    printf(" lost on purpose %llu\n", (unsigned long long)dropped);
    return 0;
}
