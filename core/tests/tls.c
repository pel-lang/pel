#include <arpa/inet.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <unistd.h>

enum { NEED, GO, SEND, OPEN, DATA, END, FAIL, SPACE, WRONG };
enum { STATE = 8896, OUT = 16640, IN = 70000 };

typedef struct {
    uint64_t n, told;
} Two;

uint64_t tls_open(uint8_t *, uint64_t, const uint8_t *, uint64_t);
Two tls_accept(uint8_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *,
               uint64_t);
Two tls_receive(uint8_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *, uint64_t);
Two tls_send(uint8_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *, uint64_t);
Two tls_end(uint8_t *, uint64_t, uint8_t *, uint64_t);
uint64_t tls_made(const uint8_t *, uint64_t);
Two tls_alerts(const uint8_t *, uint64_t);

static uint8_t *guarded(size_t n) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE), room = (n / page + 1) * page;
    uint8_t *at = mmap(0, room + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (at == MAP_FAILED || mprotect(at + room, page, PROT_NONE)) exit(2);
    return at + room - n;
}

static void take(void *to, size_t n) {
    if (n && fread(to, 1, n, stdin) != n) exit(0);
}

static void talk(void) {
    static uint8_t saved[256][STATE];
    uint8_t *t = guarded(STATE), *out = guarded(OUT), *in = guarded(IN);
    uint8_t *id = guarded(IN), *who = id + IN;
    size_t known = 0;
    for (;;) {
        uint8_t op, slot;
        uint32_t n, size;
        take(&op, 1), take(&slot, 1), take(&size, 4), take(&n, 4);
        if (size > OUT || n > IN) exit(2);
        uint8_t *at = in + IN - n, *to = out + OUT - size;
        take(at, n);
        Two got = {0, 0};
        uint64_t made = 0;
        if (op == 'i') known = n, who = id + IN - n, memcpy(who, at, n);
        if (op == 's') memcpy(saved[slot], t, STATE);
        if (op == 'l') memcpy(t, saved[slot], STATE);
        if (op == 'o') got.told = tls_open(t, STATE, at, n);
        if (op == 'a') got = tls_accept(t, STATE, to, size, at, n, who, known);
        if (op == 'r') got = tls_receive(t, STATE, to, size, at, n);
        if (op == 'w') got = tls_send(t, STATE, to, size, at, n);
        if (op == 'a' || op == 'r' || op == 'w') made = tls_made(t, STATE);
        if (op == 'e') got = tls_end(t, STATE, to, size), made = got.n, got.n = 0;
        Two alerts = tls_alerts(t, STATE);
        uint64_t held = 0;
        for (int i = 0; i < 320; i++) held |= (uint64_t)(t[i] != 0) << i / 32;
        uint64_t head[6] = {got.told, got.n, made, alerts.n, alerts.told, held};
        fwrite(head, 8, 6, stdout);
        fwrite(to, 1, made, stdout);
        fflush(stdout);
    }
}

static int put(int s, const uint8_t *at, size_t n) {
    while (n) {
        ssize_t k = write(s, at, n);
        if (k <= 0) return 0;
        at += k, n -= (size_t)k;
    }
    return 1;
}

static void echo(int s, const uint8_t *id, size_t known) {
    static uint8_t *t, *out, *back;
    if (!t) t = guarded(STATE), out = guarded(OUT), back = guarded(2 * OUT);
    uint8_t in[OUT + 5], fresh[64];
    size_t have = 0;
    int open = 0;
    if (getentropy(fresh, 64) || tls_open(t, STATE, fresh, 64) != GO) return;
    memset(fresh, 0, 64);
    for (;;) {
        Two got = open ? tls_receive(t, STATE, out, OUT, in, have)
                       : tls_accept(t, STATE, out, OUT, in, have, id, known);
        uint64_t made = tls_made(t, STATE);
        memmove(in, in + got.n, have - got.n);
        have -= got.n;
        if (got.told == NEED) {
            ssize_t k = read(s, in + have, sizeof in - have);
            if (k <= 0) break;
            have += (size_t)k;
        } else if (got.told == OPEN) {
            open = 1;
        } else if (got.told == SEND) {
            if (!put(s, out, made)) break;
        } else if (got.told == DATA) {
            Two said = tls_send(t, STATE, back, 2 * OUT, out, made);
            if (said.told != SEND || said.n != made || !put(s, back, tls_made(t, STATE))) break;
        } else if (got.told == END) {
            Two last = tls_end(t, STATE, out, OUT);
            put(s, out, last.n);
            break;
        } else if (got.told != GO) {
            put(s, out, made);
            break;
        }
    }
}

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);
    if (argc == 1) talk();
    if (argc != 2) return 2;
    static uint8_t id[IN];
    FILE *file = fopen(argv[1], "rb");
    size_t known = file ? fread(id, 1, sizeof id, file) : 0;
    struct sockaddr_in here = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t size = sizeof here;
    int door = socket(AF_INET, SOCK_STREAM, 0);
    if (door < 0 || bind(door, (void *)&here, size) || listen(door, 16)) return 2;
    if (getsockname(door, (void *)&here, &size)) return 2;
    printf("%d\n", ntohs(here.sin_port));
    fflush(stdout);
    for (;;) {
        int s = accept(door, 0, 0);
        if (s < 0) return 2;
        echo(s, id, known);
        close(s);
    }
}
