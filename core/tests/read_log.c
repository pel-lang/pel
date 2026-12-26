#include "trap.h"

extern uint64_t read_log(const uint8_t *, uint64_t, uint8_t *, uint64_t);

enum { FILE_NO = 7, ZERO = -1, MAX_CALLS = 256 };
static const uint8_t args[] = "read_log\0source\0002\0004";
static const uint8_t result[] = "next\nth\0ree\n\n";
static uint8_t archive[512], room[128];
static size_t length, sent;
static int calls, opened, live, target, fault, wrong, trace[MAX_CALLS], short_reads, short_writes;

static void event(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    if (calls >= MAX_CALLS) _Exit(3);
    int op = REG(c, NUMBER);
    if (target < 0) trace[calls] = op;
    int code = calls++ == target ? fault : 0;
    uint64_t file = REG(c, 0), n = REG(c, 2), at = REG(c, 3);
    uint8_t *buf = (uint8_t *)REG(c, 1);
    if (op == OPEN) {
        if (opened || strcmp((char *)REG(c, NAMED), "source")) goto bad;
        if (REG(c, NAMED + 1) != (O_RDONLY | O_CLOEXEC)) goto bad;
        if (!code) opened = live = 1;
        return answer(c, FILE_NO, code);
    }
    if (op == WRITE) {
        if (file == 2) return answer(c, n, 0);
        if (file != 1 || !n || n > sizeof result - 1 - sent || memcmp(buf, result + sent, n)) goto bad;
        if (code == ZERO) return answer(c, 0, 0);
        if (code) return answer(c, 0, code);
        if (n > 2) n = 2, short_writes++;
        sent += n;
        return answer(c, n, 0);
    }
    if (file != FILE_NO || !live) goto bad;
    if (op == CLOSE) {
        live = 0;
        return answer(c, 0, code);
    }
    if (op == SIZE) return answer(c, length, code);
    if (op == READ_AT) {
        uintptr_t start = (uintptr_t)buf - (uintptr_t)room;
        if (!n || start >= sizeof room || n > sizeof room - start || at >= length || n > length - at) goto bad;
        if (code == ZERO) return answer(c, 0, 0);
        if (code) return answer(c, 0, code);
        if (n > 7) n = 7, short_reads++;
        memcpy(buf, archive + at, n);
        return answer(c, n, 0);
    }
bad:
    wrong = 1;
    answer(c, 0, EIO);
}

static int trial(int index, int failure, uint64_t expected) {
    calls = opened = live = wrong = sent = 0;
    target = index;
    fault = failure;
    uint64_t status = read_log(args, sizeof args, room, sizeof room);
    if (wrong || live || calls <= index || status != expected ||
        (!expected && (!opened || sent != sizeof result - 1))) {
        printf("call %d, fault %d, status %llu, sent %zu\n", index, failure, (unsigned long long)status, sent);
        return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    FILE *source = fopen(argv[1], "rb");
    if (!source) return 2;
    length = fread(archive, 1, sizeof archive, source);
    if (fclose(source) || length <= sizeof room || length == sizeof archive) return 2;
    listen(event);
    if (!trial(-1, 0, 0)) return 1;
    int steps = calls, zeros = 0;
    for (int i = 0; i < steps; i++) {
        if (!trial(i, EIO, 1) || !trial(i, EINTR, trace[i] == CLOSE)) return 1;
        if (trace[i] == READ_AT || trace[i] == WRITE) {
            if (!trial(i, ZERO, 1)) return 1;
            zeros++;
        }
    }
    printf("%d calls tested for failure and interruption, %d for zero progress\n", steps, zeros);
    return zeros < 40 || !short_reads || !short_writes;
}
