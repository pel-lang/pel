#include "trap.h"

enum { BLOCK = 32768, MAX = BLOCK * 2 + 7 };
extern uint64_t cmp(const uint8_t *, uint64_t, uint8_t *, uint64_t, uint8_t *, uint64_t);

static const uint8_t args[] = "cmp\0first\0second";
static const uint64_t fd[] = {19, 5};
static uint8_t contents[2][MAX], buffers[2][BLOCK];
static size_t lengths[2], positions[2];
static int opened, live, calls, fault, error, failed_close, wrong;
static int short_reads, interrupted, second_failed, close_failures;

static void event(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    int code = calls++ == fault ? error : 0;
    if (calls > 512) _Exit(3);
    if (REG(c, NUMBER) == OPEN) {
        const uint8_t *path = opened == 0 ? args + 4 : args + 10;
        if (opened >= 2 || (uintptr_t)path != REG(c, NAMED)) goto bad;
        if (code) {
            interrupted += code == EINTR;
            second_failed += opened == 1 && code == EIO;
            return answer(c, 0, code);
        }
        live |= 1 << opened;
        return answer(c, fd[opened++], 0);
    }
    int i = REG(c, 0) == fd[0] ? 0 : 1;
    if (REG(c, 0) != fd[i] || !(live & (1 << i))) goto bad;
    if (REG(c, NUMBER) == CLOSE) {
        if (i == 0 && (live & 2)) goto bad;
        live &= ~(1 << i);
        if (code) {
            failed_close = 1;
            close_failures++;
        }
        return answer(c, 0, code);
    }
    if (REG(c, NUMBER) == READ) {
        if (live != 3) goto bad;
        size_t size = REG(c, 2);
        uintptr_t start = REG(c, 1) - (uintptr_t)buffers[i];
        if (!size || start >= BLOCK || size > BLOCK - start) goto bad;
        if (code) {
            interrupted += code == EINTR;
            return answer(c, 0, code);
        }
        size_t left = lengths[i] - positions[i];
        size_t cap = i ? 7919 : 2731;
        size_t n = left < size ? left : size;
        if (n > cap) {
            short_reads++;
            n = cap;
        }
        memcpy(buffers[i] + start, contents[i] + positions[i], n);
        positions[i] += n;
        return answer(c, n, 0);
    }
bad:
    wrong = 1;
    answer(c, 0, EIO);
}

static int trial(int index, int failure, uint64_t expected) {
    positions[0] = positions[1] = 0;
    opened = live = calls = failed_close = wrong = 0;
    fault = index;
    error = failure;
    uint64_t actual = cmp(args, sizeof args, buffers[0], BLOCK, buffers[1], BLOCK);
    if (wrong || live || calls <= fault) return 0;
    if (error == EIO || failed_close) return actual == 2;
    if (!expected && (positions[0] != lengths[0] || positions[1] != lengths[1])) return 0;
    return opened == 2 && actual == expected;
}

int main(void) {
    listen(event);
    int cases = 0;
    const size_t sizes[] = {0, 1, BLOCK - 1, BLOCK, BLOCK + 1, MAX};
    for (size_t k = 0; k < sizeof sizes / sizeof sizes[0]; k++) {
        for (int kind = 0; kind < 3; kind++) {
            size_t n = sizes[k];
            lengths[0] = lengths[1] = n;
            if (n == 0 && kind) continue;
            for (size_t j = 0; j < n; j++) contents[0][j] = contents[1][j] = (uint8_t)(j * 17);
            if (kind == 1) contents[1][n - 1] ^= 1;
            if (kind == 2) lengths[0]--;
            if (!trial(-1, 0, kind != 0)) return 1;
            int steps = calls;
            cases++;
            for (int at = 0; at < steps; at++) {
                if (!trial(at, EIO, kind != 0) || !trial(at, EINTR, kind != 0)) {
                    printf("size %zu kind %d call %d\n", n, kind, at);
                    return 1;
                }
                cases += 2;
            }
        }
    }
    printf("%d comparisons, %d second opens and %d closes failed\n", cases, second_failed, close_failures);
    return cases < 200 || !short_reads || !interrupted || !second_failed || !close_failures;
}
