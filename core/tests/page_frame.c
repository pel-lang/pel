#include "trap.h"
#include <sys/mman.h>

#if defined(__APPLE__)
enum { MAP = 197, UNMAP = 73 };
#else
enum { MAP = 222, UNMAP = 215 };
#endif

extern uint64_t page_frame(const uint8_t *, uint64_t);
enum { COUNT = 11, LIMIT = 4097 };
static const size_t stride[COUNT] = {1, 1, 8, 1, 1, 2, 4, 8, 4, 2, 1};
static _Alignas(16384) uint8_t block[COUNT][49152];
static uint8_t args[LIMIT + 7] = "frame";
static size_t length;
static int missing, closing, writing;
static volatile sig_atomic_t live, maps, releases, writes;

static void event(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    if (REG(c, NUMBER) == MAP) {
        int index = maps++;
        if (index >= COUNT || index != live || releases || writes || !length
            || REG(c, 0) || REG(c, 1) != length * stride[index]
            || REG(c, 2) != (PROT_READ | PROT_WRITE) || REG(c, 3) != (MAP_PRIVATE | MAP_ANONYMOUS)
            || REG(c, 4) != UINT64_MAX || REG(c, 5)) _Exit(91);
        if (index == 0) {
            for (int r = 2; r < 12; ++r) REG(c, r) = UINT64_MAX;
#if defined(__APPLE__)
            for (int r = 0; r < 8; ++r) c->uc_mcontext->__ns.__v[r] = 0;
#endif
        }
        if (index == missing) return answer(c, 0, EACCES);
        live++;
        return answer(c, (uintptr_t)block[index], 0);
    }
    if (REG(c, NUMBER) == WRITE) {
        if (live != COUNT || writes++ || REG(c, 0) != 1 || REG(c, 1) != (uintptr_t)block[3]
            || REG(c, 2) != length) _Exit(92);
        for (size_t i = 0; i < length; ++i) {
            if (block[3][i] != (args[i + 6] ^ args[5 + length - i])) _Exit(93);
        }
        return answer(c, length, writing);
    }
    if (REG(c, NUMBER) == UNMAP) {
        int index = --live;
        if (index < 0 || REG(c, 0) != (uintptr_t)block[index] || REG(c, 1) != length * stride[index]) _Exit(94);
        releases++;
        int error = index == closing || closing == COUNT ? 100 + index : 0;
        return answer(c, 0, error);
    }
    _Exit(95);
}

static void run(int overflow) {
    for (size_t j = 0; j < length; ++j) args[6 + j] = 35 + j * 137 % 211;
    if (overflow) args[6] = '!';
    args[6 + length] = 0;
    for (int i = 0; i < COUNT; ++i) memset(block[i], 0, length * stride[i]);
    live = maps = releases = writes = 0;
    uint64_t actual = page_frame(args, length + 7);
    int wanted = !length ? 0 : overflow ? 2 : COUNT;
    int failed = 0 <= missing && missing < wanted;
    int acquired = failed ? missing : wanted;
    int sent = acquired == COUNT;
    int last = closing == COUNT ? acquired - 1 : closing;
    int cleanup = 0 <= last && last < acquired ? 100 + last : 0;
    int expected = failed ? EACCES : overflow ? 12 : sent && writing ? writing : cleanup;
    if (live || maps != acquired + failed || writes != sent || releases != acquired || actual != (uint64_t)expected) {
        fprintf(stderr, "length %zu overflow %d faults %d %d %d, calls %d %d %d, live %d, got %llu expected %d\n",
            length, overflow, missing, closing, writing, maps, writes, releases, live, (unsigned long long)actual, expected);
        exit(1);
    }
}

int main(void) {
    listen(event);
    const size_t sizes[] = {1, 37, LIMIT};
    run(0);
    unsigned tests = 1;
    for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; ++i) {
        length = sizes[i];
        for (missing = -1; missing < COUNT; ++missing) {
            for (closing = -1; closing <= COUNT; ++closing) {
                for (writing = 0; writing <= EIO; writing += EIO) {
                    run(0);
                    tests++;
                }
            }
        }
        closing = COUNT;
        writing = 0;
        for (missing = -1; missing < 2; ++missing) {
            run(1);
            tests++;
        }
    }
    printf("%u frame histories\n", tests);
}
