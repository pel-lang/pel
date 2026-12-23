#ifndef TRAP_H
#define TRAP_H

#if defined(__APPLE__)
#define _XOPEN_SOURCE 700
#define _DARWIN_C_SOURCE
#else
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>

#if defined(__APPLE__)
#define REG(c, k) ((c)->uc_mcontext->__ss.__x[k])
#define PC(c) ((c)->uc_mcontext->__ss.__pc)
enum {
    READ = 3, WRITE = 4, READ_AT = 153, WRITE_AT = 154, OPEN = 5, REMOVE = 10,
    RENAME = 128, SIZE = 199, CUT = 201, LOCK = 131, SYNC = 92, SYNC_DATA = 92,
    CLOSE = 6, WRITE_OUT = 95, WAIT = 230, NUMBER = 16, NAMED = 0
};
#else
#define REG(c, k) ((c)->uc_mcontext.regs[k])
#define PC(c) ((c)->uc_mcontext.pc)
enum {
    READ = 63, WRITE = 64, READ_AT = 67, WRITE_AT = 68, OPEN = 56, REMOVE = 35,
    RENAME = 38, SIZE = 62, CUT = 46, LOCK = 32, SYNC = 82, SYNC_DATA = 83,
    CLOSE = 57, WRITE_OUT = 84, WAIT = 73, NUMBER = 8, NAMED = 1
};
#endif

static void answer(ucontext_t *c, uint64_t value, int error) {
#if defined(__APPLE__)
    uint32_t *flags = &c->uc_mcontext->__ss.__cpsr;
    *flags = error ? *flags | 1u << 29 : *flags & ~(1u << 29);
    REG(c, 0) = error ? (uint64_t)error : value;
    REG(c, 1) = 0x5555;
#else
    REG(c, 0) = error ? -(uint64_t)error : value;
#endif
}

static void listen(void (*heard)(int, siginfo_t *, void *)) {
    struct sigaction action = {0};
    action.sa_sigaction = heard;
    action.sa_flags = SA_SIGINFO | SA_NODEFER;
    sigaction(SIGTRAP, &action, NULL);
}

#endif
