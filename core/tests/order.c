#define _GNU_SOURCE
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

enum { CLOSE = 57, WRITE_AT = 68, SYNC = 82, SYNC_DATA = 83, SEND = 206, FILES = 65536, ROOM = 1 << 26 };

static char room[ROOM];
static unsigned char dirty[FILES];
static volatile pid_t child;

static void pass_on(int number) { kill(child, number); }

static int named(uint64_t file, const char *path) {
    char link[64], name[PATH_MAX];
    snprintf(link, sizeof link, "/proc/%d/fd/%d", (int)child, (int)file);
    ssize_t n = readlink(link, name, sizeof name - 1);
    if (n < 0) return 0;
    name[n] = 0;
    return strcmp(name, path) == 0;
}

static int fault(const char *text) {
    fprintf(stderr, "order: %s\n", text);
    kill(child, SIGKILL);
    exit(1);
}

static uint64_t count(uint64_t from, uint64_t size, const char *word) {
    uint64_t n = strlen(word), found = 0;
    if (size > ROOM) fault("a call moves too much");
    struct iovec here = {room, size}, there = {(void *)from, size};
    if (process_vm_readv(child, &here, 1, &there, 1, 0) != (ssize_t)size) fault("cannot read the server");
    for (uint64_t i = 0; i + n <= size; i++)
        if (room[i] == word[0] && memcmp(room + i, word, n) == 0) found++;
    return found;
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    int always = strcmp(argv[1], "always") == 0, status, sent = 0;
    const char *path = argv[2];
    child = fork();
    if (child == 0) {
        ptrace(PTRACE_TRACEME, 0, 0, 0);
        execv(argv[3], argv + 3);
        _exit(127);
    }
    signal(SIGTERM, pass_on);
    signal(SIGINT, pass_on);
    if (waitpid(child, &status, 0) != child || !WIFSTOPPED(status)) return 2;
    if (ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_TRACESYSGOOD | PTRACE_O_EXITKILL) != 0) return 2;
    struct __ptrace_syscall_info now, call = {0};
    uint64_t entries = 0, replies = 0, syncs = 0;
    for (;;) {
        if (ptrace(PTRACE_SYSCALL, child, 0, sent) < 0 && errno != ESRCH) return 2;
        sent = 0;
        while (waitpid(child, &status, 0) < 0)
            if (errno != EINTR) return 2;
        if (WIFEXITED(status) || WIFSIGNALED(status)) break;
        if (WSTOPSIG(status) != (SIGTRAP | 0x80)) {
            if (WSTOPSIG(status) != SIGTRAP) sent = WSTOPSIG(status);
            continue;
        }
        if (ptrace(PTRACE_GET_SYSCALL_INFO, child, sizeof now, &now) < 0) return 2;
        if (now.op == PTRACE_SYSCALL_INFO_ENTRY) {
            call = now;
            if (now.entry.nr != SEND) continue;
            replies += count(now.entry.args[1], now.entry.args[2], "+OK\r\n");
            if (replies > entries) fault("a reply before its entry");
            for (int file = 0; always && file < FILES; file++)
                if (dirty[file] && named(file, path)) fault("a reply before the sync");
        } else if (now.op == PTRACE_SYSCALL_INFO_EXIT && !now.exit.is_error) {
            uint64_t file = call.entry.args[0], what = call.entry.nr;
            if (file >= FILES) continue;
            if (what == CLOSE) dirty[file] = 0;
            if (what == SYNC || what == SYNC_DATA) dirty[file] = 0, syncs++;
            if (what == WRITE_AT && now.exit.rval > 0) {
                dirty[file] = 1;
                if (named(file, path)) entries += count(call.entry.args[1], now.exit.rval, "order:");
            }
        }
    }
    fprintf(stderr, "order: %llu entries, %llu replies, %llu syncs\n", (unsigned long long)entries,
            (unsigned long long)replies, (unsigned long long)syncs);
    return WIFEXITED(status) ? WEXITSTATUS(status) : 1;
}
