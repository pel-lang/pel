#include "trap.h"
#include "disk.h"

extern uint64_t notes(const uint8_t *, uint64_t, uint8_t *, uint64_t, uint8_t *, uint64_t,
                      uint8_t *, uint64_t);

enum { FIRST = 10, FOLDER = 1000, LINES = 4096, WIDE = 40, ROOM = 1 << 15, STAGE = 1 << 16 };
static const char *const PATH = "data/notes.log", *const NEXT = "data/notes.log.next";

static char texts[LINES][WIDE];
static int issued, acked, listed, reading, goal, plain;
static uint8_t room[ROOM], stage[STAGE], out[1 << 12];
static char said[1 << 16], line[128];
static size_t partial;
static uint64_t crashes, kills, short_calls, runs;

static void fill(void) {
    char *p = texts[issued++];
    if (plain) {
        strcpy(p, dice(8) ? "same" : "other");
        return;
    }
    int n = snprintf(p, WIDE, "%llx", (unsigned long long)dice(UINT64_MAX >> 12));
    for (int more = (int)dice(20); more; more--) p[n++] = 'a';
    p[dice(4) ? (uint64_t)n : 0] = 0;
}

static void finish(char *text) {
    char *rest;
    long n = strtol(text, &rest, 10);
    if (!reading) {
        check(*rest == ' ' && n == listed + 1 && n <= issued, "an unknown note was listed");
        check(!strcmp(rest + 1, texts[n - 1]), "a note changed");
        listed++;
        if (acked < listed) acked = listed;
        return;
    }
    check(!*rest && n == acked + 1 && n <= issued, "a wrong note was confirmed");
    acked++;
}

static void hear(const char *text, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (text[i] != '\n') {
            check(partial < sizeof line - 1, "a long line");
            line[partial++] = text[i];
            continue;
        }
        line[partial] = 0;
        partial = 0;
        finish(line);
    }
}

static size_t offered, taken;

static void trap(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    uint64_t a = REG(c, 0), b = REG(c, 1), n = REG(c, 2), at = REG(c, 3);
    const char *path = (const char *)REG(c, NAMED);
    int call = (int)REG(c, NUMBER), file = (int)a - FIRST;
    int quick = call == REMOVE || call == RENAME || call == SIZE || call == LOCK || call == CLOSE ||
                (call == OPEN && (REG(c, NAMED + 1) & O_CREAT));
    if (!quick && dice(12) == 0) return answer(c, 0, EINTR);
    if (call == READ) {
        if (!reading) {
            check(listed >= acked, "a confirmed note is missing");
            reading = 1;
            issued = acked = listed;
        }
        if (taken == offered) {
            offered = taken = 0;
            int more = goal > issued ? 1 + (int)dice(plain ? 2 : 6) : 0;
            for (; more && issued < LINES; more--) {
                fill();
                offered += (size_t)snprintf(said + offered, WIDE + 1, "%s\n", texts[issued - 1]);
            }
        }
        size_t size = offered - taken < n ? offered - taken : n;
        if (size) size = 1 + dice(size);
        memcpy((void *)b, said + taken, size);
        taken += size;
        return answer(c, size, 0);
    }
    if (call == WRITE) {
        if (a == 2) return answer(c, n, 0);
        check(a == 1, "a write to an unknown file");
        if (n) n = 1 + dice(n);
        hear((const char *)b, n);
        return answer(c, n, 0);
    }
    if (call == OPEN) {
        uint64_t flags = REG(c, NAMED + 1);
        if (!strcmp(path, "data/")) return answer(c, FOLDER, 0);
        check(!strcmp(path, PATH) || !strcmp(path, NEXT), "an unknown path");
        int open = disk_open(path);
        if (flags & O_CREAT) {
            check((flags & O_EXCL) && REG(c, NAMED + 2) == 0600, "wrong flags");
            if (open >= 0) return answer(c, 0, EEXIST);
            return answer(c, (uint64_t)disk_create(path) + FIRST, 0);
        }
        return open < 0 ? answer(c, 0, ENOENT) : answer(c, (uint64_t)open + FIRST, 0);
    }
    if (call == REMOVE) {
        if (disk_open(path) < 0) return answer(c, 0, ENOENT);
        int last = spent();
        if (!last || dice(2)) bind_name(name_of(path), -1);
        if (last) burn();
        return answer(c, 0, 0);
    }
    if (call == RENAME) {
        const char *to = (const char *)REG(c, NAMED ? 3 : 1);
        check(!strcmp(path, NEXT) && !strcmp(to, PATH), "a wrong rename");
        disk_rename(path, to);
        return answer(c, 0, 0);
    }
    if (call == CLOSE) return answer(c, 0, 0);
    if (a == FOLDER) {
        check(call == SYNC, "a wrong call on a folder");
        disk_sync_folder(PATH);
        return answer(c, 0, 0);
    }
    check(file >= 0 && file < used, "an unknown file");
    if (call == LOCK) return answer(c, (uint64_t)disk_lock(file), 0);
    if (call == SIZE) return answer(c, (uint64_t)disk_size(file), 0);
    if (call == READ_AT) {
        if (at >= nodes[file].size) return answer(c, 0, 0);
        if (n > nodes[file].size - at) n = nodes[file].size - at;
        if (n > 1 && dice(3) == 0) n = 1 + dice(n);
        disk_read(file, (uint8_t *)b, n, at);
        return answer(c, n, 0);
    }
    if (call == WRITE_AT) {
        if (n > 1 && dice(3) == 0) {
            n = 1 + dice(n);
            short_calls++;
        }
        disk_write(file, (const uint8_t *)b, n, at);
        return answer(c, n, 0);
    }
    if (call == CUT) {
        disk_cut(file, b);
        return answer(c, 0, 0);
    }
    check(call == SYNC || call == SYNC_DATA, "an unknown call");
    return disk_sync(file) ? answer(c, 0, EIO) : answer(c, 0, 0);
}

static void work(int more) {
    reading = listed = 0;
    partial = offered = taken = 0;
    goal = acked + more;
    memset(stage, 0, sizeof stage);
    uint8_t args[64];
    int n = snprintf((char *)args, sizeof args, "notes%c%s", 0, PATH) + 1;
    uint64_t before = faults;
    uint64_t status = notes(args, (uint64_t)n, room, sizeof room, stage, sizeof stage, out,
                            sizeof out);
    check(status == (faults > before ? 2 : 0), "a wrong exit status");
    if (!status) check(reading && acked == issued, "a note was not confirmed");
    runs++;
}

static void fresh(uint64_t start) {
    seed = start;
    used = issued = acked = 0;
    plain = (int)dice(2);
    for (int i = 0; i < NAMES; i++) {
        bound[i] = safe[i] = -1;
        choices[i] = 0;
    }
}

static void run(uint64_t start, long first) {
    volatile int round = 0;
    volatile long next = first;
    volatile uint64_t before = 0;
    fresh(start);
    while (round++ < 6) {
        fuse = next;
        failing = 0;
        if (round > 1 && dice(6) == 0) {
            fuse = 0;
            failing = 1 + (long)dice(12);
        }
        before = faults;
        int how = setjmp(crash);
        if (!how) work(12);
        fuse = failing = 0;
        if ((how || faults > before) && dice(3) == 0) {
            kills++;
        } else {
            power();
            crashes++;
        }
        next = 1 + (long)dice(40);
    }
    if (!setjmp(crash)) work(2);
}

static long measure(uint64_t start) {
    fresh(start);
    fuse = failing = steps = 0;
    if (setjmp(crash)) check(0, "unexpected crash");
    work(12);
    return steps;
}

int main(int argc, char **argv) {
    int seeds = argc > 1 ? atoi(argv[1]) : 40;
    listen(trap);
    for (int s = 1; s <= seeds; s++) {
        uint64_t start = (uint64_t)s * 0x9e3779b97f4a7c15u;
        long total = measure(start);
        for (long k = 1; k <= total; k++) run(start, k);
    }
    printf("%llu power losses, %llu kills, %llu failed syncs, %llu short writes, "
           "%llu complete runs\n",
           (unsigned long long)crashes, (unsigned long long)kills, (unsigned long long)faults,
           (unsigned long long)short_calls, (unsigned long long)runs);
    return 0;
}
