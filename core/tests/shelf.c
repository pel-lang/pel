#define DISK_KEPT 30
#include "trap.h"
#include "disk.h"

extern uint64_t shelf(const uint8_t *, uint64_t, uint64_t *, uint64_t, uint8_t *, uint64_t,
                      uint8_t *, uint64_t);

enum {
    FIRST = 10, FOLDER = 1000, KEYS = 8, ROUNDS = 4096, TABLE = 1 << 13, ROOM = 1 << 21,
    WORDS = 24, LONG = 60
};
static const char *const PATH = "data/shelf.log", *const NEXT = "data/shelf.log.next";

struct item {
    uint64_t deadline;
    uint32_t size;
    uint16_t live, letter;
};
struct state {
    struct item keys[KEYS];
    uint64_t late[4], last[2], gone[2], added;
    struct { uint64_t id[2], v; } row[LONG];
    uint16_t hash[WORDS], set[WORDS], list[LONG], length, more, rows, there;
    uint32_t none;
};

static struct state past[ROUNDS], seen;
static int issued, acked, reading, goal;
static uint64_t table[TABLE];
static uint8_t memory[ROOM], area[ROOM], heard[1 << 16], batch[1 << 15];
static size_t held;
static int rewritten;
static uint64_t crashes, kills, short_calls, swaps, runs, pushed, copies;

static size_t entry(uint8_t *p, int kind, int key, const struct item *x) {
    uint32_t k = kind == 4 ? 0 : 1 + (uint32_t)key % 3, v = kind == 1 ? x->size : 0;
    p[0] = (uint8_t)kind;
    memcpy(p + 1, &k, 4);
    memcpy(p + 5, &v, 4);
    memcpy(p + 9, &x->deadline, 8);
    memset(p + 17, 'a' + key, k);
    memset(p + 17 + k, (int)x->letter, v);
    return 17 + k + v;
}

static size_t repeat(uint8_t *p, int key, struct item *x) {
    uint32_t more = 1 + (uint32_t)dice(30), n, k = 1 + (uint32_t)key % 3;
    if (!x->live) *x = (struct item){0, 0, 1, (uint16_t)dice(256)};
    if (!x->size) x->letter = (uint16_t)dice(256);
    x->size += more;
    char name[4] = {0};
    memset(name, 'a' + key, k);
    n = (uint32_t)sprintf((char *)p + 17, "*3\r\n$6\r\nAPPEND\r\n$%u\r\n%s\r\n$%u\r\n", k, name, more);
    memset(p + 17 + n, (int)x->letter, more);
    n += more;
    memcpy(p + 17 + n, "\r\n", 2);
    n += 2;
    memset(p, 0, 17);
    p[0] = 5;
    memcpy(p + 5, &n, 4);
    return 17 + n;
}

static size_t request(uint8_t *p, const char *text) {
    char *to = (char *)p + 17, copy[4096];
    int words = 0;
    strcpy(copy, text);
    for (const char *c = text; *c; c++) words += *c == ' ';
    to += sprintf(to, "*%d\r\n", words + 1);
    for (char *w = strtok(copy, " "); w; w = strtok(NULL, " "))
        to += sprintf(to, "$%zu\r\n%s\r\n", strlen(w), w);
    uint32_t n = (uint32_t)(to - (char *)p - 17);
    memset(p, 0, 17);
    p[0] = 5;
    memcpy(p + 5, &n, 4);
    return 17 + n;
}

static void left(struct state *s) {
    int fields = 0, members = 0;
    for (int i = 0; i < WORDS; i++) {
        fields += s->hash[i] != 0;
        members += s->set[i] != 0;
    }
    if (!fields) s->late[0] = 0;
    if (!s->length) s->late[1] = 0;
    if (!members) s->late[2] = 0;
}

static void flow(char *text, struct state *s) {
    int pick = s->there ? (int)dice(8) : 0, i = (int)dice(s->rows ? s->rows : 1);
    if (pick < 5 && s->rows < LONG) {
        int none = dice(12) == 0, wide = (int)dice(8) ? 1 : 300;
        s->last[1] = dice(3) ? s->last[1] + 1 : 0;
        s->last[0] += !s->last[1] ? 1 + dice(1u << 20) : 0;
        uint64_t v = 1 + dice(999);
        s->row[s->rows].id[0] = s->last[0];
        s->row[s->rows].id[1] = s->last[1];
        s->row[s->rows++].v = v;
        if (none) memset(s->row, 0, sizeof s->row), s->rows = 0;
        s->there = 1;
        s->added++;
        sprintf(text, "XADD flow %s%llu-%llu v %0*llu w w", none ? "MAXLEN 0 " : "",
                (unsigned long long)s->last[0], (unsigned long long)s->last[1], wide,
                (unsigned long long)v);
    } else if (pick < 7 && s->rows) {
        const uint64_t *id = s->row[i].id;
        sprintf(text, "XDEL flow %llu-%llu", (unsigned long long)id[0], (unsigned long long)id[1]);
        if (id[0] > s->gone[0] || (id[0] == s->gone[0] && id[1] > s->gone[1]))
            memcpy(s->gone, id, sizeof s->gone);
        memmove(s->row + i, s->row + i + 1, (size_t)(LONG - 1 - i) * sizeof *s->row);
        memset(s->row + LONG - 1, 0, sizeof *s->row);
        s->rows--;
    } else {
        s->last[0] += 1 + dice(9);
        s->added += dice(5);
        sprintf(text, "XSETID flow %llu-%llu ENTRIESADDED %llu", (unsigned long long)s->last[0],
                (unsigned long long)s->last[1], (unsigned long long)s->added);
    }
}

static size_t contain(uint8_t *p, struct state *s) {
    static const char *const names[] = {"hash", "list", "set", "flow"};
    char text[4096];
    char *to = text;
    if (dice(4) == 0) {
        flow(text, s);
        return request(p, text);
    }
    int pick = (int)dice(10), wide = (int)dice(8) ? 1 : 300, i = (int)dice(WORDS);
    if (pick < 3) {
        to += sprintf(to, "HSET hash");
        for (int more = 1 + (int)dice(6); more; more--, i = (int)dice(WORDS)) {
            s->hash[i] = (uint16_t)(1 + dice(999));
            to += sprintf(to, " field%d %0*d", i, wide, s->hash[i]);
        }
    } else if (pick == 3) {
        s->hash[i] = 0;
        to += sprintf(to, "HDEL hash field%d", i);
    } else if (pick < 6 && s->length < LONG) {
        uint16_t v = (uint16_t)(1 + dice(999));
        int first = (int)dice(2);
        if (first) memmove(s->list + 1, s->list, sizeof s->list - sizeof *s->list);
        s->list[first ? 0 : s->length] = v;
        s->length++;
        to += sprintf(to, "%s list %0*d", first ? "LPUSH" : "RPUSH", wide, v);
    } else if (pick == 6 && s->length) {
        memmove(s->list, s->list + 1, sizeof s->list - sizeof *s->list);
        s->list[LONG - 1] = 0;
        s->length--;
        to += sprintf(to, "LPOP list");
    } else if (pick < 9) {
        s->set[i] = pick != 8;
        to += sprintf(to, "%s set %d", pick != 8 ? "SADD" : "SREM", i);
    } else {
        left(s);
        int k = (int)dice(4), there = k == 1 ? s->length : k == 3 && s->there;
        for (int j = 0; j < WORDS; j++) there |= k != 1 && k != 3 && (k ? s->set : s->hash)[j] != 0;
        uint64_t late = dice(3) ? 100000 + dice(1000) : 0;
        if (there) s->late[k] = late;
        uint32_t size = (uint32_t)strlen(names[k]);
        memset(p, 0, 17);
        p[0] = 3;
        memcpy(p + 1, &size, 4);
        memcpy(p + 9, &late, 8);
        memcpy(p + 17, names[k], size);
        return 17 + size;
    }
    left(s);
    return request(p, text);
}

static size_t fill(void) {
    struct state *s = &past[issued + 1];
    *s = past[issued++];
    size_t n = 1;
    batch[0] = (uint8_t)dice(2);
    for (int more = 1 + (int)dice(5); more; more--) {
        if (dice(2)) {
            n += contain(batch + n, s);
            continue;
        }
        int key = (int)dice(KEYS), pick = (int)dice(20);
        struct item *x = &s->keys[key], none = {0};
        if (pick == 0) {
            memset(s, 0, sizeof *s);
            n += entry(batch + n, 4, 0, &none);
        } else if (pick < 4) {
            *x = none;
            n += entry(batch + n, 2, key, &none);
        } else if (pick < 6 && x->size < 600) {
            n += repeat(batch + n, key, x);
        } else if (pick < 7 && x->live) {
            x->deadline = dice(3) ? 100000 + dice(1000) : 0;
            n += entry(batch + n, 3, key, x);
        } else {
            uint64_t late = dice(3) ? 0 : 100000 + dice(1000);
            *x = (struct item){late, (uint32_t)(dice(6) ? dice(60) : dice(700)), 1,
                               (uint16_t)dice(256)};
            if (!x->size) x->letter = 0;
            n += entry(batch + n, 1, key, x);
        }
    }
    return n;
}

static uint64_t mixed(uint64_t sum, uint64_t word) {
    uint64_t x = (sum ^ word) * 11400714819323198485u;
    return x ^ x >> 32;
}

static void only_frames(const struct node *f) {
    uint64_t sum = 0, word, at = 32;
    for (int i = 0; i < 16; i += 8) {
        memcpy(&word, f->now + i, 8);
        sum = mixed(sum, word);
    }
    while (at < f->size) {
        memcpy(&word, f->now + at, 8);
        check(word < f->size - at, "a damaged tail was kept");
        uint64_t end = at + (word + 7) / 8 * 8 + 24;
        for (; at < end; at += 8) {
            memcpy(&word, f->now + at, 8);
            sum = mixed(sum, word);
        }
        memcpy(&word, f->now + at, 8);
        check(word == sum, "a damaged tail was kept");
        at += 8;
    }
}

static void compare(void) {
    only_frames(&nodes[bound[0]]);
    for (int k = acked; k <= issued; k++) {
        if (memcmp(&past[k], &seen, sizeof seen)) continue;
        past[0] = past[k];
        acked = issued = 0;
        reading = 1;
        return;
    }
    check(0, "the state is not one of the last states");
}

static void single(const uint8_t *p, uint32_t k, uint32_t v) {
    uint64_t late;
    memcpy(&late, p + 9, 8);
    if (p[0] == 3) {
        int which = p[17] == 'h' ? 0 : p[17] == 'l' ? 1 : p[17] == 's' ? 2 : 3;
        check(!seen.late[which], "a second deadline");
        seen.late[which] = late;
        return;
    }
    int key = p[17] - 'a';
    check(p[0] == 1 && key >= 0 && key < KEYS && k == 1 + (uint32_t)key % 3, "a wrong key");
    struct item *x = &seen.keys[key];
    check(!x->live, "a key was listed twice");
    *x = (struct item){late, v, 1, v ? p[17 + k] : 0};
    for (uint32_t i = 0; i < v; i++) check(p[17 + k + i] == x->letter, "a wrong value");
}

static void number(const char *text, uint64_t *id) {
    char *end;
    id[0] = strtoull(text, &end, 10);
    check(*end == '-', "a wrong ID");
    id[1] = strtoull(end + 1, NULL, 10);
}

static void repeated(char *p, uint32_t size) {
    static char text[1 << 16];
    char *word[600];
    int n = 0;
    check(size < sizeof text, "a long request");
    memcpy(text, p, size);
    text[size] = 0;
    for (char *w = strtok(text, "\r\n"); w && n < 600; w = strtok(NULL, "\r\n"))
        if (*w != '$' && *w != '*') word[n++] = w;
    check(n > 2, "a short request");
    if (!strcmp(word[0], "HSET")) {
        check(!strcmp(word[1], "hash"), "a wrong hash");
        for (int i = 2; i < n; i += 2) seen.hash[atoi(word[i] + 5)] = (uint16_t)atoi(word[i + 1]);
    } else if (!strcmp(word[0], "SADD")) {
        check(!strcmp(word[1], "set"), "a wrong set");
        for (int i = 2; i < n; i++) seen.set[atoi(word[i])] = 1;
    } else if (!strcmp(word[0], "XADD")) {
        check(!strcmp(word[1], "flow") && !seen.there && seen.rows < LONG, "a wrong stream");
        if (!strcmp(word[2], "MAXLEN")) return check(!seen.rows, "a stream is not empty");
        check(n == 7 && !strcmp(word[3], "v") && !strcmp(word[5], "w"), "a wrong entry");
        number(word[2], seen.row[seen.rows].id);
        seen.row[seen.rows++].v = strtoull(word[4], NULL, 10);
    } else if (!strcmp(word[0], "XSETID")) {
        check(n == 7 && !seen.there, "a wrong stream");
        number(word[2], seen.last);
        seen.added = strtoull(word[4], NULL, 10);
        number(word[6], seen.gone);
        seen.there = 1;
    } else {
        check(!strcmp(word[0], "RPUSH") && !strcmp(word[1], "list"), "a wrong list");
        for (int i = 2; i < n; i++) seen.list[seen.length++] = (uint16_t)atoi(word[i]);
    }
}

static void hear(const uint8_t *text, size_t n) {
    if (reading) {
        check(n == 1 && *text == '+' && acked < issued, "a wrong answer");
        acked++;
        return;
    }
    check(held + n <= sizeof heard, "a long list");
    memcpy(heard + held, text, n);
    held += n;
    size_t at = 0;
    while (at < held) {
        if (heard[at] == 255) return compare();
        if (held - at < 17) break;
        uint32_t k, v;
        memcpy(&k, heard + at + 1, 4);
        memcpy(&v, heard + at + 5, 4);
        if (held - at < 17 + k + v) break;
        if (heard[at] == 5) repeated((char *)heard + at + 17, v);
        else single(heard + at, k, v);
        at += 17 + k + v;
    }
    memmove(heard, heard + at, held - at);
    held -= at;
}

static int copied(const struct node *f, uint64_t from) {
    for (int i = 2; i < NAMES; i++) {
        if (safe[i] < 0) continue;
        const struct node *k = &nodes[safe[i]];
        if (k->held == f->size - from && !memcmp(k->kept, f->now + from, k->held)) {
            copies++;
            return 1;
        }
    }
    return 0;
}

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
        check(reading && acked == issued, "a change was not confirmed");
        size_t size = issued < goal ? fill() : 0;
        check(size <= n, "a long batch");
        memcpy((void *)b, batch, size);
        return answer(c, size, 0);
    }
    if (call == WRITE) {
        check(a == 1 || a == 2, "a write to an unknown file");
        if (n) n = 1 + dice(n);
        if (a == 1) hear((const uint8_t *)b, n);
        return answer(c, n, 0);
    }
    if (call == OPEN) {
        uint64_t flags = REG(c, NAMED + 1);
        if (!strcmp(path, "data/")) return answer(c, FOLDER, 0);
        int part = !strncmp(path, PATH, strlen(PATH)) && !strncmp(path + strlen(PATH), ".cut-", 5);
        check(part || !strcmp(path, PATH) || !strcmp(path, NEXT), "an unknown path");
        int open = disk_open(path);
        if (flags & O_CREAT) {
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
        swaps += reading;
        disk_rename(path, to);
        return answer(c, 0, 0);
    }
    if (call == CLOSE || call == WAIT) return answer(c, 0, 0);
    if (a == FOLDER) {
        check(call == SYNC, "a wrong call on a folder");
        disk_sync_folder(PATH);
        return answer(c, 0, 0);
    }
    check(file >= 0 && file < used, "an unknown file");
    if (call == LOCK) {
        if ((reading || file == bound[0]) && dice(3) == 0) return answer(c, 0, EAGAIN);
        return answer(c, (uint64_t)disk_lock(file), 0);
    }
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
    if (call == WRITE_OUT) {
        pushed++;
        return answer(c, 0, 0);
    }
    if (call == CUT) {
        if (file == bound[0] && b < nodes[file].size) check(copied(&nodes[file], b), "a tail was cut before its copy was safe");
        disk_cut(file, b);
        return answer(c, 0, 0);
    }
    check(call == SYNC || call == SYNC_DATA, "an unknown call");
    return disk_sync(file) ? answer(c, 0, EIO) : answer(c, 0, 0);
}

static void work(int more) {
    reading = 0;
    held = 0;
    memset(&seen, 0, sizeof seen);
    goal = more;
    memset(memory, (int)dice(256), sizeof memory);
    uint8_t args[64];
    int n = snprintf((char *)args, sizeof args, "shelf%c%s", 0, PATH) + 1;
    uint64_t before = faults;
    uint64_t status = shelf(args, (uint64_t)n, table, TABLE, memory, ROOM, area, ROOM);
    check(!status || faults > before, "a wrong exit status");
    if (!status) check(reading && acked == issued, "a change was not confirmed");
    runs++;
}

static void first_version(void) {
    uint64_t head[4] = {0, 1, 32, 0};
    memcpy(head, "PELLOG1\n", 8);
    for (int i = 0; i < 3; i++) head[3] = mixed(head[3], head[i]);
    int file = disk_create(PATH);
    disk_write(file, (const uint8_t *)head, sizeof head, 0);
    settle(&nodes[file]);
    disk_sync_folder(PATH);
}

static void fresh(uint64_t start) {
    seed = start;
    used = issued = acked = 0;
    memset(past, 0, sizeof *past);
    for (int i = 0; i < NAMES; i++) {
        bound[i] = safe[i] = -1;
        choices[i] = 0;
    }
    fuse = 0;
    if (dice(2)) first_version();
}

static void run(uint64_t start, long first, int rounds) {
    volatile int round = 0;
    volatile long next = first;
    volatile uint64_t before = 0;
    fresh(start);
    while (round++ < 6) {
        fuse = next;
        failing = 0;
        if (round > 1 && dice(6) == 0) {
            fuse = 0;
            failing = 1 + (long)dice(60);
        }
        before = faults;
        int how = setjmp(crash);
        if (!how) work(rounds);
        fuse = failing = 0;
        if ((how || faults > before) && dice(3) == 0) {
            kills++;
        } else {
            power();
            crashes++;
        }
        next = 1 + (long)dice(dice(3) ? 200 : 8);
    }
    if (!setjmp(crash)) work(2);
}

static long measure(uint64_t start, int rounds) {
    fresh(start);
    fuse = failing = steps = 0;
    if (setjmp(crash)) check(0, "unexpected crash");
    uint64_t before = swaps;
    work(rounds);
    rewritten += swaps > before;
    return steps;
}

int main(int argc, char **argv) {
    int seeds = argc > 1 ? atoi(argv[1]) : 4, rounds = argc > 2 ? atoi(argv[2]) : 100;
    int first = argc > 3 ? atoi(argv[3]) : 1;
    listen(trap);
    for (int s = first; s < first + seeds; s++) {
        uint64_t start = (uint64_t)s * 0x9e3779b97f4a7c15u;
        long total = measure(start, rounds);
        for (long k = 1; k <= total; k++) run(start, k, rounds);
    }
    check(pushed > 0, "no write was pushed out");
    check(copies > 0, "no tail was copied");
    check(rewritten > seeds * 3 / 4, "the log was seldom rewritten");
    printf("%llu power losses, %llu kills, %llu failed syncs, %llu short writes, "
           "%llu new files, %llu complete runs\n",
           (unsigned long long)crashes, (unsigned long long)kills, (unsigned long long)faults,
           (unsigned long long)short_calls, (unsigned long long)swaps, (unsigned long long)runs);
    return 0;
}
