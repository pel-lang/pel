#define DISK_MOST (1 << 24)
#include "trap.h"
#include "disk.h"
#include "btree.h"
#include <sys/mman.h>
#include <unistd.h>

#if defined(__APPLE__)
enum { RANDOM = 500 };
#else
enum { RANDOM = 278 };
#endif
enum { FIRST = 10, FOLDER = 1000, PAGE = 4096, MOST_KEYS = 1 << 15, LONGEST = 60000 };
static const char *const PATH = "data/store";
static const uint8_t *const NAME = (const uint8_t *)"data/store";

static uint8_t *edge(size_t size) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE), all = (size + page - 1) / page * page;
    uint8_t *p = mmap(0, all + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    check(p != MAP_FAILED && !mprotect(p + page, all, PROT_READ | PROT_WRITE), "no memory");
    return p + page + all - size;
}

typedef struct { uint8_t *key; uint32_t size, from, value; } Row;
typedef struct { Row *rows; size_t count; } Model;
static Model safe_rows, live_rows, old_rows;
static int committing, doomed;
static uint64_t *t, *cursor, *reader, cells, bytes;
static uint8_t *area, *key_edge, *out_edge, *value_edge;
static uint64_t crashes, kills, commits, changes, spills, undone, fell, damaged_seen, right_seen, full_disk;
static uint64_t quota;
static int style;

static void value_of(uint8_t *to, uint32_t from, uint32_t size) {
    uint64_t x = from * 0x9e3779b97f4a7c15u + size;
    for (uint32_t i = 0; i < size; i++) {
        if (i % 8 == 0) x = x * 6364136223846793005u + 1442695040888963407u;
        to[i] = (uint8_t)(x >> (i % 8 * 8));
    }
}

static int before(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    int way = memcmp(a, b, n < m ? n : m);
    return way ? way < 0 : n < m;
}

static size_t seat(const Model *m, const uint8_t *key, size_t n, int *found) {
    size_t low = 0, high = m->count;
    while (low < high) {
        size_t mid = (low + high) / 2;
        if (before(m->rows[mid].key, m->rows[mid].size, key, n)) low = mid + 1;
        else high = mid;
    }
    *found = low < m->count && !before(key, n, m->rows[low].key, m->rows[low].size);
    return low;
}

static void copy_model(Model *to, const Model *from) {
    memcpy(to->rows, from->rows, from->count * sizeof(Row));
    to->count = from->count;
}

static void model_put(Model *m, const uint8_t *key, size_t n, uint32_t from, uint32_t size) {
    int found;
    size_t i = seat(m, key, n, &found);
    if (!found) {
        check(m->count < MOST_KEYS, "too many keys");
        memmove(m->rows + i + 1, m->rows + i, (m->count - i) * sizeof(Row));
        m->count++;
        m->rows[i].key = malloc(n + 1);
        memcpy(m->rows[i].key, key, n);
        m->rows[i].size = (uint32_t)n;
    }
    m->rows[i].from = from;
    m->rows[i].value = size;
}

static int model_drop(Model *m, const uint8_t *key, size_t n) {
    int found;
    size_t i = seat(m, key, n, &found);
    if (found) {
        m->count--;
        memmove(m->rows + i, m->rows + i + 1, (m->count - i) * sizeof(Row));
    }
    return found;
}

static uint32_t turn(uint32_t x, int n) { return x << n | x >> (32 - n); }
static uint32_t word(const uint8_t *s) {
    return s[0] | s[1] << 8 | s[2] << 16 | (uint32_t)s[3] << 24;
}
static uint64_t wide(const uint8_t *s) { return word(s) | (uint64_t)word(s + 4) << 32; }
static uint32_t half(const uint8_t *s) { return s[0] | (uint32_t)s[1] << 8; }

static uint32_t sum_of(const uint8_t *s, size_t n) {
    const uint32_t a = 2654435761u, b = 2246822519u, c = 3266489917u, d = 668265263u, e = 374761393u;
    uint32_t v[4] = {a + b, b, 0, 0 - a};
    size_t i = 0;
    for (; i + 16 <= n; i += 16)
        for (int k = 0; k < 4; k++) v[k] = turn(v[k] + word(s + i + 4 * k) * b, 13) * a;
    uint32_t h = turn(v[0], 1) + turn(v[1], 7) + turn(v[2], 12) + turn(v[3], 18) + (uint32_t)n;
    for (; i + 4 <= n; i += 4) h = turn(h + word(s + i) * c, 17) * d;
    for (; i < n; i++) h = turn(h + s[i] * e, 11) * a;
    h = (h ^ h >> 15) * b;
    h = (h ^ h >> 13) * c;
    return h ^ h >> 16;
}

#define S t, cells, area, bytes

static const uint8_t *disk;
static uint64_t disk_end, pages, frees;
static uint8_t *seen;
static const Model *wanted;
static size_t reached;

static const uint8_t *page_of(uint32_t number, uint32_t stamp, int kind, int level) {
    const uint8_t *p = disk + (uint64_t)number * PAGE;
    check(number >= 2 && number < pages && (number + 1ull) * PAGE <= disk_end, "a page outside");
    check(!seen[number], "a page used twice");
    seen[number] = 1;
    check(word(p) == sum_of(p + 4, PAGE - 4), "a wrong checksum");
    check(word(p + 4) == number && word(p + 8) == stamp, "a wrong stamp");
    check(p[12] == kind && p[13] == level && p[22] == 0, "a wrong kind");
    return p;
}

static void walk(uint32_t number, uint32_t stamp, int level, const uint8_t *low, size_t low_size,
                 const uint8_t *high, size_t high_size) {
    static uint8_t text[LONGEST], other[LONGEST];
    const uint8_t *p = page_of(number, stamp, 1, level);
    uint32_t n = half(p + 14), top = half(p + 16), used = 0, skip = half(p + 20);
    check(n || level, "an empty leaf");
    check(32 + 8 * n <= top && top <= PAGE, "a wrong top");
    const uint8_t *was = low;
    size_t was_size = low_size;
    for (uint32_t i = 0; i <= n; i++) {
        uint32_t size = 0, tail = 0;
        const uint8_t *key = high, *cell = NULL;
        uint64_t slot = 0;
        if (i < n) {
            slot = wide(p + 32 + 8 * i);
            cell = p + (slot >> 16 & 65535);
            size = slot & 32767, tail = half(cell), key = cell + 2;
            check(cell >= p + top && key + size + tail <= p + PAGE, "a cell outside");
            check(size >= skip && !memcmp(key, p + (wide(p + 32) >> 16 & 65535) + 2, skip), "a wrong skip");
            uint32_t head = 0;
            for (uint32_t k = 0; k < 4; k++) head = head << 8 | (skip + k < size ? key[skip + k] : 0);
            check(head == slot >> 32, "a wrong head");
            used += 2 + size + tail;
            if (was) check(before(was, was_size, key, size) || (i == 0 && !before(key, size, was, was_size)), "a wrong order");
            if (high) check(before(key, size, high, high_size), "a key too high");
        }
        if (level) {
            const uint8_t *child = i ? was + was_size : p + 24;
            walk(word(child), word(child + 4), level - 1, was, was_size, i < n ? key : high,
                 i < n ? size : high_size);
            check(i == n || tail == 8, "a wrong child");
        } else if (i < n) {
            check(reached < wanted->count, "too many keys in the file");
            const Row *row = &wanted->rows[reached++];
            check(row->size == size && !memcmp(row->key, key, size), "a wrong key in the file");
            value_of(other, row->from, row->value);
            const uint8_t *value = key + size;
            if (slot & 32768) {
                check(tail == 12 && word(value) == row->value, "a wrong long size");
                uint32_t at = 0, next = word(value + 4), mark = word(value + 8);
                while (next) {
                    const uint8_t *q = page_of(next, mark, 2, 0);
                    check(at + half(q + 14) <= row->value, "a long chain");
                    memcpy(text + at, q + 28, half(q + 14));
                    at += half(q + 14), next = word(q + 16), mark = word(q + 24);
                }
                check(at == row->value, "a short chain");
                value = text;
            } else check(tail == row->value, "a wrong size");
            check(!memcmp(value, other, row->value), "a wrong value in the file");
        }
        if (i < n) was = key, was_size = size;
    }
    check(top + used + half(p + 18) == PAGE, "wrong dead bytes");
}

static void free_list(uint32_t number, uint32_t stamp, uint32_t from) {
    while (number) {
        const uint8_t *p = page_of(number, stamp, 3, 0);
        uint32_t n = half(p + 14);
        check(n <= 1000 && from < n, "a wrong free page");
        for (; from < n; from++) {
            uint32_t x = word(p + 28 + 4 * from);
            check(x >= 2 && x < pages && !seen[x], "a free page in use");
            seen[x] = 1;
            frees++;
        }
        number = word(p + 16), stamp = word(p + 24), from = 0;
    }
}

typedef struct { const uint8_t *p; uint64_t n; } View;
uint64_t s_file_right(View file, uint64_t record);
uint64_t s_times_used(View file, uint64_t record, uint64_t page);
uint64_t s_frame_once(View cells, uint64_t frame);
uint64_t s_bucket_right(View cells, View area, uint64_t bucket);
static uint64_t judged, bent, refused;

static int file_meets(uint64_t record, uint64_t samples) {
    View file = {disk, disk_end / PAGE * PAGE};
    if (!s_file_right(file, record)) return 0;
    if (samples >= pages) {
        for (uint64_t q = 2; q < pages; q++)
            if (s_times_used(file, record, q) != 1) return 0;
        return 1;
    }
    while (samples--)
        if (s_times_used(file, record, 2 + dice(pages - 2)) != 1) return 0;
    return 1;
}

static void cache_meets(void) {
    View all = {(const uint8_t *)t, cells}, room = {area, bytes};
    for (uint64_t b = 0; b <= t[T_MASK]; b++)
        check(s_bucket_right(all, room, b) != 0, "a wrong bucket");
    for (int k = 0; k < 20; k++)
        check(s_frame_once(all, 68 + dice(t[T_FRAMES])) != 0, "a frame lost or used twice");
    judged++;
}

static void whole(const Model *m) {
    struct node *f = &nodes[bound[0]];
    disk = f->now, disk_end = f->size;
    const uint8_t *best = NULL;
    for (int i = 0; i < 2; i++) {
        const uint8_t *r = disk + i * PAGE;
        if (memcmp(r, "PELTREE1", 8) || word(r + 136) != sum_of(r, 136)) continue;
        if (wide(r + 16) == t[T_TXN]) best = r;
    }
    check(best != NULL, "no right record");
    pages = wide(best + 56), frees = 0, reached = 0, wanted = m;
    check(wide(best + 64) == m->count, "a wrong number of keys");
    seen = calloc(pages, 1);
    if (word(best + 32)) walk(word(best + 32), word(best + 40), (int)wide(best + 48) - 1, NULL, 0, NULL, 0);
    check(reached == m->count, "keys are missing in the file");
    free_list(word(best + 72), word(best + 80), word(best + 88));
    free_list(word(best + 96), word(best + 104), 0);
    check(frees == wide(best + 112), "a wrong number of free pages");
    for (uint64_t i = 2; i < pages; i++) check(seen[i], "a lost page");
    if (dice(8) == 0) check(pages == 2 || file_meets((uint64_t)(best - disk) / PAGE, 5), "the file breaks a condition");
    if (t[1] && dice(8) == 0) cache_meets();
    if (t[1] && dice(4) == 0) {
        uint64_t status = btree_check(S, seen, pages / 8 + 1);
        if (status) fprintf(stderr, "check: %llu\n", (unsigned long long)status);
        check(!status, "the check finds damage");
    }
    free(seen);
}

static void trap(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    uint64_t a = REG(c, 0), b = REG(c, 1), n = REG(c, 2), at = REG(c, 3);
    const char *path = (const char *)REG(c, NAMED);
    int call = (int)REG(c, NUMBER), file = (int)a - FIRST;
    if (call == RANDOM) {
        for (uint64_t i = 0; i < b; i++) ((uint8_t *)a)[i] = (uint8_t)dice(256);
        return answer(c, 0, 0);
    }
    int quick = call == REMOVE || call == RENAME || call == SIZE || call == LOCK || call == CLOSE ||
                (call == OPEN && (REG(c, NAMED + 1) & O_CREAT));
    if (!quick && dice(40) == 0) return answer(c, 0, EINTR);
    if (call == OPEN) {
        if (!strcmp(path, "data/")) return answer(c, FOLDER, 0);
        int open = disk_open(path);
        if (REG(c, NAMED + 1) & O_CREAT) {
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
        disk_rename(path, (const char *)REG(c, NAMED ? 3 : 1));
        return answer(c, 0, 0);
    }
    if (call == CLOSE) return answer(c, 0, 0);
    if (a == FOLDER) {
        disk_sync_folder(PATH);
        return answer(c, 0, 0);
    }
    check(file >= 0 && file < used, "an unknown file");
    if (call == LOCK) return answer(c, 0, 0);
    if (call == READ_AT) {
        if (at >= nodes[file].size) return answer(c, 0, 0);
        if (n > nodes[file].size - at) n = nodes[file].size - at;
        if (n > 1 && dice(20) == 0) n = 1 + dice(n);
        disk_read(file, (uint8_t *)b, n, at);
        return answer(c, n, 0);
    }
    if (call == WRITE_AT) {
        if (n > 1 && dice(20) == 0) n = 1 + dice(n);
        if (quota && at + n > quota) {
            if (at >= quota) {
                full_disk++;
                return answer(c, 0, ENOSPC);
            }
            n = quota - at;
        }
        disk_write(file, (const uint8_t *)b, n, at);
        return answer(c, n, 0);
    }
    check(call == SYNC || call == SYNC_DATA, "an unknown call");
    if (doomed && committing) burn();
    return disk_sync(file) ? answer(c, 0, EIO) : answer(c, 0, 0);
}


static size_t make_key(uint8_t *to) {
    static uint32_t next;
    size_t n = 0;
    if (style == 0) {
        n = dice(12);
        for (size_t i = 0; i < n; i++) to[i] = (uint8_t)(dice(4) ? 'a' + dice(4) : dice(256));
    } else if (style == 1) {
        n = (size_t)sprintf((char *)to, "a long common beginning %08u", (unsigned)dice(6000));
    } else if (style == 2) {
        uint32_t x = dice(3) ? next++ : (uint32_t)dice(next + 1);
        for (; n < 8; n++) to[n] = n < 4 ? 0 : (uint8_t)(x >> (8 * (7 - n)));
    } else if (style == 3) {
        n = dice(3) ? 500 + dice(13) : dice(513);
        memset(to, (int)('a' + dice(2)), n);
        for (int k = 0; k < 3 && n; k++) to[dice(n)] = (uint8_t)dice(256);
    } else {
        uint32_t x = dice(3) ? next-- : (uint32_t)dice(5000) - 2500;
        n = (size_t)sprintf((char *)to, "%010u", x + 2000000000u);
    }
    return n;
}

static void scan(const Model *m, uint64_t *c, int back) {
    static uint8_t want[LONGEST];
    size_t i = back ? m->count : 0;
    check(btree_edge(S, c, CURSOR, (uint64_t)back) == 0, "no edge");
    for (;;) {
        uint64_t end = btree_step(S, c, CURSOR, (uint64_t)back);
        if (end == ABSENT) break;
        check(end == 0, "a failed step");
        check(back ? i > 0 : i < m->count, "too many rows");
        const Row *row = &m->rows[back ? --i : i++];
        check(c[C_KEY_SIZE] == row->size && !memcmp(area + c[C_KEY], row->key, row->size), "a wrong row");
        uint8_t *out = out_edge + LONGEST - row->value;
        check(c[C_VALUE_SIZE] == row->value && btree_value(S, c, CURSOR, out, row->value) == 0, "no value");
        value_of(want, row->from, row->value);
        check(!memcmp(out, want, row->value), "a wrong value");
    }
    check(back ? i == 0 : i == m->count, "rows are missing");
}

static uint64_t probe(const Model *m, uint64_t *c, int live) {
    static uint8_t want[LONGEST];
    uint8_t text[600];
    size_t n = make_key(text);
    if (m->count && dice(3)) {
        const Row *row = &m->rows[dice(m->count)];
        n = row->size;
        memcpy(text, row->key, n);
        if (n && dice(8) == 0) text[n - 1] ^= 1;
    }
    uint8_t *key = key_edge + 600 - n;
    memcpy(key, text, n);
    int found;
    size_t i = seat(m, key, n, &found);
    if (live) {
        size_t size = found ? m->rows[i].value : dice(100);
        if (found && size && dice(20) == 0) {
            Answer a = btree_get(S, key, n, out_edge + LONGEST - size + 1, size - 1);
            if (a.status == ENOSPC) return a.status;
            check(a.status == SMALL && a.size == size, "a value too large for the room");
        }
        Answer a = btree_get(S, key, n, out_edge + LONGEST - size, size);
        if (a.status == ENOSPC) return a.status;
        check(a.status == (found ? 0 : ABSENT), "a wrong answer");
        if (found) {
            value_of(want, m->rows[i].from, m->rows[i].value);
            check(a.size == size && !memcmp(out_edge + LONGEST - size, want, size), "a wrong value for a key");
        }
    }
    uint64_t status = btree_seek(S, c, CURSOR, key, n);
    if (status == ENOSPC) return status;
    check(status == 0 && c[C_FOUND] == (uint64_t)found, "a wrong place");
    for (int k = (int)dice(6); k; k--) {
        int back = (int)dice(2);
        uint64_t end = btree_step(S, c, CURSOR, (uint64_t)back);
        if (end == ENOSPC) return end;
        if (back ? i == 0 : i == m->count) {
            check(end == ABSENT, "a step behind the end");
            continue;
        }
        check(end == 0, "a failed step");
        const Row *row = &m->rows[back ? --i : i++];
        check(c[C_KEY_SIZE] == row->size && !memcmp(area + c[C_KEY], row->key, row->size), "a wrong neighbour");
    }
    return 0;
}

static uint32_t value_size(void) {
    if (dice(30) == 0) return (uint32_t)dice(dice(4) ? 9000 : LONGEST);
    return (uint32_t)dice(dice(4) ? 60 : 1000);
}

static uint64_t change(int drops) {
    uint8_t text[600];
    size_t n = make_key(text);
    int drop = dice(100) < (uint64_t)drops;
    if (live_rows.count && (drop || dice(4) == 0)) {
        const Row *row = &live_rows.rows[dice(4) ? dice(live_rows.count) : dice(4) % live_rows.count];
        n = row->size;
        memcpy(text, row->key, n);
    }
    uint8_t *key = key_edge + 600 - n;
    memcpy(key, text, n);
    changes++;
    if (drop) {
        uint64_t status = btree_delete(S, key, n);
        if (status && status != ABSENT) return status;
        check(status == (model_drop(&live_rows, key, n) ? 0 : ABSENT), "a wrong delete");
        return 0;
    }
    uint32_t size = value_size(), from = (uint32_t)dice(1u << 30);
    uint8_t *value = value_edge + LONGEST - size;
    value_of(value, from, size);
    uint64_t status = btree_put(S, key, n, value, size);
    if (!status) model_put(&live_rows, key, n, from, size);
    return status;
}

static int open_store(void) {
    cells = 512 + 7 * (130 + dice(100));
    memset(t, (int)dice(256), cells * 8);
    memset(area, (int)dice(256), bytes);
    uint64_t status = btree_open(S, NAME, 11, EDITS);
    if (status == EIO) return 0;
    check(!status, "the store does not open");
    fell += t[T_FELL];
    if (committing && live_rows.count == t[T_KEYS]) {
        memset(cursor, 0, CURSOR * 8);
        static uint8_t want[LONGEST], got[LONGEST];
        size_t i = 0;
        check(btree_edge(S, cursor, CURSOR, 0) == 0, "no edge");
        for (; btree_step(S, cursor, CURSOR, 0) == 0; i++) {
            const Row *row = &live_rows.rows[i];
            if (row->size != cursor[C_KEY_SIZE] || row->value != cursor[C_VALUE_SIZE]) break;
            if (memcmp(row->key, area + cursor[C_KEY], row->size)) break;
            value_of(want, row->from, row->value);
            check(btree_value(S, cursor, CURSOR, got, row->value) == 0, "no value");
            if (memcmp(want, got, row->value)) break;
        }
        if (i == live_rows.count) copy_model(&safe_rows, &live_rows);
    }
    committing = 0;
    copy_model(&live_rows, &safe_rows);
    whole(&safe_rows);
    return 1;
}

static void work(int rounds, int most, int drops) {
    if (!open_store()) return;
    memset(cursor, 0, CURSOR * 8);
    memset(reader, 0, CURSOR * 8);
    int kept = 0;
    for (int r = 0; r < rounds; r++) {
        if (!kept && dice(4) == 0) {
            check(btree_keep(t, cells, reader, CURSOR) == 0, "no reader");
            copy_model(&old_rows, &safe_rows);
            kept = 1;
        }
        int n = 1 + (int)dice(dice(3) ? 6 : (uint64_t)most);
        uint64_t status = 0;
        for (int k = 0; k < n && !status; k++) {
            status = change(drops);
            if (!status && dice(5) == 0) status = probe(&live_rows, cursor, 1);
            if (!status && kept && dice(10) == 0) status = probe(&old_rows, reader, 0);
        }
        if (status) {
            if (status != ENOSPC) fprintf(stderr, "status %llu\n", (unsigned long long)status);
            check(status == ENOSPC, "a failed change");
            check(btree_undo(S) == 0, "no way back");
            copy_model(&live_rows, &safe_rows);
            undone++;
            quota = 0;
            whole(&safe_rows);
        } else if (dice(12) == 0) {
            check(btree_undo(S) == 0, "no way back");
            copy_model(&live_rows, &safe_rows);
            undone++;
        } else {
            uint64_t spilled = t[T_SPILLED];
            committing = 1;
            status = btree_commit(S);
            if (status == ENOSPC) {
                copy_model(&live_rows, &safe_rows);
                undone++;
                quota = 0;
            } else if (status) {
                check(status == EIO, "a failed commit");
                check(btree_put(S, area, 0, area, 0) == BROKEN, "a broken store goes on");
                return;
            } else copy_model(&safe_rows, &live_rows), commits++, spills += spilled;
            committing = 0;
            whole(&safe_rows);
        }
        if (kept && dice(3) == 0) {
            scan(&old_rows, reader, (int)dice(2));
            check(btree_leave(t, cells, reader, CURSOR) == 0, "no leave");
            kept = 0;
        }
        if (dice(6) == 0) scan(&live_rows, cursor, (int)dice(2));
        if (dice(15) == 0) quota = nodes[bound[0]].size + dice(20) * 4096;
    }
    quota = 0;
    if (dice(2)) {
        uint64_t status = btree_close(S);
        check(status == 0 || status == EIO, "no close");
        if (status) return;
        whole(&safe_rows);
    }
}

static void fresh(uint64_t start) {
    seed = start;
    used = 0;
    style = (int)dice(5);
    safe_rows.count = live_rows.count = 0;
    committing = 0;
    quota = 0;
    for (int i = 0; i < NAMES; i++) {
        bound[i] = safe[i] = -1;
        choices[i] = 0;
    }
}

static void run(uint64_t start, int lives, int most) {
    volatile int life = 0;
    fresh(start);
    while (life++ < lives) {
        fuse = failing = 0;
        if (dice(5)) {
            if (dice(5)) fuse = 1 + (long)dice(dice(2) ? 30 : 400);
            else failing = 1 + (long)dice(20);
        }
        volatile uint64_t was = faults;
        int drops = (int)(dice(3) ? 25 + dice(20) : 80);
        int how = setjmp(crash);
        if (!how) work(1 + (int)dice(25), most, drops);
        fuse = failing = 0;
        if (!how && faults == was) continue;
        if (dice(3)) {
            power();
            crashes++;
        } else kills++;
    }
}

static void burst(void) {
    if (!open_store()) return;
    for (int k = 0; k < 1500; k++) check(change(10) == 0, "a failed change");
    committing = 1;
    check(btree_commit(S) == 0, "a failed commit");
    copy_model(&safe_rows, &live_rows);
    committing = 0;
    commits++, spills += t[T_SPILLED];
}

static long lone(uint64_t start, long stop, int large) {
    fresh(start);
    failing = steps = 0;
    fuse = stop;
    int how = setjmp(crash);
    if (!how) {
        if (large) burst();
        else work(12, start % 3 ? 40 : 500, 30);
    }
    long total = steps;
    fuse = 0;
    if (!stop) return total;
    seed = start + (uint64_t)stop * 0x9e3779b97f4a7c15u + ++crashes;
    if (dice(4)) power();
    else kills++;
    if (setjmp(crash)) check(0, "unexpected crash");
    work(3, 40, 30);
    return total;
}

static void again(uint64_t start, int rounds) {
    volatile int round = 0;
    fresh(start);
    style = 1;
    fuse = failing = 0;
    if (setjmp(crash)) check(0, "unexpected crash");
    work(8, 60, 10);
    while (round++ < rounds) {
        fuse = 0;
        if (!setjmp(crash)) {
            if (!open_store()) return;
            doomed = dice(6) != 0;
            for (int k = 0; k < 3; k++) check(change(10) == 0, "a failed change");
            committing = 1;
            check(btree_commit(S) == 0, "a failed commit");
            copy_model(&safe_rows, &live_rows);
            committing = 0;
            commits++;
        }
        doomed = 0;
        crashes++;
        power();
    }
}

static void stir(void) {
    uint8_t text[600];
    size_t n = make_key(text);
    if (dice(3)) {
        const Row *row = &safe_rows.rows[dice(safe_rows.count)];
        n = row->size;
        memcpy(text, row->key, n);
    }
    uint8_t *key = key_edge + 600 - n;
    memcpy(key, text, n);
    uint32_t size = value_size();
    uint64_t status = 0;
    if (dice(3) == 0) status = btree_get(S, key, n, out_edge, LONGEST).status == DAMAGED;
    else if (dice(3) == 0) status = btree_seek(S, cursor, CURSOR, key, n) || btree_step(S, cursor, CURSOR, dice(2)) > ABSENT;
    else if (dice(2)) status = btree_delete(S, key, n) != 0;
    else status = btree_put(S, key, n, value_edge + LONGEST - size, size);
    if (dice(9) == 0) status = btree_commit(S);
    if (status) btree_undo(S);
}

static void bend(uint64_t start, int rounds, int most) {
    fresh(start);
    fuse = failing = 0;
    if (setjmp(crash)) check(0, "unexpected crash");
    do work(6, 100, 40);
    while (safe_rows.count < 30);
    if (!open_store() || btree_close(S)) check(0, "no close");
    struct node *f = &nodes[bound[0]];
    settle(f);
    uint8_t *copy = malloc(f->size);
    uint64_t size = f->size;
    memcpy(copy, f->now, size);
    for (int r = 0; r < rounds; r++) {
        memcpy(f->now, copy, size);
        uint8_t *p;
        uint32_t at;
        int left = most > 1 ? 1 + (int)dice((uint64_t)most) : 1;
    again:
        p = f->now + (2 + dice(size / PAGE - 2)) * PAGE;
        uint32_t n = half(p + 14);
        at = 12 + (uint32_t)dice(24);
        if (dice(3) && p[12] == 1 && n) at = 32 + (uint32_t)dice(8 * n);
        else if (dice(2) && p[12] == 1) at = half(p + 16) + (uint32_t)dice(4096 - half(p + 16) % 4096);
        else if (dice(2) && p[12] == 3 && n) at = 28 + (uint32_t)dice(4 * n);
        at %= PAGE;
        if (dice(2)) p[at] ^= (uint8_t)(1 << dice(8));
        else p[at] = (uint8_t)(p[at] + (dice(2) ? 1 : 255));
        p[22] = 0;
        uint32_t sum = sum_of(p + 4, PAGE - 4);
        memcpy(p, &sum, 4);
        if (--left) goto again;
        cells = 512 + 7 * 200;
        check(btree_open(S, NAME, 11, READS) == 0, "the store does not open");
        uint8_t *marks = calloc(t[T_PAGES], 1);
        int sound = btree_check(S, marks, t[T_PAGES]) == 0;
        free(marks);
        disk = f->now, disk_end = f->size, pages = t[T_PAGES];
        int meets = file_meets(t[T_RECORD], pages);
        if (meets != sound) fprintf(stderr, "page %llu, byte %u, check %d, conditions %d\n",
                                    (unsigned long long)(p - f->now) / PAGE, at, sound, meets);
        check(meets == sound, "the check and the conditions disagree");
        bent++, refused += !meets;
        btree_close(S);
        if (btree_open(S, NAME, 11, EDITS)) continue;
        for (int k = 0; k < 60; k++) {
            stir();
        }
        btree_close(S);
    }
    free(copy);
}

static void harm(uint64_t start, int rounds) {
    fresh(start);
    fuse = failing = 0;
    if (setjmp(crash)) check(0, "unexpected crash");
    work(20, 200, 30);
    open_store();
    if (dice(2)) btree_close(S);
    struct node *f = &nodes[bound[0]];
    settle(f);
    uint8_t *copy = malloc(f->size);
    uint64_t size = f->size;
    memcpy(copy, f->now, size);
    static uint8_t want[LONGEST], out[LONGEST];
    for (int r = 0; r < rounds; r++) {
        memcpy(f->now, copy, size);
        f->size = size;
        for (int k = 1 + (int)dice(3); k; k--) {
            uint64_t page = dice(8) ? dice(size / PAGE) : dice(2);
            if (dice(4)) f->now[page * PAGE + dice(dice(2) ? PAGE : 60)] ^= (uint8_t)(1 + dice(255));
            else if (dice(2)) memcpy(f->now + page * PAGE, copy + dice(size / PAGE) * PAGE, PAGE);
            else f->size = dice(size + 1);
        }
        uint64_t mode = dice(2) ? READS : EDITS;
        cells = 512 + 7 * 150;
        uint64_t status = btree_open(S, NAME, 11, mode);
        if (status) {
            damaged_seen++;
            continue;
        }
        if (t[T_FELL]) continue;
        uint8_t *marks = calloc(t[T_PAGES], 1);
        int sound = btree_check(S, marks, t[T_PAGES]) == 0;
        free(marks);
        for (int k = 0; k < 40 && safe_rows.count; k++) {
            const Row *row = &safe_rows.rows[dice(safe_rows.count)];
            Answer a = btree_get(S, row->key, row->size, out, LONGEST);
            if (a.status && a.status != DAMAGED) fprintf(stderr, "status %llu\n", (unsigned long long)a.status);
            check(a.status == 0 || a.status == DAMAGED, "a silent loss");
            if (a.status) {
                check(!sound, "damage that the check missed");
                damaged_seen++;
                continue;
            }
            value_of(want, row->from, row->value);
            check(a.size == row->value && !memcmp(out, want, a.size), "a silent wrong value");
            right_seen++;
        }
        memset(cursor, 0, CURSOR * 8);
        size_t i = 0;
        uint64_t end = btree_edge(S, cursor, CURSOR, 0);
        while (!end && !(end = btree_step(S, cursor, CURSOR, 0))) {
            const Row *row = &safe_rows.rows[i++];
            check(i <= safe_rows.count && row->size == cursor[C_KEY_SIZE] &&
                      !memcmp(row->key, area + cursor[C_KEY], row->size), "a silent wrong row");
        }
        check((end == DAMAGED && !sound) || (end == ABSENT && i == safe_rows.count), "a silent short scan");
        if (mode == EDITS)
            for (int k = 0; k < 30; k++) {
                status = change(50);
                if (status) {
                    check(status == DAMAGED || status == BROKEN, "a wrong error");
                    check(btree_undo(S) == 0, "no way back");
                    copy_model(&live_rows, &safe_rows);
                }
            }
        copy_model(&live_rows, &safe_rows);
    }
    free(copy);
}

int main(int argc, char **argv) {
    int seeds = argc > 1 ? atoi(argv[1]) : 60, from = argc > 2 ? atoi(argv[2]) : 1;
    int only = argc > 3 ? atoi(argv[3]) : 0;
    bytes = (68 + 230) * PAGE;
    t = (uint64_t *)edge((512 + 7 * 230) * 8);
    area = edge(bytes);
    cursor = (uint64_t *)edge(CURSOR * 8);
    reader = (uint64_t *)edge(CURSOR * 8);
    key_edge = edge(600);
    out_edge = edge(LONGEST);
    value_edge = edge(LONGEST);
    safe_rows.rows = malloc(MOST_KEYS * sizeof(Row));
    live_rows.rows = malloc(MOST_KEYS * sizeof(Row));
    old_rows.rows = malloc(MOST_KEYS * sizeof(Row));
    listen(trap);
    for (int s = from; s < from + seeds; s++) {
        uint64_t start = (uint64_t)s * 0x9e3779b97f4a7c15u;
        if (argc > 2) fprintf(stderr, "seed %d\n", s);
        if (only == 0 || only == 1) run(start, 12, s % 4 ? 100 : 700);
        if (only == 0 || only == 2) harm(start, 40);
        if (only == 0 || only == 4) bend(start, only == 4 ? 300 : 30, 1);
        if (only == 5) bend(start, 300, 6);
        if (only == 3 || (only == 0 && s % 20 == 1)) {
            long total = lone(start, 0, 0);
            for (long k = 1; k <= total + 1; k++) lone(start, k, 0);
            again(start, 300);
            total = lone(start, 0, 1);
            for (long k = 0; k < 40; k++) lone(start, total + 1 - k % 8, 1);
        }
    }
    printf("%llu changes, %llu commits, %llu large, %llu undone, %llu power losses, %llu kills, "
           "%llu failed syncs, %llu full, %llu fell back, %llu damage reports, %llu right answers, %llu caches judged, %llu pages bent, %llu refused\n",
           (unsigned long long)changes, (unsigned long long)commits, (unsigned long long)spills,
           (unsigned long long)undone, (unsigned long long)crashes, (unsigned long long)kills,
           (unsigned long long)faults, (unsigned long long)full_disk, (unsigned long long)fell,
           (unsigned long long)damaged_seen, (unsigned long long)right_seen, (unsigned long long)judged,
           (unsigned long long)bent, (unsigned long long)refused);
    return 0;
}
