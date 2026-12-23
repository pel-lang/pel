#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DISK_TEST
#define LOG_PIECE ((uint64_t)2048)
#define LOG_CHUNK ((uint64_t)512)

enum { FILES = 64, OPS = 4096, NAMES = 2, MOST = 1 << 18 };

struct op {
  uint8_t *data;
  uint64_t at, size;
  int cut;
};

struct node {
  uint8_t *now, *kept;
  uint64_t size, held;
  struct op ops[OPS];
  int count;
};

static struct node nodes[FILES];
static int used, bound[NAMES], safe[NAMES], maybe[NAMES][OPS], choices[NAMES];
static uint64_t seed, clock_now;
static long fuse, steps, failing;
static jmp_buf crash, child;
static int in_child, child_state, child_delay;
static uint64_t crashes, kills, faults, recovered, extra;

static void check(int good, const char *what) {
  if (good) return;
  fprintf(stderr, "%s\n", what);
  exit(1);
}

static uint64_t dice(uint64_t n) {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return (seed >> 11) % n;
}

static int name_of(const char *path) { return strstr(path, ".next") != NULL; }

static void burn(void) {
  if (in_child && dice(40) == 0) longjmp(child, 2);
  longjmp(crash, 1);
}

static int spent(void) {
  steps++;
  return fuse > 0 && --fuse == 0;
}

static void put_op(struct node *f, const uint8_t *data, uint64_t size,
                   uint64_t at, int cut) {
  check(f->count < OPS, "too many operations");
  struct op *o = &f->ops[f->count++];
  *o = (struct op){NULL, at, size, cut};
  if (cut) {
    f->size = size;
    return;
  }
  o->data = malloc(size + 1);
  memcpy(o->data, data, size);
  check(at + size <= MOST, "file too large");
  if (at > f->size) memset(f->now + f->size, 0, at - f->size);
  memcpy(f->now + at, data, size);
  if (at + size > f->size) f->size = at + size;
}

static void forget(struct node *f) {
  for (int i = 0; i < f->count; i++) free(f->ops[i].data);
  f->count = 0;
}

static void settle(struct node *f) {
  for (int i = 0; i < f->count; i++) {
    struct op *o = &f->ops[i];
    if (o->cut) {
      f->held = o->size;
      continue;
    }
    if (o->at > f->held) memset(f->kept + f->held, 0, o->at - f->held);
    memcpy(f->kept + o->at, o->data, o->size);
    if (o->at + o->size > f->held) f->held = o->at + o->size;
  }
  forget(f);
}

static void wreck(struct node *f) {
  uint64_t least = f->held, most = f->held, size = f->held;
  int mood = (int)dice(5);
  for (int i = 0; i < f->count; i++) {
    struct op *o = &f->ops[i];
    size = o->cut ? o->size : (o->at + o->size > size ? o->at + o->size : size);
    if (size < least) least = size;
    if (size > most) most = size;
  }
  if (most > f->held) {
    if (mood == 0) memset(f->kept + f->held, 0, most - f->held);
    else if (mood == 1)
      memcpy(f->kept + f->held, nodes[dice((uint64_t)used)].now + f->held,
             most - f->held);
    else
      for (uint64_t i = f->held; i < most; i++) f->kept[i] = (uint8_t)dice(256);
  }
  for (int i = 0; i < f->count; i++) {
    struct op *o = &f->ops[i];
    if (o->cut) {
      if (o->size < f->held && dice(2)) memset(f->kept + o->size, 0, f->held - o->size);
      continue;
    }
    uint64_t grain = (uint64_t[]){1, 8, 64, 512, 1 << 20}[dice(5)];
    uint64_t odds = 1 + dice(9);
    for (uint64_t at = 0; at < o->size; at += grain) {
      uint64_t n = o->size - at < grain ? o->size - at : grain;
      if (mood == 4 || dice(10) < odds) memcpy(f->kept + o->at + at, o->data + at, n);
    }
  }
  uint64_t end = dice(3) == 0 ? most : least + dice(most - least + 1);
  f->held = f->count ? end : f->held;
  forget(f);
}

static void power(void) {
  for (int i = 0; i < used; i++) {
    struct node *f = &nodes[i];
    wreck(f);
    memcpy(f->now, f->kept, f->held);
    f->size = f->held;
  }
  for (int i = 0; i < NAMES; i++) {
    if (choices[i]) {
      int pick = (int)dice((uint64_t)choices[i] + 1);
      if (pick) safe[i] = maybe[i][pick - 1];
    }
    choices[i] = 0;
    bound[i] = safe[i];
  }
}

static void bind_name(int name, int node) {
  bound[name] = node;
  check(choices[name] < OPS, "too many names");
  maybe[name][choices[name]++] = node;
}

static int disk_sync(int fd) {
  if (failing > 0 && --failing == 0) {
    struct node *f = &nodes[fd];
    uint8_t *now = malloc(f->size + 1);
    uint64_t size = f->size;
    memcpy(now, f->now, size);
    wreck(f);
    memcpy(f->now, now, size);
    f->size = size;
    free(now);
    faults++;
    return -1;
  }
  int last = spent();
  if (!last || dice(2)) settle(&nodes[fd]);
  if (last) burn();
  return 0;
}

static inline int disk_commit(int fd) { return disk_sync(fd); }

static int disk_open(const char *path) {
  int f = bound[name_of(path)];
  return f < 0 ? -2 : f;
}

static int disk_create(const char *path) {
  int last = spent();
  if (last && dice(2)) burn();
  check(used < FILES, "too many files");
  struct node *f = &nodes[used];
  if (!f->now) {
    f->now = malloc(MOST);
    f->kept = malloc(MOST);
  }
  forget(f);
  f->size = f->held = 0;
  bind_name(name_of(path), used);
  if (last) {
    used++;
    burn();
  }
  return used++;
}

static int disk_lock(int fd) {
  (void)fd;
  return 0;
}

static int disk_write(int fd, const uint8_t *data, uint64_t size, uint64_t at) {
  int last = spent();
  if (last) size = dice(size + 1);
  if (size) put_op(&nodes[fd], data, size, at, 0);
  if (last) burn();
  return 0;
}

static int disk_read(int fd, uint8_t *data, uint64_t size, uint64_t at) {
  if (at + size > nodes[fd].size) return -1;
  memcpy(data, nodes[fd].now + at, size);
  return 0;
}

static int64_t disk_size(int fd) { return (int64_t)nodes[fd].size; }

static inline int disk_cut(int fd, uint64_t size) {
  int last = spent();
  if (!last || dice(2)) put_op(&nodes[fd], NULL, size, 0, 1);
  if (last) burn();
  return 0;
}

static int disk_rename(const char *from, const char *to) {
  int last = spent();
  if (!last || dice(2)) {
    bind_name(name_of(to), bound[name_of(from)]);
    bind_name(name_of(from), -1);
  }
  if (last) burn();
  return 0;
}

static int disk_sync_folder(const char *path) {
  (void)path;
  int last = spent();
  if (!last || dice(2))
    for (int i = 0; i < NAMES; i++) {
      safe[i] = bound[i];
      choices[i] = 0;
    }
  if (last) burn();
  return 0;
}

static void disk_close(int fd) { (void)fd; }
static void disk_child(int fd) { (void)fd; }
static int disk_orphan(void) { return 0; }

static void *disk_map(uint64_t size) { return calloc(1, size); }
static void *disk_room(uint64_t size) { return calloc(1, size); }
static void disk_free(void *p, uint64_t size) {
  (void)size;
  free(p);
}

#define disk_fork() ((child_state = setjmp(child)) ? 7 : (in_child = 1, 0))

static void disk_leave(int good) { longjmp(child, good ? 1 : 2); }

static int disk_wait(int pid) {
  (void)pid;
  if (child_delay-- > 0) return 0;
  return child_state == 1 ? 1 : -1;
}

static void disk_fail(const char *what) {
  if (faults && !strcmp(what, "sync")) longjmp(crash, 2);
  fprintf(stderr, "log: %s\n", what);
  exit(1);
}

#include "../examples/durable.h"

struct answer {
  uint64_t size, used;
};

struct answer cache_serve(uint64_t *, uint64_t, uint8_t *, uint64_t,
                          const uint8_t *, uint64_t, uint8_t *, uint64_t);
uint64_t cache_sweep(uint64_t *, uint64_t, uint8_t *, uint64_t, uint64_t);
uint64_t cache_open(uint64_t *, uint64_t, uint64_t, uint64_t);
uint64_t log_survives(const uint8_t *, uint64_t, const uint8_t *, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t);

enum { KEYS = 240, SLOTS = 1056 + 1024, BYTES = 1 << 18, ROOM = 1 << 15 };
enum { PAST = 4096, NOW = 0, EVICT = 12, MOST_WORD = 16, EVICTED = 18, LOST = 26 };

struct entry {
  uint64_t deadline;
  uint32_t here, sum;
};

struct state {
  struct entry keys[KEYS];
};

static uint64_t table[SLOTS];
static uint8_t memory[BYTES + ROOM], dumped[BYTES * 2], replies[1 << 16];
static struct state past[PAST];
static int issued, acked;
static uint8_t synced[MOST];
static uint64_t synced_size, synced_frames, space, floor_time, evicted, expired;
static struct log_store store = {table, memory, SLOTS, BYTES, ROOM};
static struct durable disk;

static int reset(struct log_store *s, int grow) {
  if (grow) s->bytes *= 2;
  else s->bytes = space;
  if (s->bytes > BYTES) return 0;
  cache_open(s->table, s->slots, 99, s->bytes);
  return 1;
}

static uint32_t hash(const uint8_t *data, uint64_t size) {
  uint32_t h = 2166136261u ^ (uint32_t)size;
  for (uint64_t i = 0; i < size; i++) h = (h ^ data[i]) * 16777619u;
  return h;
}

static uint32_t key_text(int k, uint8_t *key) {
  uint32_t n = k ? 1 + (uint32_t)k * 5 % 19 : 0;
  for (uint32_t i = 0; i < n; i++) key[i] = (uint8_t)(k + (int)i * 11);
  return n;
}

static void observe(struct state *s) {
  memset(s, 0, sizeof *s);
  memset(dumped, 0, 8);
  check(!log_dump(table, SLOTS, memory, store.bytes, dumped, sizeof dumped, 0), "dump");
  uint64_t n, at = 24;
  memcpy(&n, dumped, 8);
  while (at < 24 + n) {
    uint32_t size[2];
    uint64_t deadline;
    memcpy(size, dumped + at + 1, 8);
    memcpy(&deadline, dumped + at + 9, 8);
    const uint8_t *text = dumped + at + 17;
    int k = size[0] ? text[0] : 0;
    uint8_t key[32];
    check(k < KEYS && key_text(k, key) == size[0] && !memcmp(key, text, size[0]),
          "unknown key");
    check(!s->keys[k].here, "key stored twice");
    s->keys[k] = (struct entry){deadline, 1, hash(text + size[0], size[1])};
    at += 17 + size[0] + size[1];
  }
}

static uint8_t request[1 << 16];
static uint64_t length;

static void start(int words) {
  length = (uint64_t)sprintf((char *)request, "*%d\r\n", words);
}

static void add(const void *data, uint64_t size) {
  length += (uint64_t)sprintf((char *)request + length, "$%d\r\n", (int)size);
  memcpy(request + length, data, size);
  memcpy(request + length + size, "\r\n", 2);
  length += size + 2;
}

static void word(const char *s) { add(s, strlen(s)); }

static void number(uint64_t n) {
  char s[24];
  sprintf(s, "%llu", (unsigned long long)n);
  word(s);
}

static void key(void) {
  uint8_t s[32];
  add(s, key_text((int)dice(KEYS), s));
}

static void text(void) {
  static uint8_t s[1000];
  uint64_t n = dice(dice(3) ? 40 : space / 64 - 60);
  uint8_t c = (uint8_t)dice(256);
  for (uint64_t i = 0; i < n; i++) s[i] = (uint8_t)(c + i * i);
  add(s, n);
}

static void command(void) {
  static const char *one[] = {"GET", "INCR", "DECR", "GETDEL", "PERSIST", "TTL", "STRLEN", "EXISTS"};
  static const char *two[] = {"SETNX", "GETSET", "APPEND"};
  static const char *late[] = {"PEXPIRE", "PSETEX"};
  int pick = (int)dice(20);
  if (pick < 5 || (table[EVICT] && dice(8))) start(3), word("SET"), key(), text();
  else if (pick < 7) start(5), word("SET"), key(), text(), word("PX"), number(1 + dice(400));
  else if (pick == 7) start(5), word("SET"), key(), number(dice(99)), word("PXAT"), number(dice(2) ? 1 : clock_now + dice(300));
  else if (pick == 8) start(4), word("SET"), key(), text(), word(dice(2) ? "KEEPTTL" : "XX");
  else if (pick < 12) start(2), word(one[dice(8)]), key();
  else if (pick < 14) start(3), word(two[dice(3)]), key(), text();
  else if (pick == 14) start(3), word("INCRBY"), key(), number(dice(50));
  else if (pick == 15) start(4), word("DEL"), key(), key(), key();
  else if (pick == 16) start(7), word("MSET"), key(), text(), key(), text(), key(), text();
  else if (pick == 17) start(5), word("MGET"), key(), key(), key(), key();
  else if (pick == 18) {
    int which = (int)dice(2);
    start(3 + which), word(late[which]), key(), number(1 + dice(400));
    if (which) text();
  } else if (dice(20)) start(3), word("EXPIREAT"), key(), number(dice(2) ? 0 : clock_now / 1000 + dice(3));
  else start(1), word("FLUSHALL");
  struct answer a = cache_serve(table, SLOTS, memory, store.bytes + ROOM, request,
                                length, replies, sizeof replies);
  check(a.used == length && a.size, "a command was not served");
  check(!table[LOST], "a change does not fit");
}

static void remember(void) {
  synced_size = disk.at.end;
  synced_frames = disk.at.seq;
  memcpy(synced, nodes[disk.fd].now, synced_size);
}

static void compare(void) {
  int f = bound[0];
  uint64_t seed_of[2];
  if (!synced_size || f < 0 || memcmp(nodes[f].now, synced, 16)) return;
  memcpy(seed_of, synced + 8, 8);
  uint8_t head[32];
  uint64_t prev = log_open(head, sizeof head, seed_of[0], 0);
  check(nodes[f].size >= synced_size, "the synced log is shorter");
  check(log_survives(synced, synced_size, nodes[f].now, nodes[f].size, 32, 0,
                     prev, synced_frames) == 1, "a synced byte changed");
}

static void work(int batches) {
  for (int b = 0; b < batches; b++) {
    clock_now += dice(30);
    if (table[NOW] < clock_now) table[NOW] = clock_now;
    if (dice(6) == 0) {
      expired += cache_sweep(table, SLOTS, memory, store.bytes + ROOM, dice(60));
      observe(&past[issued + 1]);
      issued++;
    }
    for (int n = (int)dice(6); n >= 0; n--) {
      check(issued + 2 < PAST, "too many commands");
      command();
      observe(&past[++issued]);
    }
    uint64_t waiting = durable_waiting(&disk);
    durable_commit(&disk, table[NOW]);
    acked = issued;
    if (waiting) floor_time = table[NOW];
    remember();
    if (dice(12) == 0) {
      child_delay = (int)dice(12);
      durable_rewrite(&disk, &store, table[NOW]);
      in_child = 0;
    }
    if (durable_step(&disk) == 1) remember();
  }
  evicted += table[EVICTED];
}

static void restart(void) {
  struct state s;
  compare();
  synced_size = 0;
  for (int i = 0; i < 2; i++) {
    free(disk.spare);
    free(disk.made);
    disk.spare = NULL;
    disk.made = NULL;
    durable_open(&disk, "log", &store, reset);
  }
  observe(&s);
  int p = issued;
  while (p >= acked && memcmp(&past[p], &s, sizeof s)) p--;
  check(p >= acked, "the recovered state is not an allowed prefix");
  check(table[NOW] >= floor_time, "the time went back");
  recovered++;
  extra += (uint64_t)(p - acked);
  past[0] = s;
  issued = acked = 0;
  table[EVICT] = seed & 1;
  table[MOST_WORD] = 1 << 15;
  if (dice(3) == 0 && clock_now > 500) clock_now -= dice(500);
}

static void fresh(uint64_t start) {
  seed = start;
  used = 0;
  clock_now = 1000;
  floor_time = 0;
  space = dice(3) ? 1 << 14 : 1 << 16;
  issued = acked = 0;
  synced_size = 0;
  memset(past, 0, sizeof past[0]);
  for (int i = 0; i < NAMES; i++) {
    bound[i] = safe[i] = -1;
    choices[i] = 0;
  }
}

static void run(uint64_t start, long first, int batches, int rounds) {
  volatile int round = 0;
  volatile long next = first;
  fresh(start);
  for (;;) {
    int how = setjmp(crash);
    if (how) {
      in_child = 0;
      fuse = failing = 0;
      if (how == 1 && dice(3)) {
        power();
        crashes++;
      } else {
        kills++;
      }
      if (++round >= rounds) {
        restart();
        return;
      }
      next = 1 + (long)dice(60);
    }
    fuse = next;
    if (round && dice(6) == 0) {
      fuse = 0;
      failing = 1 + (long)dice(20);
    }
    restart();
    work(batches);
    if (fuse) {
      steps = 0;
      fuse = 0;
    }
    if (++round >= rounds) return;
    power();
    crashes++;
    next = 1 + (long)dice(60);
  }
}

static long measure(uint64_t start) {
  fresh(start);
  fuse = failing = 0;
  steps = 0;
  if (setjmp(crash)) check(0, "unexpected crash");
  restart();
  work(40);
  return steps;
}

int main(int argc, char **argv) {
  int seeds = argc > 1 ? atoi(argv[1]) : 40;
  uint64_t points = 0;
  for (int s = 1; s <= seeds; s++) {
    uint64_t start = (uint64_t)s * 0x9e3779b97f4a7c15u;
    long total = measure(start);
    for (long k = 1; k <= total; k++) run(start, k, 40, 4);
    points += (uint64_t)total;
  }
  printf("%llu crash points, %llu power losses, %llu kills, %llu failed syncs, "
         "%llu recoveries, %llu commands kept beyond the last reply, "
         "%llu keys evicted, %llu swept\n",
         (unsigned long long)points, (unsigned long long)crashes,
         (unsigned long long)kills, (unsigned long long)faults,
         (unsigned long long)recovered, (unsigned long long)extra,
         (unsigned long long)evicted, (unsigned long long)expired);
  return 0;
}
