#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct answer {
  uint64_t size, used;
};
struct pair {
  uint64_t next, at;
};

extern struct answer cache_serve(uint64_t *, uint64_t, uint8_t *, uint64_t,
                                 const uint8_t *, uint64_t, uint8_t *,
                                 uint64_t);
extern uint64_t cache_open(uint64_t *, uint64_t, uint64_t, uint64_t);
extern uint64_t cache_sweep(uint64_t *, uint64_t, uint8_t *, uint64_t,
                            uint64_t);
extern struct pair cache_next(uint64_t *, uint64_t, uint8_t *, uint64_t,
                              uint64_t);

enum { NOW, BASE, HEAD, TAIL, EDGE, COUNT, HALF, KEYS, LIVE, CHANGES, TIMED };
enum { EVICT = 12, NEED = 14, ROOM = 15, MOST = 16, EXPIRED, EVICTED, CAP = 25 };
enum { NAMES = 6000, LONGEST = 900, REQUEST = 1 << 16, REPLY = 1 << 16 };

struct entry {
  uint64_t deadline;
  uint32_t size;
  uint8_t here, value[LONGEST];
};

static struct entry *model;
static uint64_t *table, slots, bytes, now, state;
static uint8_t *memory, *input, *output;
static uint64_t full, wraps, gone, dropped;

#define check(good)                                          \
  do {                                                       \
    if (!(good)) {                                           \
      fprintf(stderr, "line %d: %s\n", __LINE__, #good);     \
      abort();                                               \
    }                                                        \
  } while (0)

static uint32_t roll(uint32_t n) {
  state = state * 6364136223846793005u + 1442695040888963407u;
  return (uint32_t)((state >> 33) % n);
}

static uint8_t *guarded(uint64_t n) {
  uint64_t page = (uint64_t)getpagesize(), size = (n + page - 1) / page * page;
  uint8_t *p = mmap(NULL, size + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
  check(p != MAP_FAILED);
  check(!mprotect(p + page, size, PROT_READ | PROT_WRITE));
  return p + page + size - n;
}

static uint32_t name(uint32_t k, uint8_t *out) {
  uint32_t n = (uint32_t)sprintf((char *)out, "k%u", k);
  while (n < 3 + k % 23) out[n++] = (uint8_t)('a' + k % 26);
  return n;
}

static uint8_t text[REQUEST];
static uint32_t length;

static void start(int n) { length = (uint32_t)sprintf((char *)text, "*%d\r\n", n); }

static void add(const void *data, uint32_t n) {
  length += (uint32_t)sprintf((char *)text + length, "$%u\r\n", n);
  memcpy(text + length, data, n);
  memcpy(text + length + n, "\r\n", 2);
  length += n + 2;
}

static void word(const char *s) { add(s, (uint32_t)strlen(s)); }

static void key(uint32_t k) {
  uint8_t s[64];
  add(s, name(k, s));
}

static struct answer give(uint32_t n, uint64_t room) {
  uint8_t *s = input + REQUEST - n, *d = output + REPLY - room;
  memcpy(s, text, n);
  table[NOW] = now;
  struct answer a = cache_serve(table, slots, memory, bytes, s, n, d, room);
  check(!memcmp(s, text, n));
  check(a.size <= room && a.used <= n);
  if (a.size) memmove(output, d, a.size);
  return a;
}

static uint64_t ask(void) {
  if (!roll(8)) {
    uint64_t before = table[CHANGES], keys = table[KEYS];
    struct answer a = give(1 + roll(length - 1), REPLY);
    check(!a.size && !a.used && table[NEED] && !table[ROOM]);
    check(table[NEED] <= length && table[CHANGES] == before && table[KEYS] == keys);
  }
  if (!roll(8)) {
    struct answer a = give(length, 1024 + roll(200));
    if (a.used) return a.size;
    check(!a.size && table[ROOM] > 1024 && !table[NEED]);
  }
  struct answer a = give(length, REPLY);
  check(a.used == length && a.size);
  return a.size;
}

static int says(uint64_t n, const char *s) {
  return n == strlen(s) && !memcmp(output, s, n);
}

static int alive(uint32_t k) {
  struct entry *e = &model[k];
  if (e->here && e->deadline && e->deadline <= now) e->here = 0;
  return e->here;
}

static uint64_t shown(uint64_t at, uint32_t k) {
  char head[32];
  struct entry *e = &model[k];
  if (table[EVICT] && !memcmp(output + at, "$-1\r\n", 5)) {
    if (alive(k)) gone++;
    e->here = 0;
  }
  if (!alive(k)) {
    check(!memcmp(output + at, "$-1\r\n", 5));
    return at + 5;
  }
  uint32_t n = (uint32_t)sprintf(head, "$%u\r\n", e->size);
  check(!memcmp(output + at, head, n));
  check(!memcmp(output + at + n, e->value, e->size));
  check(!memcmp(output + at + n + e->size, "\r\n", 2));
  return at + n + e->size + 2;
}

static void put(uint32_t k, const uint8_t *v, uint32_t n, uint64_t deadline) {
  struct entry *e = &model[k];
  e->here = 1;
  e->size = n;
  e->deadline = deadline;
  memcpy(e->value, v, n);
}

static uint32_t draw(uint8_t *v, uint32_t most) {
  uint32_t n = roll(4) ? roll(most < 40 ? most : 40) : roll(most);
  uint8_t c = (uint8_t)roll(256);
  for (uint32_t i = 0; i < n; i++) v[i] = (uint8_t)(c + i * 7);
  return n;
}

static uint32_t field(uint64_t x, uint64_t at) {
  uint64_t p = x >= table[BASE] ? x - table[BASE] : x + table[CAP] - table[BASE];
  uint32_t v;
  memcpy(&v, memory + p + at, 4);
  return v;
}

static uint64_t next(uint64_t x) {
  uint64_t p = x >= table[BASE] ? x - table[BASE] : x + table[CAP] - table[BASE], v;
  memcpy(&v, memory + p, 8);
  return v;
}

static int equal(uint64_t x, uint64_t y) {
  uint64_t base = table[BASE], cap = table[CAP];
  uint64_t p = x >= base ? x - base : x + cap - base, q = y >= base ? y - base : y + cap - base;
  return field(x, 16) == field(y, 16) && !memcmp(memory + p + 32, memory + q + 32, field(x, 16));
}

static void invariant(void) {
  static uint8_t seen[1 << 20];
  uint64_t base = table[BASE], cap = table[CAP], edge = table[EDGE];
  uint64_t head = table[HEAD], tail = table[TAIL], live = 0, steps = 0;
  check(tail >= 8 && tail <= head && base <= head && head <= tail + cap);
  check(head <= base + cap && cap <= bytes && edge <= base && cap / 8 <= sizeof seen);
  check(table[HALF] && table[COUNT] >= table[HALF] && table[COUNT] < 2 * table[HALF]);
  check(table[COUNT] + 32 <= slots);
  memset(seen, 0, cap / 8);
  for (uint64_t x = tail; x != head; steps++) {
    check(steps < cap);
    if (x == edge && x < base) {
      x = base;
      continue;
    }
    uint64_t end = x >= base ? head : edge;
    check(x < end && x + 32 <= end && x % 8 == 0);
    uint64_t size = ((uint64_t)field(x, 16) + field(x, 20) + 39) / 8 * 8;
    check(x + size <= end);
    if (field(x, 28)) seen[x / 8 % (cap / 8)] = 1, live++;
    x += size;
  }
  for (uint64_t b = 0; b < table[COUNT]; b++) {
    uint64_t last = head;
    for (uint64_t x = table[b + 32]; x >= tail; x = next(x)) {
      check(x < last && x % 8 == 0 && seen[x / 8 % (cap / 8)] == 1);
      uint64_t to = field(x, 24) & (table[HALF] * 2 - 1);
      check((to >= table[COUNT] ? to - table[HALF] : to) == b);
      for (uint64_t y = next(x); y >= tail; y = next(y)) check(!equal(x, y));
      seen[x / 8 % (cap / 8)] = 2;
      last = x;
      live--;
    }
  }
  check(!live);
}

static void sound(void) {
  invariant();
  uint64_t at = 0, keys = 0, live = 0, timed = 0, last = 0;
  check(table[HEAD] - table[TAIL] <= bytes);
  for (;;) {
    struct pair p = cache_next(table, slots, memory, bytes, at);
    if (!p.next) break;
    uint32_t k, v;
    uint64_t deadline;
    check(p.next > last && p.at + 32 <= bytes);
    memcpy(&deadline, memory + p.at + 8, 8);
    memcpy(&k, memory + p.at + 16, 4);
    memcpy(&v, memory + p.at + 20, 4);
    check(p.at + 32 + k + v <= bytes);
    uint8_t s[64] = {0};
    check(k < sizeof s);
    memcpy(s, memory + p.at + 32, k);
    uint32_t id = (uint32_t)strtoul((char *)s + 1, NULL, 10);
    check(id < NAMES && name(id, s) == k && !memcmp(s, memory + p.at + 32, k));
    struct entry *e = &model[id];
    int late = deadline && deadline <= now;
    check(late || (e->here && e->size == v && e->deadline == deadline));
    check(late || !memcmp(e->value, memory + p.at + 32 + k, v));
    keys++;
    live += (32 + k + v + 7) / 8 * 8;
    timed += deadline != 0;
    last = at = p.next;
  }
  check(keys == table[KEYS] && live == table[LIVE] && timed == table[TIMED]);
  check(table[COUNT] >= table[HALF] && table[COUNT] < 2 * table[HALF]);
  check(live <= bytes - bytes / 8);
  if (table[EVICT]) return;
  uint64_t want = 0;
  for (uint32_t k = 0; k < NAMES; k++) want += (uint64_t)alive(k);
  check(want <= keys);
}

static void turn(uint32_t names) {
  uint8_t v[LONGEST];
  char number[32];
  uint32_t k = roll(names), most = LONGEST < bytes / 64 - 80 ? LONGEST : (uint32_t)(bytes / 64 - 80), n;
  uint64_t size;
  switch (roll(12)) {
    case 0:
    case 1:
    case 2:
      n = draw(v, most);
      uint64_t deadline = roll(3) ? 0 : now + 1 + roll(5000);
      start(deadline ? 5 : 3);
      word("SET"), key(k), add(v, n);
      if (deadline) {
        sprintf(number, "%" PRIu64, deadline - now);
        word("PX"), word(number);
      }
      size = ask();
      if (says(size, "+OK\r\n")) put(k, v, n, deadline);
      else {
        check(!memcmp(output, "-OOM ", 5) && !table[EVICT]);
        check(table[LIVE] + 2000 > bytes - bytes / 8);
        full++;
      }
      break;
    case 3:
    case 4:
    case 5:
      start(2), word("GET"), key(k);
      size = ask();
      check(shown(0, k) == size);
      break;
    case 6: {
      uint32_t many = 1 + roll(12), ks[12];
      start((int)many + 1), word("MGET");
      for (uint32_t i = 0; i < many; i++) key(ks[i] = roll(names));
      size = ask();
      uint64_t at = (uint64_t)sprintf(number, "*%u\r\n", many);
      check(!memcmp(output, number, at));
      for (uint32_t i = 0; i < many; i++) at = shown(at, ks[i]);
      check(at == size);
      break;
    }
    case 7: {
      uint32_t other = roll(names), hit = 0;
      start(3), word("DEL"), key(k), key(other);
      hit = (uint32_t)alive(k);
      model[k].here = 0;
      hit += (uint32_t)alive(other);
      model[other].here = 0;
      size = ask();
      sprintf(number, ":%u\r\n", hit);
      check(says(size, number) || (table[EVICT] && size == 4 && output[1] - '0' <= (int)hit));
      break;
    }
    case 8: {
      uint32_t many = 1 + roll(6), ks[6], ns[6];
      static uint8_t vs[6][LONGEST];
      start((int)many * 2 + 1), word("MSET");
      for (uint32_t i = 0; i < many; i++) {
        key(ks[i] = roll(names));
        add(vs[i], ns[i] = draw(vs[i], most));
      }
      size = ask();
      if (says(size, "+OK\r\n"))
        for (uint32_t i = 0; i < many; i++) put(ks[i], vs[i], ns[i], 0);
      else {
        check(!memcmp(output, "-OOM ", 5) && !table[EVICT]);
        full++;
      }
      break;
    }
    case 9: {
      uint64_t when = now + 1 + roll(3000);
      start(3), word("PEXPIRE"), key(k);
      sprintf(number, "%" PRIu64, when - now);
      word(number);
      size = ask();
      if (table[EVICT] && says(size, ":0\r\n")) model[k].here = 0;
      check(says(size, alive(k) ? ":1\r\n" : ":0\r\n"));
      if (alive(k)) model[k].deadline = when;
      break;
    }
    case 10:
      n = draw(v, 30);
      if (alive(k) && (!model[k].size || model[k].size + n > LONGEST)) break;
      start(3), word("APPEND"), key(k), add(v, n);
      size = ask();
      if (output[0] == ':') {
        uint32_t total = (uint32_t)strtoul((char *)output + 1, NULL, 10);
        struct entry *e = &model[k];
        if (table[EVICT] && total == n) e->here = 0;
        if (!alive(k)) e->size = 0, e->deadline = 0;
        e->here = 1;
        check(total == e->size + n && total <= LONGEST);
        memcpy(e->value + e->size, v, n);
        e->size = total;
      } else {
        check(output[0] == '-');
      }
      break;
    default:
      now += roll(20);
      table[NOW] = now;
      dropped += cache_sweep(table, slots, memory, bytes, roll(60));
      if (!roll(3000)) {
        start(1), word("FLUSHALL");
        size = ask();
        check(says(size, "+OK\r\n"));
        for (uint32_t i = 0; i < NAMES; i++) model[i].here = 0;
      }
  }
}

static void run(uint64_t space, uint64_t room, uint32_t names, int evict, uint32_t turns) {
  slots = room;
  bytes = space;
  table = (uint64_t *)guarded(slots * 8);
  memory = guarded(bytes);
  memset(memory, 0xa5, bytes);
  memset(table, 0xa5, slots * 8);
  memset(model, 0, NAMES * sizeof *model);
  now = 1000000;
  full = wraps = gone = dropped = 0;
  cache_open(table, slots, state, bytes);
  table[EVICT] = (uint64_t)evict;
  table[MOST] = 1 << 20;
  uint64_t base = table[BASE];
  for (uint32_t i = 0; i < turns; i++) {
    turn(names);
    if (i % 101 == 0) invariant();
    if (table[BASE] != base) base = table[BASE], wraps++;
    if (i % 997 == 0) {
      if (evict) {
        for (uint32_t k = 0; k < names; k++) {
          start(2), word("GET"), key(k);
          uint64_t size = ask();
          check(shown(0, k) == size);
        }
      }
      sound();
    }
  }
  sound();
  printf("%8" PRIu64 " bytes, %4u names: %5" PRIu64 " keys, %5" PRIu64 " buckets, %4" PRIu64
         " wraps, %5" PRIu64 " refused, %5" PRIu64 " evicted, %5" PRIu64 " expired\n",
         bytes, names, table[KEYS], table[COUNT], wraps, full, table[EVICTED], table[EXPIRED]);
}

static void line(const char *s, const char *want) {
  length = (uint32_t)sprintf((char *)text, "%s\r\n", s);
  check(says(give(length, REPLY).size, want));
}

static void edges(void) {
  slots = 1056;
  bytes = 1 << 16;
  table = (uint64_t *)guarded(slots * 8);
  memory = guarded(bytes);
  now = 1000;
  cache_open(table, slots, 1, bytes);
  table[MOST] = 1 << 12;
  line("set a 1 px 10", "+OK\r\n");
  now = 1009;
  line("get a", "$1\r\n1\r\n");
  line("pttl a", ":1\r\n");
  now = 1010;
  line("get a", "$-1\r\n");
  line("dbsize", ":0\r\n");
  line("set a 1 px 10", "+OK\r\n");
  now = 1019;
  check(!cache_sweep(table, slots, memory, bytes, 100) && table[KEYS] == 1);
  table[NOW] = now = 1020;
  check(cache_sweep(table, slots, memory, bytes, 100) == 1 && !table[KEYS]);
  static uint8_t v[2000];
  start(3), word("SET"), word("big"), add(v, 1100);
  struct answer a = give(length, REPLY);
  check(a.used == length && !memcmp(output, "-ERR string exceeds", 19));
  length = (uint32_t)sprintf((char *)text, "*2\r\n$4\r\nECHO\r\n$5000\r\n");
  a = give(length, REPLY);
  check(!a.used && says(a.size, "-ERR Protocol error: request too large\r\n"));
  start(1), word("QUIT");
  a = give(length, REPLY);
  check(!a.used && says(a.size, "+OK\r\n"));
  start(3), word("SET"), key(1), add(v, 900);
  check(says(ask(), "+OK\r\n"));
  start(7), word("MGET");
  for (int i = 0; i < 6; i++) key(1);
  a = give(length, 4000);
  check(a.used == length && says(a.size, "-ERR the reply is too large\r\n"));
}

int main(int argc, char **argv) {
  uint32_t turns = argc > 1 ? (uint32_t)strtoul(argv[1], NULL, 10) : 200000;
  state = argc > 2 ? strtoull(argv[2], NULL, 10) : 1;
  model = calloc(NAMES, sizeof *model);
  input = guarded(REQUEST);
  output = guarded(REPLY);
  edges();
  run(1 << 16, 1056, 300, 0, turns);
  run(1 << 16, 1056, 3000, 0, turns);
  run(1 << 18, 5000, 3000, 0, turns);
  run(1 << 20, 2500, NAMES, 0, turns);
  run(1 << 22, 9000, NAMES, 0, turns);
  run(1 << 16, 1056, 3000, 1, turns);
  run(1 << 19, 9000, NAMES, 1, turns);
  return 0;
}
