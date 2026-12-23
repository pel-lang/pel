#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t blocks_try(uint8_t *, uint64_t, uint64_t, const uint8_t *, uint64_t,
                           uint64_t, uint64_t);
extern uint64_t pool_right(const uint8_t *, uint64_t);

enum { OPEN, TAKE, GIVE, RESIZE, BASE };
enum { PUT = 10, REMOVE, FIND, EMPTY, TABLE_RIGHT };
enum { INSERT = 20, DELETE, GET, ROW_RIGHT, ADD, DROP, BELOW };
enum { NAMES = 60000, TEXT = 4096, HELD = 1, FIRST = 1424, ROOT = 32 };

static uint64_t state = 1, size;
static uint8_t *pool, name[TEXT], value[TEXT], fill[NAMES], here[NAMES];
static uint32_t length[NAMES], list[NAMES], most;
static double score[NAMES];

#define check(good)                                      \
  do {                                                   \
    if (!(good)) {                                       \
      fprintf(stderr, "line %d: %s\n", __LINE__, #good); \
      exit(1);                                           \
    }                                                    \
  } while (0)

static uint32_t roll(uint32_t n) {
  state = state * 6364136223846793005u + 1442695040888963407u;
  return (uint32_t)((state >> 33) % n);
}

static uint64_t call(uint64_t what, uint64_t n, uint64_t v, uint64_t x, uint64_t y) {
  if (what != PUT) return blocks_try(pool, size, what, name, n, x, y);
  memcpy(name + n, value, v);
  return blocks_try(pool, size, what, name, n + v, x, n);
}

static uint64_t held(void) {
  uint64_t n;
  memcpy(&n, pool + HELD * 8, 8);
  return n;
}

static void start(uint64_t bytes, int root) {
  free(pool);
  size = bytes;
  pool = malloc(size);
  check(pool);
  call(OPEN, 0, 0, 7, 0);
  if (root) check(call(BASE, 0, 0, 0, 0) == FIRST);
  memset(here, 0, sizeof here);
}

static void head(uint64_t at, uint64_t units, uint32_t flags) {
  uint32_t x = (uint32_t)(units << 2 | flags);
  memcpy(pool + at, &x, 4);
}

static void roof(void) {
  uint64_t most = 1ull << 34, top = most - 64, units = (top - FIRST) / 16;
  size = most + (1ull << 30);
  pool = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  check(pool != MAP_FAILED);
  call(OPEN, 0, 0, 7, 0);
  uint64_t held = top - FIRST;
  memcpy(pool, &top, 8);
  memcpy(pool + 8, &held, 8);
  head(FIRST, units - 4, 3);
  head(top - 64, 4, 3);
  check(!pool_right(pool, size));
  check(!call(TAKE, 0, 0, 61, 0));
  check(!blocks_try(pool, size, RESIZE, name, 0, top - 64, 125));
  check(blocks_try(pool, size, RESIZE, name, 0, top - 64, 100) == top - 64);
  call(GIVE, 0, 0, FIRST, 0);
  check(!pool_right(pool, size));
  uint32_t open;
  memcpy(&open, pool + FIRST, 4);
  check(open >> 2 == units - 4);
  check(blocks_try(pool, size, RESIZE, name, 0, top - 64, 50) == top - 64);
  uint64_t last = call(TAKE, 0, 0, 4294967200, 0);
  check(last && !pool_right(pool, size));
  call(GIVE, 0, 0, last, 0);
  call(GIVE, 0, 0, top - 64, 0);
  check(!pool_right(pool, size));
  memcpy(&top, pool, 8);
  check(top == FIRST);
  munmap(pool, size);
  pool = 0;
}

static uint32_t text(uint32_t x) {
  uint32_t n = (uint32_t)sprintf((char *)name, "%u:", x);
  uint32_t more = x % 53 == 0 ? 700 : x % 7 == 0 ? 260 : x % 5;
  memset(name + n, 'a' + (int)(x % 26), more);
  return n + more;
}

static void blocks(uint64_t bytes, uint32_t turns) {
  static uint64_t at[4000];
  uint64_t refused = 0;
  memset(at, 0, sizeof at);
  start(bytes, 0);
  for (uint32_t i = 0; i < turns; i++) {
    uint32_t k = roll(4000), n = roll(8) ? roll(300) : roll(9000);
    if (!at[k]) {
      at[k] = call(TAKE, 0, 0, n, 0);
      if (at[k]) {
        length[k] = n, fill[k] = (uint8_t)roll(256);
        memset(pool + at[k] + 4, fill[k], n);
      } else
        refused++;
    } else {
      for (uint32_t j = 0; j < length[k]; j++) check(pool[at[k] + 4 + j] == fill[k]);
      if (roll(3)) {
        call(GIVE, 0, 0, at[k], 0);
        at[k] = 0;
      } else {
        uint32_t kept = n < length[k] ? n : length[k];
        uint64_t to = blocks_try(pool, size, RESIZE, name, kept, at[k], n);
        if (to) {
          for (uint32_t j = 0; j < kept; j++) check(pool[to + 4 + j] == fill[k]);
          memset(pool + to + 4, fill[k], n);
          at[k] = to, length[k] = n;
        } else
          refused++;
      }
    }
    if (i % 512 == 0) check(!pool_right(pool, size));
  }
  for (int k = 0; k < 4000; k++)
    if (at[k]) call(GIVE, 0, 0, at[k], 0);
  check(!pool_right(pool, size) && !held());
  printf("blocks: %u turns, %llu refused\n", turns, (unsigned long long)refused);
}

static void table(uint64_t bytes, uint32_t names, uint32_t turns, uint64_t mode) {
  uint32_t count = 0, refused = 0;
  start(bytes, 1);
  for (uint32_t i = 0; i < turns; i++) {
    int shrink = i / (turns / 4 + 1) & 1;
    uint32_t k = roll(names), n = text(k), op = roll(10);
    if (op < (shrink ? 2u : 6u)) {
      uint32_t v = mode == 0 ? 0 : mode == 2 ? 8 : roll(6) ? roll(40) : roll(900);
      uint8_t c = (uint8_t)roll(256);
      memset(value, c, v);
      uint64_t got = call(PUT, n, v, mode, 0);
      if (got) {
        check(got == (here[k] ? 2 : 1));
        count += !here[k], here[k] = 1, length[k] = v, fill[k] = c;
      } else
        refused++;
    } else if (op < 8) {
      check(call(REMOVE, n, 0, mode, 0) == here[k]);
      count -= here[k], here[k] = 0;
    } else {
      uint64_t got = call(FIND, n, 0, mode, 0);
      check(!!got == here[k]);
      if (got && mode == 1) {
        check(got >> 40 == length[k]);
        for (uint32_t j = 0; j < length[k]; j++)
          check(pool[(got & 0xffffffffff) + j] == fill[k]);
      }
    }
    if (i % 997 == 0) check(!pool_right(pool, size) && !call(TABLE_RIGHT, 0, 0, mode, 0));
  }
  printf("table: mode %llu, %u elements, %u refused\n", (unsigned long long)mode, count, refused);
  while (!call(EMPTY, 0, 0, mode, 0)) {
  }
  check(!pool_right(pool, size) && held() == ROOT);
}

static void row(uint64_t bytes, uint32_t turns, int where) {
  uint32_t count = 0, serial = 0, refused = 0;
  start(bytes, 1), most = 0;
  for (uint32_t i = 0; i < turns; i++) {
    int shrink = i / (turns / 6 + 1) & 1;
    uint32_t op = roll(10);
    if (op < (shrink ? 2u : 7u) && count < NAMES) {
      uint32_t x = serial++, at = where == 0 ? count : where == 1 ? 0 : roll(count + 1);
      if (call(INSERT, text(x), 0, at, 0)) {
        memmove(list + at + 1, list + at, (count - at) * 4);
        list[at] = x, count++;
      } else
        refused++;
    } else if (op < 9 && count) {
      uint32_t at = roll(3) ? roll(count) : roll(2) ? 0 : count - 1;
      uint32_t want = roll(200) ? 1 : 1 + roll(200);
      uint64_t got = call(DELETE, 0, 0, at, want);
      check(got && got <= want && at + got <= count);
      memmove(list + at, list + at + got, (count - at - got) * 4);
      count -= (uint32_t)got;
    } else if (count) {
      uint32_t at = roll(count), n = text(list[at]);
      uint64_t got = call(GET, 0, 0, at, 0);
      check(got >> 40 == n && !memcmp(pool + (got & 0xffffffffff), name, n));
    }
    if (count > most) most = count;
    if (i % 499 == 0) check(!pool_right(pool, size) && !call(ROW_RIGHT, 0, 0, 0, 0));
  }
  printf("row: place %d, at most %u elements, %u refused\n", where, most, refused);
  while (count) count -= (uint32_t)call(DELETE, 0, 0, 0, NAMES);
  check(!pool_right(pool, size) && held() == ROOT);
}

static uint64_t bits(double x) {
  uint64_t n;
  memcpy(&n, &x, 8);
  return n;
}

static void order(uint64_t bytes, uint32_t names, uint32_t turns, uint32_t scores) {
  uint32_t count = 0;
  start(bytes, 1);
  for (uint32_t i = 0; i < turns; i++) {
    uint32_t k = roll(names), n = text(k);
    double x = (double)roll(scores) - scores / 2;
    if (x == 0 && roll(2)) x = -0.0;
    if (here[k]) {
      check(call(DROP, n, 0, bits(score[k]), 0) == 1);
      here[k] = 0, count--;
    } else if (call(ADD, n, 0, bits(x + 0.0), 0) == 1)
      here[k] = 1, score[k] = x, count++;
    if (i % 499 == 0) {
      uint32_t less = 0, equal = 0;
      check(!pool_right(pool, size) && !call(ROW_RIGHT, 0, 0, 2, 0));
      for (uint32_t j = 0; j < names; j++)
        if (here[j]) less += score[j] < x, equal += score[j] == x;
      check(call(BELOW, 0, 0, bits(x), 1) == less);
      check(call(BELOW, 0, 0, bits(x), 2) == less + equal);
    }
  }
  printf("order: %u scores, %u elements\n", scores, count);
}

int main(void) {
  roof();
  blocks(1 << 20, 300000);
  for (uint64_t mode = 0; mode < 3; mode++) {
    table(1 << 20, 40, 8000, mode);
    table(1 << 22, 3000, 100000, mode);
    table(1 << 18, 3000, 100000, mode);
    table(1 << 24, 20000, 300000, mode);
  }
  for (int where = 0; where < 3; where++) {
    row(1 << 25, 200000, where);
    row(1 << 18, 100000, where);
  }
  order(1 << 22, 300, 20000, 3);
  order(1 << 25, 20000, 200000, 100000);
  order(1 << 25, 20000, 200000, 3);
  return 0;
}
