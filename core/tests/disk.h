#ifndef DISK_H
#define DISK_H

#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef DISK_KEPT
#define DISK_KEPT 0
#endif

#ifndef DISK_MOST
#define DISK_MOST (1 << 18)
#endif

enum { FILES = 64, OPS = 4096, NAMES = 2 + DISK_KEPT, MOST = DISK_MOST };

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
static uint64_t seed;
static long fuse, steps, failing;
static jmp_buf crash, child;
static int in_child;
static uint64_t faults;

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

static int name_of(const char *path) {
  const char *cut = strstr(path, ".cut-");
  if (!cut) return strstr(path, ".ne") != NULL;
  int name = 1 + atoi(cut + 5);
  check(1 < name && name < NAMES, "too many kept files");
  return name;
}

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
    uint64_t grain = (uint64_t[]){1, 8, 64, 512, 4096, 1 << 20}[dice(6)];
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

static inline int disk_lock(int fd) {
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

static inline int64_t disk_size(int fd) { return (int64_t)nodes[fd].size; }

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

#endif
