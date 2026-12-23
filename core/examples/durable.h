#ifndef DURABLE_H
#define DURABLE_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct log_two {
  uint64_t a, b;
};

struct log_two log_scan(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t);
struct log_two log_head(const uint8_t *, uint64_t);
uint64_t log_last(const uint8_t *, uint64_t, uint64_t, uint64_t);
uint64_t log_open(uint8_t *, uint64_t, uint64_t, uint64_t);
uint64_t log_seal(uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t log_replay(uint64_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *,
                    uint64_t, uint64_t, uint64_t);
uint64_t log_dump(const uint64_t *, uint64_t, const uint8_t *, uint64_t,
                  uint8_t *, uint64_t, uint64_t);

#ifndef DISK_TEST
#include <errno.h>
#include <fcntl.h>
#include <libgen.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int disk_sync(int fd) {
  int r;
  do {
#ifdef __APPLE__
    r = fcntl(fd, F_FULLFSYNC);
#else
    r = fsync(fd);
#endif
  } while (r < 0 && errno == EINTR);
  return r;
}

static int disk_commit(int fd) {
#ifdef __APPLE__
  return disk_sync(fd);
#else
  int r;
  do r = fdatasync(fd);
  while (r < 0 && errno == EINTR);
  return r;
#endif
}

static int disk_open(const char *path) {
  int fd = open(path, O_RDWR | O_CLOEXEC);
  return fd < 0 && errno == ENOENT ? -2 : fd;
}

static int disk_create(const char *path) {
  if (unlink(path) && errno != ENOENT) return -1;
  return open(path, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
}

static int disk_lock(int fd) {
  int r;
  for (int i = 0; (r = flock(fd, LOCK_EX | LOCK_NB)) && i < 3000; i++) {
    if (errno != EWOULDBLOCK && errno != EINTR) break;
    usleep(10000);
  }
  return r;
}

static int disk_write(int fd, const uint8_t *data, uint64_t size, uint64_t at) {
  while (size) {
    size_t part = size > 1 << 30 ? 1 << 30 : (size_t)size;
    ssize_t n = pwrite(fd, data, part, (off_t)at);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) return -1;
    data += n;
    at += (uint64_t)n;
    size -= (uint64_t)n;
  }
  return 0;
}

static int disk_read(int fd, uint8_t *data, uint64_t size, uint64_t at) {
  while (size) {
    size_t part = size > 1 << 30 ? 1 << 30 : (size_t)size;
    ssize_t n = pread(fd, data, part, (off_t)at);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) return -1;
    data += n;
    at += (uint64_t)n;
    size -= (uint64_t)n;
  }
  return 0;
}

static int64_t disk_size(int fd) {
  struct stat s;
  return fstat(fd, &s) ? -1 : (int64_t)s.st_size;
}

static int disk_cut(int fd, uint64_t size) {
  return ftruncate(fd, (off_t)size);
}

static int disk_rename(const char *from, const char *to) {
  return rename(from, to);
}

static int disk_sync_folder(const char *path) {
  char copy[4096];
  if (strlen(path) >= sizeof copy) return -1;
  strcpy(copy, path);
  int fd = open(dirname(copy), O_RDONLY | O_CLOEXEC);
  if (fd < 0) return -1;
  int r = disk_sync(fd);
  close(fd);
  return r;
}

static void disk_close(int fd) { close(fd); }

static void *disk_map(uint64_t size) {
  void *p = mmap(NULL, size, PROT_READ | PROT_WRITE,
                 MAP_SHARED | MAP_ANON, -1, 0);
  return p == MAP_FAILED ? NULL : p;
}

static void *disk_room(uint64_t size) {
  void *p = mmap(NULL, size, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  return p == MAP_FAILED ? NULL : p;
}

static void disk_free(void *p, uint64_t size) { munmap(p, size); }

static int disk_fork(void) { return fork(); }

static int disk_orphan(void) { return getppid() == 1; }

static int disk_wait(int pid) {
  int state;
  int r = waitpid(pid, &state, WNOHANG);
  if (r == 0) return 0;
  if (r < 0 && errno == EINTR) return 0;
  return r == pid && WIFEXITED(state) && !WEXITSTATUS(state) ? 1 : -1;
}

static void disk_leave(int good) { _exit(good ? 0 : 1); }

static void disk_fail(const char *what) {
  fprintf(stderr, "log: %s: %s\n", what, strerror(errno));
  exit(1);
}
#endif

#ifndef LOG_PIECE
#define LOG_PIECE ((uint64_t)8 << 20)
#endif
#ifndef LOG_CHUNK
#define LOG_CHUNK ((uint64_t)1 << 20)
#endif

struct log_place {
  uint64_t end, seq, prev;
};

struct durable {
  char path[4000], temp[4010];
  int fd, next, child;
  uint8_t *stage, *spare;
  uint64_t room, generation, base, last;
  struct log_place at, from, *made;
  void (*forked)(void);
  uint64_t frames, bytes, syncs, rewrites;
};

static struct log_two log_seen(int fd, uint8_t **file, uint64_t *size) {
  int64_t n = disk_size(fd);
  if (n < 0) disk_fail("size");
  *size = (uint64_t)n;
  *file = disk_room(*size + 1);
  if (!*file) disk_fail("memory");
  if (disk_read(fd, *file, *size, 0)) disk_fail("read");
  return log_head(*file, *size);
}

static void log_write_head(int fd, uint64_t generation,
                           uint64_t base) {
  uint8_t head[32];
  log_open(head, sizeof head, generation, base);
  if (disk_write(fd, head, sizeof head, 0)) disk_fail("write");
}

static uint64_t log_start(uint64_t generation) {
  uint8_t head[32];
  return log_open(head, sizeof head, generation, 0);
}

static void log_swap(struct durable *d) {
  if (disk_rename(d->temp, d->path)) disk_fail("rename");
#ifndef BREAK_FOLDER
  if (disk_sync_folder(d->path)) disk_fail("sync folder");
#endif
}

static int log_frame(int fd, uint8_t *stage, uint64_t room, struct log_place *p,
                     uint64_t time) {
  uint64_t n = log_seal(stage, room, p->seq, p->prev, time);
  if (disk_write(fd, stage, n, p->end)) return -1;
  memcpy(&p->prev, stage + n - 8, 8);
  p->end += n;
  p->seq++;
  memset(stage, 0, 8);
  return 0;
}

static uint64_t durable_waiting(const struct durable *d) {
  uint64_t n;
  memcpy(&n, d->stage, 8);
  return n;
}

static void durable_commit(struct durable *d, uint64_t time) {
  uint64_t n = durable_waiting(d);
  if (!n) return;
  if (log_frame(d->fd, d->stage, d->room, &d->at, time)) disk_fail("write");
#ifndef BREAK_SYNC
  if (disk_commit(d->fd)) disk_fail("sync");
#endif
  d->frames++;
  d->syncs++;
  d->bytes += n;
}

static void durable_create(struct durable *d) {
  int fd = disk_create(d->temp);
  if (fd < 0) disk_fail("create");
  if (disk_lock(fd)) disk_fail("lock");
  log_write_head(fd, 1, 32);
  if (disk_sync(fd)) disk_fail("sync");
  log_swap(d);
  d->fd = fd;
  d->generation = 1;
  d->base = 32;
  d->at = (struct log_place){32, 0, log_start(1)};
}

struct log_store {
  uint64_t *table;
  uint8_t *memory;
  uint64_t slots, bytes, room;
};

typedef int log_reset(struct log_store *, int grow);

static void durable_ready(struct durable *d, const struct log_store *s) {
  d->room = s->room;
  d->stage = s->memory + s->bytes;
  d->spare = disk_room(d->room);
  if (!d->spare) disk_fail("memory");
  memset(d->stage, 0, 8);
}

static void durable_open(struct durable *d, const char *path,
                         struct log_store *s, log_reset *reset) {
  memset(d, 0, sizeof *d);
  if (strlen(path) >= sizeof d->path) disk_fail("path");
  strcpy(d->path, path);
  snprintf(d->temp, sizeof d->temp, "%s.next", path);
  d->next = -1;
  d->made = disk_map(sizeof *d->made);
  if (!d->made || !reset(s, 0)) disk_fail("memory");
  int fd = disk_open(path);
  if (fd == -2) {
    durable_create(d);
    durable_ready(d, s);
    return;
  }
  if (fd < 0) disk_fail("open");
  if (disk_lock(fd)) disk_fail("lock");
  uint8_t *file;
  uint64_t size;
  struct log_two head = log_seen(fd, &file, &size);
  if (!head.a || head.a > size) disk_fail("the file is not a complete log");
  struct log_two end = log_scan(file, size, 32, 0, head.b);
  if (end.a < head.a) disk_fail("the snapshot in the log is damaged");
  while (log_replay(s->table, s->slots, s->memory, s->bytes, file, end.a, 32,
                    end.b))
    if (!reset(s, 1)) disk_fail("the log does not fit into memory");
  memcpy(&d->generation, file + 8, 8);
  d->base = head.a;
  d->fd = fd;
  d->at = (struct log_place){end.a, end.b, head.b};
  if (end.b) memcpy(&d->at.prev, file + end.a - 8, 8);
  uint64_t from = log_last(file, end.a, 32, end.b);
#ifndef BREAK_REWRITE
  if (disk_write(fd, file + from, end.a - from, from)) disk_fail("write");
#endif
#ifndef BREAK_CUT
  if (size != end.a && disk_cut(fd, end.a)) disk_fail("truncate");
#endif
#ifndef BREAK_SETTLE
  if (disk_sync(fd)) disk_fail("sync");
  if (disk_sync_folder(path)) disk_fail("sync folder");
#endif
  disk_free(file, size + 1);
  durable_ready(d, s);
}

static void log_snapshot(struct durable *d, const struct log_store *s,
                         uint64_t time) {
#ifdef BREAK_ORPHAN
  disk_close(d->fd);
#endif
#ifdef PAUSE_CHILD
  usleep(PAUSE_CHILD);
#endif
  int fd = disk_create(d->temp);
  if (fd < 0) disk_leave(0);
  struct log_place p = {32, 0, log_start(d->generation + 1)};
  uint64_t room = d->room < LOG_CHUNK ? d->room : LOG_CHUNK, next = 0;
  do {
    if (disk_orphan()) disk_leave(0);
    next = log_dump(s->table, s->slots, s->memory, s->bytes, d->stage, room,
                    next);
    if (durable_waiting(d) || (!next && !p.seq)) {
      if (log_frame(fd, d->stage, d->room, &p, time)) disk_leave(0);
    } else if (next) {
      if (room == d->room) disk_leave(0);
      room = d->room;
      continue;
    }
    room = d->room < LOG_CHUNK ? d->room : LOG_CHUNK;
  } while (next);
  if (disk_sync(fd)) disk_leave(0);
  *d->made = p;
  disk_close(fd);
  disk_leave(1);
}

static int durable_rewriting(const struct durable *d) {
  return d->child || d->next >= 0;
}

static int durable_rewrite(struct durable *d, const struct log_store *s,
                           uint64_t time) {
  if (durable_rewriting(d) || durable_waiting(d)) return 0;
  d->from = d->at;
  d->child = disk_fork();
  if (d->child < 0) {
    d->child = 0;
    return -1;
  }
  if (!d->child) {
    if (d->forked) d->forked();
    log_snapshot(d, s, time);
  }
  return 1;
}

static void durable_drop(struct durable *d) {
  if (d->next >= 0) disk_close(d->next);
  d->next = -1;
  d->last = d->at.end;
}

static int durable_step(struct durable *d) {
  if (d->child) {
    int r = disk_wait(d->child);
    if (!r) return 0;
    d->child = 0;
    if (r < 0) {
      durable_drop(d);
      return -1;
    }
    d->next = disk_open(d->temp);
    if (d->next < 0 || disk_lock(d->next)) {
      durable_drop(d);
      return -1;
    }
  }
  if (d->next < 0) return 0;
  struct log_place *to = d->made, *from = &d->from;
  uint64_t most = from->end + LOG_PIECE;
  while (from->end < d->at.end && from->end < most) {
    uint64_t head[3], n;
    if (disk_read(d->fd, (uint8_t *)head, sizeof head, from->end))
      disk_fail("read");
    n = (head[0] + 7) / 8 * 8 + 32;
    if (n > d->room || disk_read(d->fd, d->spare, n, from->end))
      disk_fail("read");
    struct log_two one = log_scan(d->spare, n, 0, from->seq, from->prev);
    if (one.b != 1) disk_fail("a synced frame changed");
    memcpy(&from->prev, d->spare + n - 8, 8);
    from->end += n;
    from->seq++;
    if (log_frame(d->next, d->spare, d->room, to, head[2])) disk_fail("write");
  }
  if (from->end < d->at.end) return 0;
  log_write_head(d->next, d->generation + 1, to->end);
#ifndef BREAK_SNAPSHOT
  if (disk_sync(d->next)) disk_fail("sync");
#endif
  log_swap(d);
  disk_close(d->fd);
  d->fd = d->next;
  d->next = -1;
  d->generation++;
  d->base = to->end;
  d->last = 0;
  d->at = *to;
  d->rewrites++;
  return 1;
}

static inline int durable_due(const struct durable *d, uint64_t least) {
  uint64_t base = d->last > d->base ? d->last : d->base;
  return !durable_rewriting(d) && d->at.end > least && d->at.end / 2 > base;
}

#endif
