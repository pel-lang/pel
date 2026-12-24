#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#include "durable.h"

struct answer {
  uint64_t size, used;
};

extern struct answer session_serve(uint64_t *, uint64_t, uint8_t *, uint64_t,
                                   const uint8_t *, uint64_t, uint8_t *,
                                   uint64_t);
extern uint64_t cache_open(uint64_t *, uint64_t, uint64_t, uint64_t);
extern uint64_t kinds_open(uint64_t *, uint64_t, uint8_t *, uint64_t, uint64_t,
                           uint64_t);
extern uint64_t cache_sweep(uint64_t *, uint64_t, uint8_t *, uint64_t,
                            uint64_t);


enum { NOW = 0, EVICT = 12, NEED = 14, ROOM = 15, MOST = 16, LOST = 26 };
enum { OWN = 3, ANSWER = 3, LENGTH = 4, PLACE = 131136 };
enum { ADD_QUEUE = 1, DROP_QUEUE = 2, READ_QUEUE = 3, ADD_WATCH = 4, HOLD = 5 };
enum { LATE = 6, FILLED = 1032 };
enum { CLIENTS = 4096, SMALL = 1 << 16, TICK = 100, SCAN = 20000 };

struct buffer {
  uint8_t *data;
  uint64_t room, from, to;
};

struct client {
  struct buffer in, out, queue;
  uint64_t need, held, until, own[OWN];
  int last, late, again;
};

static struct pollfd polls[CLIENTS + 1];
static struct client clients[CLIENTS + 1];
static uint64_t *session, *table, slots, bytes, room, pool, seed;
static uint8_t *memory;
static struct durable disk;
static struct log_store store;
static int logging, count = 1;

static void *map(uint64_t n) {
  int flags = MAP_PRIVATE | MAP_ANON | MAP_NORESERVE;
  void *p = mmap(NULL, n, PROT_READ | PROT_WRITE, flags, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap");
    exit(1);
  }
  return p;
}

static uint64_t clock_ms(clockid_t id) {
  struct timespec t;
  clock_gettime(id, &t);
  return (uint64_t)t.tv_sec * 1000 + (uint64_t)t.tv_nsec / 1000000;
}

static int grow(struct buffer *b, uint64_t want) {
  uint64_t n = b->room ? b->room : SMALL;
  if (b->from) {
    memmove(b->data, b->data + b->from, b->to - b->from);
    b->to -= b->from;
    b->from = 0;
  }
  while (n < want) n *= 2;
  if (n == b->room) return 1;
  uint8_t *p = realloc(b->data, n);
  if (!p) return 0;
  b->data = p;
  b->room = n;
  return 1;
}

static void trim(struct buffer *b) {
  if (b->from != b->to) return;
  b->from = b->to = 0;
  if (b->room <= 16 * SMALL) return;
  free(b->data);
  *b = (struct buffer){0};
}

static int flush(int fd, struct buffer *b) {
  if (logging && b->from < b->to) durable_commit(&disk, table[NOW]);
  while (b->from < b->to) {
    ssize_t n = write(fd, b->data + b->from, b->to - b->from);
    if (n < 0) return errno == EAGAIN || errno == EINTR;
    b->from += (uint64_t)n;
  }
  trim(b);
  return 1;
}

static uint64_t effective(void) {
  static uint64_t last, since;
  uint64_t steady = clock_ms(CLOCK_MONOTONIC), real = clock_ms(CLOCK_REALTIME);
  if (!since) {
    last = table[NOW];
    since = steady;
  }
  last += steady - since;
  since = steady;
  if (real > last) last = real;
  return last;
}

static int reset(struct log_store *s, int more) {
  if (more) {
    munmap(session, (PLACE + slots) * 8);
    munmap(memory, bytes + room + pool);
    bytes *= 2;
  }
  if (more || !table) {
    slots = bytes / 40 + 2048;
    room = logging ? bytes * 2 + 4096 : 0;
    session = map((PLACE + slots) * 8);
    table = session + PLACE;
    pool = logging ? 0 : bytes;
    memory = map(bytes + room + pool);
  }
  cache_open(table, slots, seed, bytes);
  kinds_open(table, slots, memory, bytes + room + pool, bytes + room, seed);
  *s = (struct log_store){table, memory, slots, bytes, room};
  return 1;
}

static void keep(void) {
  if (table[LOST]) disk_fail("a change does not fit");
  if (durable_waiting(&disk) > bytes / 4) durable_commit(&disk, table[NOW]);
}

static struct answer call(const uint8_t *data, uint64_t n, struct buffer *out) {
  return session_serve(session, PLACE + slots, memory, bytes + room + pool, data, n,
                       out->data + out->to, out->room - out->to);
}

static int obey(struct client *c, const uint8_t *data, struct answer a) {
  struct buffer *q = &c->queue;
  uint64_t n = a.used;
  if (session[ANSWER] == DROP_QUEUE) {
    q->to = 0;
    trim(q);
  }
  if (session[ANSWER] == ADD_WATCH) {
    data = c->out.data + c->out.to + a.size;
    n = session[LENGTH];
  } else if (session[ANSWER] != ADD_QUEUE) {
    return 1;
  }
  if (q->room - q->to < n && !grow(q, q->to + n)) return 0;
  memcpy(q->data + q->to, data, n);
  q->to += n;
  return 1;
}

static int transact(struct client *c) {
  struct buffer *q = &c->queue, *out = &c->out;
  uint64_t at = 0, length = session[LENGTH];
  while (session[ANSWER] != DROP_QUEUE) {
    struct answer a = call(q->data + at, q->to - at, out);
    out->to += a.size;
    at += a.used;
    if (a.used || a.size) continue;
    if (!grow(out, out->to + table[ROOM])) return 0;
  }
  obey(c, NULL, (struct answer){0, 0});
  c->in.from += length;
  return 1;
}

static uint32_t filled(void) {
  uint32_t n = 0;
  if (pool) memcpy(&n, memory + bytes + room + FILLED, sizeof n);
  return n;
}

static uint32_t seen;

static void resume(int i, int late) {
  struct client *c = &clients[i];
  uint64_t kept[OWN];
  memcpy(kept, session, sizeof kept);
  memcpy(session, c->own, sizeof c->own);
  if (late) session[0] = LATE;
  session[LENGTH] = seen;
  for (;;) {
    struct answer a = call(c->in.data + c->in.from, c->in.to - c->in.from, &c->out);
    if (a.size || a.used) {
      c->out.to += a.size;
      c->in.from += a.used;
      c->held = 0;
      c->again = 1;
      break;
    }
    if (session[ANSWER] == HOLD) break;
    if (grow(&c->out, c->out.to + table[ROOM])) continue;
    c->last = 1;
    break;
  }
  memcpy(c->own, session, sizeof c->own);
  memcpy(session, kept, sizeof kept);
  if (logging) {
    keep();
    c->late = 1;
  } else if (!flush(polls[i].fd, &c->out)) {
    c->last = 1;
  }
  polls[i].events = c->out.to ? POLLOUT : POLLIN;
}

static void wake(void) {
  while (filled() != seen) {
    uint64_t past = 0;
    seen = filled();
    for (;;) {
      int first = 0;
      for (int i = 1; i < count; i++)
        if (clients[i].held > past && (!first || clients[i].held < clients[first].held)) first = i;
      if (!first) break;
      past = clients[first].held;
      resume(first, 0);
    }
  }
}

static int answer(int fd, struct client *c) {
  static uint64_t turns;
  struct buffer *in = &c->in, *out = &c->out;
  while (!c->last && !c->held && in->from < in->to && in->to - in->from >= c->need) {
    if (out->room == out->to && !grow(out, out->room + SMALL)) return 0;
    const uint8_t *data = in->data + in->from;
    struct answer a = call(data, in->to - in->from, out);
    if (session[ANSWER] == READ_QUEUE) {
      if (!transact(c)) return 0;
      if (logging) keep();
      wake();
      continue;
    }
    if (logging) keep();
    if (!obey(c, data, a)) return 0;
    out->to += a.size;
    in->from += a.used;
    c->need = 0;
    if (session[ANSWER] == HOLD) {
      c->held = ++turns;
      c->until = session[LENGTH] ? table[NOW] + session[LENGTH] : 0;
      break;
    }
    if (a.used) {
      wake();
      continue;
    }
    if (a.size) {
      c->last = 1;
    } else if (table[NEED]) {
      c->need = table[NEED];
    } else {
      uint64_t want = table[ROOM];
      if (!flush(fd, out)) return 0;
      if (out->to) return 1;
      if (!grow(out, want)) return 0;
    }
  }
  if (logging) {
    c->late = 1;
    return 1;
  }
  return flush(fd, out);
}

static int serve(int fd, struct client *c) {
  memcpy(session, c->own, sizeof c->own);
  int fine = answer(fd, c);
  memcpy(c->own, session, sizeof c->own);
  return fine;
}

static int turn(int fd, struct client *c, int ready) {
  if (!flush(fd, &c->out)) return 0;
  if (c->out.to) return !(ready & (POLLHUP | POLLERR));
  if (c->last) return 0;
  if (ready & (POLLIN | POLLHUP | POLLERR)) {
    uint64_t have = c->in.to - c->in.from;
    uint64_t want = c->need > have + SMALL / 2 ? c->need : have + SMALL / 2;
    if (c->in.room - c->in.to < want - have && !grow(&c->in, want)) return 0;
    ssize_t n = read(fd, c->in.data + c->in.to, c->in.room - c->in.to);
    if (n > 0) c->in.to += (uint64_t)n;
    else if (n == 0 || (errno != EAGAIN && errno != EINTR)) return 0;
  }
  if (c->held) return 1;
  if (!serve(fd, c)) return 0;
  trim(&c->in);
  return !(c->last && !c->out.to);
}

static void closed(int i) {
  struct client *c = &clients[i];
  close(polls[i].fd);
  free(c->in.data);
  free(c->out.data);
  free(c->queue.data);
  count--;
  *c = clients[count];
  polls[i] = polls[count];
  clients[count] = (struct client){0};
}

static void leave_sockets(void) {
  for (int i = 0; i < count; i++) close(polls[i].fd);
}

static int patience(void) {
  uint64_t least = TICK;
  for (int i = 1; i < count; i++) {
    struct client *c = &clients[i];
    if (c->again) return 0;
    if (!c->held || !c->until) continue;
    uint64_t left = c->until > table[NOW] ? c->until - table[NOW] : 0;
    if (left < least) least = left;
  }
  return (int)least;
}

int main(int argc, char **argv) {
  uint64_t port = 6380, next, passed = 0, least = 64;
  const char *path = NULL;
  int one = 1, evict = 0;
  bytes = (uint64_t)1 << 30;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--port") && i + 1 < argc) port = strtoull(argv[++i], NULL, 10);
    else if (!strcmp(argv[i], "--memory") && i + 1 < argc) bytes = strtoull(argv[++i], NULL, 10) << 20;
    else if (!strcmp(argv[i], "--log") && i + 1 < argc) path = argv[++i];
    else if (!strcmp(argv[i], "--rewrite") && i + 1 < argc) least = strtoull(argv[++i], NULL, 10);
    else if (!strcmp(argv[i], "--evict")) evict = 1;
    else {
      fprintf(stderr, "usage: server [--port N] [--memory MIB] [--evict] [--log PATH] [--rewrite MIB]\n");
      return 2;
    }
  }
  if (!bytes || !port || port > 65535 || getentropy(&seed, sizeof seed)) return 2;
  if (path) {
    logging = 1;
    durable_open(&disk, path, &store, reset);
    disk.forked = leave_sockets;
  } else {
    reset(&store, 0);
  }
  table[EVICT] = (uint64_t)evict;
  table[MOST] = bytes / 4 < UINT32_MAX ? bytes / 4 : UINT32_MAX;
  int door = socket(AF_INET, SOCK_STREAM, 0);
  struct sockaddr_in at = {.sin_family = AF_INET, .sin_port = htons((uint16_t)port)};
  at.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  signal(SIGPIPE, SIG_IGN);
  setsockopt(door, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  if (door < 0 || bind(door, (struct sockaddr *)&at, sizeof at) ||
      listen(door, 511) || fcntl(door, F_SETFL, O_NONBLOCK) ||
      fcntl(door, F_SETFD, FD_CLOEXEC)) {
    perror("listen");
    return 1;
  }
  polls[0] = (struct pollfd){.fd = door, .events = POLLIN};
  next = clock_ms(CLOCK_MONOTONIC) + TICK;
  for (;;) {
    int ready = poll(polls, (nfds_t)count, passed ? 0 : durable_rewriting(&disk) ? 5 : patience());
    table[NOW] = effective();
    for (int i = 1; i < count; i++) {
      struct client *c = &clients[i];
      if (c->held && c->until && c->until <= table[NOW]) resume(i, 1);
      if (c->again) ready = 1;
    }
    uint64_t now = clock_ms(CLOCK_MONOTONIC);
    if (now >= next || passed) {
      passed = !session[7] && cache_sweep(table, slots, memory, bytes + room, SCAN) > SCAN / 4;
      next = now + TICK;
    }
    if (logging) {
      keep();
      if (durable_due(&disk, least << 20)) {
        durable_commit(&disk, table[NOW]);
        durable_rewrite(&disk, &store, table[NOW]);
      }
      durable_step(&disk);
    }
    if (ready <= 0) continue;
    for (int i = count - 1; i > 0; i--) {
      struct client *c = &clients[i];
      if (!polls[i].revents && !c->again) continue;
      c->again = 0;
      if (turn(polls[i].fd, c, polls[i].revents)) {
        polls[i].events = c->out.to ? POLLOUT : POLLIN;
        continue;
      }
      closed(i);
    }
    if (logging) durable_commit(&disk, table[NOW]);
    for (int i = logging ? count - 1 : 0; i > 0; i--) {
      struct client *c = &clients[i];
      if (!c->late) continue;
      c->late = 0;
      if (!flush(polls[i].fd, &c->out) || (c->last && !c->out.to)) {
        closed(i);
        continue;
      }
      polls[i].events = c->out.to ? POLLOUT : POLLIN;
    }
    while (polls[0].revents && count <= CLIENTS) {
      int fd = accept(door, NULL, NULL);
      if (fd < 0) break;
      setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
      fcntl(fd, F_SETFL, O_NONBLOCK);
      fcntl(fd, F_SETFD, FD_CLOEXEC);
      clients[count] = (struct client){0};
      polls[count++] = (struct pollfd){.fd = fd, .events = POLLIN};
    }
  }
}
