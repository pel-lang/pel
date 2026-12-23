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

extern struct answer cache_serve(uint64_t *, uint64_t, uint8_t *, uint64_t,
                                 const uint8_t *, uint64_t, uint8_t *,
                                 uint64_t);
extern uint64_t cache_open(uint64_t *, uint64_t, uint64_t, uint64_t);
extern uint64_t cache_sweep(uint64_t *, uint64_t, uint8_t *, uint64_t,
                            uint64_t);


enum { NOW = 0, EVICT = 12, NEED = 14, ROOM = 15, MOST = 16, LOST = 26 };
enum { CLIENTS = 4096, SMALL = 1 << 16, TICK = 100, SCAN = 20000 };

struct buffer {
  uint8_t *data;
  uint64_t room, from, to;
};

struct client {
  struct buffer in, out;
  uint64_t need;
  int last, late;
};

static struct pollfd polls[CLIENTS + 1];
static struct client clients[CLIENTS + 1];
static uint64_t *table, slots, bytes, room, seed;
static uint8_t *memory;
static struct durable disk;
static struct log_store store;
static int logging;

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
    munmap(table, slots * 8);
    munmap(memory, bytes + room);
    bytes *= 2;
  }
  if (more || !table) {
    slots = bytes / 40 + 2048;
    room = logging ? bytes * 2 + 4096 : 0;
    table = map(slots * 8);
    memory = map(bytes + room);
  }
  cache_open(table, slots, seed, bytes);
  *s = (struct log_store){table, memory, slots, bytes, room};
  return 1;
}

static void keep(void) {
  if (table[LOST]) disk_fail("a change does not fit");
  if (durable_waiting(&disk) > bytes / 4) durable_commit(&disk, table[NOW]);
}

static int serve(int fd, struct client *c) {
  struct buffer *in = &c->in, *out = &c->out;
  while (!c->last && in->from < in->to && in->to - in->from >= c->need) {
    if (out->room == out->to && !grow(out, out->room + SMALL)) return 0;
    struct answer a = cache_serve(table, slots, memory, bytes + room,
                                  in->data + in->from, in->to - in->from,
                                  out->data + out->to, out->room - out->to);
    if (logging) keep();
    out->to += a.size;
    in->from += a.used;
    c->need = 0;
    if (a.used) continue;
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
  if (!serve(fd, c)) return 0;
  trim(&c->in);
  return !(c->last && !c->out.to);
}

static int count = 1;

static void closed(int i) {
  struct client *c = &clients[i];
  close(polls[i].fd);
  free(c->in.data);
  free(c->out.data);
  count--;
  *c = clients[count];
  polls[i] = polls[count];
  clients[count] = (struct client){0};
}

static void leave_sockets(void) {
  for (int i = 0; i < count; i++) close(polls[i].fd);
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
  table[MOST] = bytes / 4;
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
    int ready = poll(polls, (nfds_t)count, passed ? 0 : durable_rewriting(&disk) ? 5 : TICK);
    table[NOW] = effective();
    uint64_t now = clock_ms(CLOCK_MONOTONIC);
    if (now >= next || passed) {
      passed = cache_sweep(table, slots, memory, bytes + room, SCAN) > SCAN / 4;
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
      if (!polls[i].revents) continue;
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
