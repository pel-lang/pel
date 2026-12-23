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
#include <sys/socket.h>
#include <unistd.h>

struct answer {
  uint64_t size, used;
};

extern struct answer redis_serve(uint64_t *, uint64_t, uint8_t *, uint64_t,
                                 const uint8_t *, uint64_t, uint8_t *,
                                 uint64_t);

enum { CLIENTS = 1024, INPUT = 1 << 18, OUTPUT = 1 << 19 };

struct client {
  uint32_t have, from, to;
  uint8_t *in, *out;
};

static struct pollfd polls[CLIENTS + 1];
static struct client clients[CLIENTS + 1];

static void *map(size_t n) {
  void *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap");
    exit(1);
  }
  return p;
}

static int flush(int fd, struct client *c) {
  while (c->from < c->to) {
    ssize_t n = write(fd, c->out + c->from, c->to - c->from);
    if (n < 0) return errno == EAGAIN || errno == EINTR;
    c->from += (uint32_t)n;
  }
  c->from = c->to = 0;
  return 1;
}

int main(int argc, char **argv) {
  uint16_t port = argc > 1 ? (uint16_t)atoi(argv[1]) : 6380;
  uint64_t slots = 1 << 20, bytes = (uint64_t)1 << 30;
  uint64_t *table = map(slots * 8);
  uint8_t *memory = map(bytes);
  int one = 1, count = 1, door = socket(AF_INET, SOCK_STREAM, 0);
  struct sockaddr_in at = {.sin_family = AF_INET, .sin_port = htons(port)};
  at.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  signal(SIGPIPE, SIG_IGN);
  setsockopt(door, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  if (door < 0 || bind(door, (struct sockaddr *)&at, sizeof at) ||
      listen(door, 128) || fcntl(door, F_SETFL, O_NONBLOCK)) {
    perror("listen");
    return 1;
  }
  polls[0] = (struct pollfd){.fd = door, .events = POLLIN};
  for (;;) {
    if (poll(polls, (nfds_t)count, -1) < 0) continue;
    for (int i = count - 1; i > 0; i--) {
      struct client *c = &clients[i];
      int fd = polls[i].fd, open = 1;
      if (!polls[i].revents) continue;
      if (c->to) open = flush(fd, c);
      if (open && !c->to) {
        ssize_t n = read(fd, c->in + c->have, INPUT - c->have);
        if (n > 0) c->have += (uint32_t)n;
        else if (n == 0 || (errno != EAGAIN && errno != EINTR)) open = 0;
      }
      uint32_t done = 0;
      while (open && OUTPUT - c->to >= INPUT + 32) {
        struct answer a = redis_serve(table, slots, memory, bytes, c->in + done,
                                      c->have - done, c->out + c->to,
                                      OUTPUT - c->to);
        if (!a.used) break;
        done += (uint32_t)a.used;
        c->to += (uint32_t)a.size;
        if (OUTPUT - c->to < INPUT + 32) open = flush(fd, c);
      }
      c->have -= done;
      memmove(c->in, c->in + done, c->have);
      if (c->have == INPUT && !c->to) open = 0;
      if (open) open = flush(fd, c);
      polls[i].events = c->to ? POLLOUT : POLLIN;
      if (!open) {
        struct client old = *c;
        close(fd);
        count--;
        *c = clients[count];
        polls[i] = polls[count];
        clients[count] = old;
      }
    }
    if (polls[0].revents && count <= CLIENTS) {
      int fd = accept(door, NULL, NULL);
      if (fd < 0) continue;
      setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
      fcntl(fd, F_SETFL, O_NONBLOCK);
      struct client *c = &clients[count];
      if (!c->in) c->in = malloc(INPUT);
      if (!c->out) c->out = malloc(OUTPUT);
      if (!c->in || !c->out) {
        close(fd);
        continue;
      }
      c->have = c->from = c->to = 0;
      polls[count++] = (struct pollfd){.fd = fd, .events = POLLIN};
    }
  }
}
