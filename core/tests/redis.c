#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct answer {
  uint64_t size, used;
};

extern struct answer redis_serve(uint64_t *, uint64_t, uint8_t *, uint64_t,
                                 const uint8_t *, uint64_t, uint8_t *,
                                 uint64_t);

enum { SLOTS = 32, BYTES = 4096, NAMES = 24, MOST = 40, ROOM = 128 };

struct pair {
  uint32_t used, size;
  uint8_t value[MOST];
};

static uint64_t table[SLOTS];
static uint8_t memory[BYTES], request[512], reply[ROOM + 16];
static struct pair model[NAMES];

static void check(int good) {
  if (!good) abort();
}

static uint32_t name(int k, uint8_t *key) {
  uint32_t n = k ? 1 + k % 12 : 0;
  for (uint32_t i = 0; i < n; i++) key[i] = 'a' + (k >> (i % 5)) % 7;
  if (n) key[0] = 'A' + k;
  return n;
}

static uint32_t put(uint32_t at, const void *bytes, uint32_t n) {
  at += (uint32_t)sprintf((char *)request + at, "$%u\r\n", n);
  memcpy(request + at, bytes, n);
  memcpy(request + at + n, "\r\n", 2);
  return at + n + 2;
}

static struct answer serve(uint32_t len, uint64_t room) {
  uint8_t *copy = malloc(len ? len : 1);
  check(copy != NULL);
  memcpy(copy, request, len);
  memset(reply, 0xa5, sizeof reply);
  struct answer a =
      redis_serve(table, SLOTS, memory, BYTES, copy, len, reply, room);
  for (uint32_t i = 0; i < 16; i++) check(reply[room + i] == 0xa5);
  check(!memcmp(copy, request, len));
  free(copy);
  check(a.size <= room && a.used <= len);
  return a;
}

static int says(struct answer a, const char *text) {
  return a.size == strlen(text) && !memcmp(reply, text, a.size);
}

static void broken(const char *text) {
  uint32_t n = (uint32_t)strlen(text);
  memcpy(request, text, n);
  struct answer a = serve(n, ROOM);
  check(a.size == 0 && a.used == 0);
}

static void plain(const char *text, const char *want) {
  uint32_t n = (uint32_t)strlen(text);
  memcpy(request, text, n);
  struct answer a = serve(n, ROOM);
  check(a.used == n && says(a, want));
}

int main(void) {
  static const char *verbs[] = {"GET", "SET", "DEL", "EXISTS"};
  static const char *small[] = {"get", "Set", "dEl", "exists"};
  uint32_t seed = 7, full = 0, hit = 0;
  broken("");
  broken("PING\r\n");
  broken("*1\r\n$4\r\nPING\r");
  broken("*1\r\n$4\r\nPINGxx");
  broken("*x\r\n$4\r\nPING\r\n");
  broken("*1\r\n+4\r\nPING\r\n");
  broken("*2\r\n$3\r\nGET\r\n$99999999999999999999\r\na\r\n");
  plain("*1\r\n$4\r\nPING\r\n", "+PONG\r\n");
  plain("*1\r\n$4\r\nping\r\n", "+PONG\r\n");
  broken("*-1\r");
  broken("*-0\r\n");
  broken("*-01\r\n");
  broken("*-1x\n");
  broken("*-9999999999\r\n");
  plain("*-1\r\n", "");
  plain("*-999999999\r\n", "");
  plain("*0\r\n", "-ERR unknown command  \r\n");
  plain("*1\r\n$4\r\nPINK\r\n", "-ERR unknown command  \r\n");
  plain("*1\r\n$3\r\nGET\r\n", "-ERR unknown command  \r\n");
  for (int round = 0; round < 60000; round++) {
    seed = seed * 1103515245 + 12345;
    uint32_t dice = seed >> 8;
    int verb = (int)(dice % 4), k = (int)(dice / 4 % NAMES);
    uint32_t args = verb == 1 ? 3 : 2, size = dice / 97 % MOST;
    uint8_t key[16], value[MOST];
    uint32_t n = name(k, key);
    for (uint32_t i = 0; i < size; i++) value[i] = (uint8_t)(dice >> (i % 17));
    const char *word = round % 3 ? verbs[verb] : small[verb];
    uint32_t len = (uint32_t)sprintf((char *)request, "*%u\r\n", args);
    len = put(len, word, (uint32_t)strlen(word));
    len = put(len, key, n);
    if (verb == 1) len = put(len, value, size);
    if (round % 50 == 0) {
      uint64_t t[SLOTS];
      uint8_t m[BYTES];
      memcpy(t, table, sizeof t);
      memcpy(m, memory, sizeof m);
      for (uint32_t cut = 0; cut < len; cut++) {
        struct answer a = serve(cut, ROOM);
        check(a.size == 0 && a.used == 0);
      }
      check(!memcmp(t, table, sizeof t) && !memcmp(m, memory, sizeof m));
    }
    uint32_t more = round % 5;
    memset(request + len, '*', more);
    struct answer a = serve(len + more, ROOM);
    check(a.used == len);
    struct pair *own = &model[k];
    if (verb == 0) {
      char want[ROOM];
      if (!own->used) {
        check(says(a, "$-1\r\n"));
      } else {
        int from = sprintf(want, "$%u\r\n", own->size);
        memcpy(want + from, own->value, own->size);
        memcpy(want + from + own->size, "\r\n", 2);
        check(a.size == (uint64_t)from + own->size + 2);
        check(!memcmp(reply, want, a.size));
        hit++;
      }
    } else if (verb == 1 && reply[0] == '+') {
      check(says(a, "+OK\r\n"));
      own->used = 1;
      own->size = size;
      memcpy(own->value, value, size);
    } else if (verb == 1) {
      check(reply[0] == '-');
      memset(table, 0, sizeof table);
      memset(memory, 0, sizeof memory);
      memset(model, 0, sizeof model);
      full++;
    } else {
      check(says(a, own->used ? ":1\r\n" : ":0\r\n"));
      if (verb == 2) own->used = 0;
    }
  }
  check(full > 10 && hit > 1000);
  return 0;
}
