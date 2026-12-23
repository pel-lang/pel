#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct pair {
  uint64_t id, count;
};

extern struct pair term_add(uint32_t *, uint64_t, uint32_t *, uint64_t,
                            uint64_t, const uint32_t *, uint64_t);
extern struct pair term_build(uint32_t *, uint64_t, uint32_t *, uint64_t,
                              uint32_t *, uint64_t, uint32_t *, uint64_t);

enum { CAP = 4096, NODES = 2000, MEMO = 65536, STACK = 4096 };
enum { VAR = 3, CONST, BOUND, APP, LAM };
static const uint64_t NONE = UINT32_MAX;

static uint32_t h[CAP + 1], a[NODES * 8 + 1], b[NODES * 8], q[MEMO + 1];
static uint32_t s[STACK + 1];

static int built(uint32_t m, uint32_t p, uint32_t t, uint32_t d, uint32_t r) {
  const uint32_t *x = a + 8 * t, *y = a + 8 * r;
  if (*x == APP)
    return *y == APP && x[3] == y[3] && built(m, p, x[1], d, y[1]) &&
           built(m, p, x[2], d, y[2]);
  if (*x == LAM)
    return *y == LAM && x[1] == y[1] && x[3] == y[3] &&
           built(m, p, x[2], d + 1, y[2]);
  if (m == 0 && t == p)
    return *y == BOUND && y[1] == d && y[2] == 0 && y[3] == a[8 * p + 3];
  if (m == 1 && *x == BOUND && x[1] == d) return r == p;
  return r == t;
}

static int unique(uint64_t n) {
  for (uint64_t i = 0; i < n; i++)
    for (uint64_t j = 0; j < i; j++)
      if (!memcmp(a + 8 * i, a + 8 * j, 16)) return 0;
  return 1;
}

int main(void) {
  srand(29);
  for (int round = 0; round < 300; round++) {
    uint64_t n = 0;
    memset(h, 0, sizeof h);
    memset(q, 0, sizeof q);
    h[CAP] = a[NODES * 8] = q[MEMO] = s[STACK] = 77;
    for (int i = 0; i < 60; i++) {
      uint32_t c[4] = {VAR + rand() % 5, rand() % 4, rand() % 4, rand() % 3};
      if (c[0] >= APP && n > 3) c[2] = n - 1 - rand() % 3;
      if (c[0] == APP && n) c[1] = rand() % n;
      uint32_t low = c[0] == APP ? c[1] > c[2] ? c[1] : c[2] : c[2];
      int fits = c[0] < APP || low < n;
      struct pair got = term_add(h, CAP, a, NODES * 8, n, c, 4);
      if (!fits && got.id != NONE) return 1;
      if (fits && (got.id >= got.count || memcmp(a + 8 * got.id, c, 16)))
        return 2;
      if (got.count > n + 1) return 3;
      n = got.count;
    }
    for (int i = 0; i < 20; i++) {
      uint32_t t = n - 1 - rand() % 8, p = rand() % n, m = rand() % 2;
      memcpy(b, a, n * 32);
      s[0] = t, s[1] = n, s[2] = i, s[3] = m, s[4] = p;
      struct pair got = term_build(h, CAP, a, NODES * 8, q, MEMO, s, STACK);
      if (got.id >= got.count || memcmp(a, b, n * 32)) return 4;
      if (!built(m, p, t, 0, got.id)) return 5;
      n = got.count;
    }
    if (!unique(n)) return 6;
    s[0] = n - 1, s[1] = n, s[2] = 20, s[3] = 0, s[4] = n - 1;
    struct pair got = term_build(h, CAP, a, n * 8, q, 4, s, 5);
    if (got.id != NONE && got.id >= got.count) return 7;
    s[3] = 2;
    if (term_build(h, CAP, a, NODES * 8, q, MEMO, s, STACK).id != NONE)
      return 8;
    if (h[CAP] != 77 || a[NODES * 8] != 77 || q[MEMO] != 77 || s[STACK] != 77)
      return 9;
  }
  return 0;
}
