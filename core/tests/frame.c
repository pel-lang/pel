#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t pressure(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t tree(const uint32_t *, uint64_t, uint64_t);
extern uint64_t reverse(const uint8_t *, uint64_t, uint8_t *, uint64_t);

static uint64_t step(uint64_t a, uint64_t b) {
  return (a ^ (b >> 7)) * 6364136223846793005u + b;
}

static uint64_t wide(const uint8_t *s, uint64_t n, uint64_t a) {
  uint64_t t = step(a, s[0]);
  for (int i = 0; i < 70; i++) t = step(t, s[69 - i]);
  for (uint64_t i = 0; i < n; i++) t ^= s[i];
  for (int i = 0; i < 70; i++) t += s[i];
  return t;
}

static uint64_t twice(const uint8_t *s, uint64_t n, uint64_t a, uint64_t b,
                      uint64_t c) {
  return (step(wide(s, n, a), a) ^ step(wide(s, n, b), b)) + c;
}

static uint64_t height(const uint32_t *t, uint64_t n, uint64_t at, int left,
                       uint64_t *sum) {
  if (at >= n) return 0;
  if (!left) return 1;
  *sum += at;
  uint64_t a = height(t, n, t[at] & 65535, left - 1, sum);
  uint64_t b = height(t, n, t[at] >> 16, left - 1, sum);
  return (a < b ? b : a) + 1;
}

int main(void) {
  srand(11);
  double kept = 1.0;
  for (int round = 0; round < 2000; round++) {
    uint8_t s[400], out[402], back[400];
    uint32_t t[200];
    uint64_t n = 70 + rand() % 330, a = rand(), b = rand(), c = rand();
    for (int i = 0; i < 400; i++) s[i] = rand();
    kept = kept * 1.5 - 0.25;
    if (kept > 1e6) kept = 1.0;
    double before = kept;
    uint64_t x = step(twice(s, n, a, b, c), a);
    uint64_t y = step(twice(s, n, b, c, a), b);
    if (pressure(s, n, a, b, c) != step(step(x, y), c)) return 1;
    uint32_t m = 1 + rand() % 200;
    for (uint32_t i = 0; i < m; i++) {
      uint32_t l = i + 1 + rand() % (m + 9), r = i + 1 + rand() % (2 * m + 9);
      t[i] = l | r << 16;
    }
    uint32_t deep = m < 60 ? m : 60;
    if (round % 2 == 0)
      for (uint32_t i = 0; i < deep; i++) t[i] = (i + 1) | 9999u << 16;
    else if (m > 30)
      m = 30;
    uint64_t sum = 0, up = height(t, round % 2 ? m : deep, 0, 40, &sum);
    if (tree(t, round % 2 ? m : deep, 0) != sum * 64 + up) return 2;
    uint64_t size = rand() % 400, count[16] = {0}, most = 0;
    memset(out, 0xa5, sizeof out);
    for (uint64_t i = 0; i < size; i++) {
      back[size - 1 - i] = s[i];
      if (++count[s[i] & 15] > most) most = count[s[i] & 15];
    }
    if (reverse(s, size, out + 1, size) != most) return 3;
    if (memcmp(out + 1, back, size) || out[0] != 0xa5 || out[size + 1] != 0xa5)
      return 4;
    if (kept != before) return 5;
  }
  return 0;
}
