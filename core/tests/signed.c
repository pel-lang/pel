#include <stddef.h>
#include <stdint.h>

struct pair {
  int64_t first, second;
};

extern struct pair sums(int64_t, int64_t);
extern struct pair products(int64_t, int64_t);
extern struct pair parts(int64_t, int64_t);
extern struct pair hundreds(int64_t);
extern struct pair order(int64_t, int64_t);
extern struct pair answers(int64_t, int64_t);
extern struct pair wraps(int64_t, int64_t);
extern struct pair shifts(int64_t, uint64_t);
extern int64_t spread(int64_t);
extern struct pair casts(int64_t);
extern int64_t clamp(int64_t);
extern int64_t total(const int32_t *, size_t);
extern size_t signs(int8_t *, size_t, const int16_t *, size_t);

static const int64_t edges[] = {
    0, 1, 2, 3, 5, 99, 100, 101, 127, 128, 255, 256, 500, 501, 32767, 32768,
    65535, 65536, 0x1000000, INT32_MAX, 0x80000000, UINT32_MAX, 0x100000000,
    INT64_MAX - 1, INT64_MAX, INT64_MIN, INT64_MIN + 1, 0x0102030405060708};

static int differ(struct pair r, int64_t first, int64_t second) {
  return r.first != first || r.second != second;
}

static int test(int64_t a, int64_t b) {
  int64_t x = (int32_t)a, y = (int32_t)b;
  uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
  if (differ(sums(x, y), x + y, x - y)) return 1;
  if (differ(products(x, y), x * y, x * y >> 16)) return 2;
  if (b != 0 && !(a == INT64_MIN && b == -1))
    if (differ(parts(a, b), a / b, a % b)) return 3;
  if (differ(hundreds(a), a / 100, a % 100)) return 4;
  if (differ(order(a, b), a < b ? a : b, (a > b) - (a < b))) return 5;
  if (differ(answers(a, b), a < b, a >= -3)) return 6;
  if (differ(wraps(a, b), (int64_t)(ua + ub), (int64_t)(ua * ub - ub + ua)))
    return 7;
  if (differ(shifts(a, ub % 64), a >> ub % 64, a >> 7)) return 8;
  if (spread(a) != (a < 0 ? -1 : 0)) return 11;
  if (differ(casts(a), (int8_t)a, (int16_t)a ^ (int32_t)a)) return 9;
  if (clamp(a) != (a < -500 ? -500 : a > 500 ? 500 : a)) return 10;
  return 0;
}

int main(void) {
  const int count = sizeof edges / sizeof *edges;
  for (int i = 0; i < 2 * count; i++) {
    for (int j = 0; j < 2 * count; j++) {
      uint64_t a = (uint64_t)edges[i / 2], b = (uint64_t)edges[j / 2];
      int bad = test((int64_t)(i % 2 ? -a : a), (int64_t)(j % 2 ? -b : b));
      if (bad) return bad;
    }
  }
  static int32_t words[1000];
  static int16_t from[1000];
  static int8_t to[1001];
  uint64_t s = 88172645463325252u;
  for (int k = 0; k < 1000000; k++) {
    int64_t v[2];
    for (int j = 0; j < 2; j++) {
      s ^= s << 13;
      s ^= s >> 7;
      s ^= s << 17;
      v[j] = (int64_t)(s << (s >> 58)) >> (s >> 52 & 63);
    }
    int bad = test(v[0], v[1]);
    if (bad) return bad + 20;
    words[k % 1000] = (int32_t)s;
    from[k % 1000] = k % 7 ? (int16_t)(s >> 32) : 0;
  }
  words[0] = INT32_MIN;
  words[1] = INT32_MAX;
  to[1000] = 77;
  int64_t sum = 0;
  for (size_t n = 0; n <= 1000; n++) {
    if (total(words, n) != sum) return 40;
    if (n < 1000) sum += words[n];
  }
  if (signs(to, 1000, from, 1000) != 1000 || to[1000] != 77) return 41;
  for (int k = 0; k < 1000; k++)
    if (to[k] != (from[k] > 0) - (from[k] < 0)) return 42;
  return 0;
}
