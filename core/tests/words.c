#include <stdint.h>

struct pair {
  uint64_t first, second;
};

extern uint64_t away(uint64_t, uint64_t);
extern uint64_t near(uint64_t);
extern struct pair flip(uint64_t, uint64_t);
extern struct pair wide(uint64_t, uint64_t, uint64_t);
extern struct pair turned(uint64_t, uint64_t);

static const uint64_t edges[] = {
    0, 1, 2, 4094, 4095, 4096, 255, 256, INT64_MAX, (uint64_t)INT64_MIN,
    (uint64_t)INT64_MIN + 1, UINT64_MAX - 1, UINT64_MAX, 0x0102030405060708u};

static int test(uint64_t a, uint64_t b) {
  if (away(a, b) != a - b || near(a) != a - 4095) return 1;
  struct pair r = flip(a, b);
  if (r.first != ~a || r.second != -b) return 2;
  uint64_t high = a % 1000000;
  unsigned __int128 sum = ((unsigned __int128)high << 64 | a) + b;
  r = wide(a, high, b);
  if (r.first != (uint64_t)sum || r.second != (uint64_t)(sum >> 64)) return 3;
  r = turned(a, b);
  if (r.first != __builtin_bswap64(a) || r.second != (a + b < a)) return 4;
  return 0;
}

int main(void) {
  const int count = sizeof edges / sizeof *edges;
  for (int i = 0; i < count; i++) {
    for (int j = 0; j < count; j++) {
      int bad = test(edges[i], edges[j]);
      if (bad) return bad;
    }
  }
  uint64_t s = 88172645463325252u;
  for (int k = 0; k < 1000000; k++) {
    uint64_t v[2];
    for (int j = 0; j < 2; j++) {
      s ^= s << 13;
      s ^= s >> 7;
      s ^= s << 17;
      v[j] = s >> (s >> 58);
    }
    int bad = test(v[0], v[1]);
    if (bad) return bad + 10;
  }
  return 0;
}
