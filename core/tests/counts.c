#include <stdint.h>

struct pair {
  uint64_t lead, tail;
};

extern struct pair counts(uint64_t, uint64_t);

int main(void) {
  uint64_t s = 88172645463325252u;
  for (int k = 0; k < 1000000; k++) {
    uint64_t v[2];
    for (int j = 0; j < 2; j++) {
      s ^= s << 13;
      s ^= s >> 7;
      s ^= s << 17;
      v[j] = k % 97 == j ? 0 : j ? s << (s >> 58) : s >> (s >> 58);
    }
    struct pair r = counts(v[0], v[1]);
    uint64_t lead = v[0] ? (uint64_t)__builtin_clzll(v[0]) : 64;
    uint64_t tail = v[1] ? (uint64_t)__builtin_ctzll(v[1]) : 64;
    if (r.lead != lead || r.tail != tail) return 1;
  }
  return 0;
}
