#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t find_key(const uint64_t *, uint64_t, const uint8_t *, uint64_t,
                       const uint8_t *, uint64_t);

enum { ROOM = 32, BYTES = 4096 };

static uint64_t hash(const uint8_t *s, uint64_t n) {
  uint64_t h = 14695981039346656037ull;
  for (uint64_t i = 0; i < n; i++) h = (h ^ s[i]) * 1099511628211ull;
  return h;
}

static uint32_t name(uint8_t *key) {
  uint32_t n = rand() % 5;
  for (uint32_t i = 0; i < n; i++) key[i] = 'a' + rand() % 3;
  return n;
}

static uint64_t search(const uint8_t *m, uint64_t used, const uint8_t *key,
                       uint32_t n) {
  for (uint64_t at = 0; at < used;) {
    uint32_t k, v;
    memcpy(&k, m + at, 4);
    memcpy(&v, m + at + 4, 4);
    if (k == n && !memcmp(m + at + 8, key, n)) return at;
    at += 8 + k + v;
  }
  return UINT64_MAX;
}

int main(void) {
  srand(11);
  for (int round = 0; round < 2000; round++) {
    uint64_t cap = 1ull << (rand() % 6), used = 0, t[ROOM] = {0};
    uint64_t count = rand() % (cap + 1);
    uint8_t m[BYTES], key[8];
    for (uint64_t i = 0; i < count; i++) {
      uint32_t n = name(key), v = rand() % 9;
      if (search(m, used, key, n) != UINT64_MAX) continue;
      uint64_t j = hash(key, n) >> 32 & (cap - 1);
      while (t[j]) j = (j + 1) % cap;
      t[j] = used + 1;
      memcpy(m + used, &n, 4);
      memcpy(m + used + 4, &v, 4);
      memcpy(m + used + 8, key, n);
      memset(m + used + 8 + n, '#', v);
      used += 8 + n + v;
    }
    for (int i = 0; i < 40; i++) {
      uint32_t n = name(key);
      if (find_key(t, cap, m, used, key, n) != search(m, used, key, n)) return 1;
    }
  }
  return 0;
}
