#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t store_set(uint64_t *, uint64_t, uint8_t *, uint64_t,
                          const uint8_t *, uint64_t, const uint8_t *, uint64_t);
extern uint64_t store_get(const uint64_t *, uint64_t, const uint8_t *, uint64_t,
                          const uint8_t *, uint64_t);
extern uint64_t store_del(uint64_t *, uint64_t, const uint8_t *, uint64_t,
                          const uint8_t *, uint64_t);

enum { SLOTS = 16, BYTES = 512, NAMES = 40, MOST = 12 };

struct pair {
  uint32_t used, size;
  uint8_t value[MOST];
};

static uint32_t name(int k, uint8_t *key) {
  uint32_t n = k ? 1 + k % 4 : 0;
  for (uint32_t i = 0; i < n; i++) key[i] = 'a' + (k >> i) % 7;
  if (n) key[0] = 'A' + k;
  return n;
}

static int agree(const uint64_t *t, uint64_t cap, const uint8_t *m,
                 uint64_t len, const uint8_t *key, uint32_t n,
                 const struct pair *want) {
  uint64_t at = store_get(t, cap, m, len, key, n);
  uint32_t kn, vn;
  if (!want->used) return at == 0;
  if (at == 0) return 0;
  memcpy(&kn, m + at, 4);
  memcpy(&vn, m + at + 4, 4);
  return kn == n && vn == want->size && !memcmp(m + at + 8, key, n) &&
         !memcmp(m + at + 8 + n, want->value, vn);
}

int main(void) {
  srand(13);
  for (int round = 0; round < 1500; round++) {
    uint64_t t[SLOTS + 1] = {0}, cap = 1ull << (rand() % 5);
    uint64_t len = 8 + rand() % (BYTES - 8), count = 0;
    uint8_t m[BYTES + 8] = {0}, key[8];
    struct pair all[NAMES] = {0};
    t[cap] = 77;
    memset(m + len, 0x5a, 8);
    for (int step = 0; step < 60; step++) {
      int k = rand() % NAMES;
      uint32_t n = name(k, key), size = rand() % (MOST + 1);
      uint8_t value[MOST];
      for (uint32_t i = 0; i < size; i++) value[i] = rand();
      uint64_t used;
      memcpy(&used, m, 8);
      int room = used + 16 + n + size <= len;
      int fits = room && (all[k].used || count < cap);
      if (rand() % 4 == 0) {
        uint64_t i = store_del(t, cap, m, len, key, n);
        if ((i < cap) != all[k].used || i > cap) return 6;
        if (i < cap && t[i] != 1) return 7;
        all[k].used = 0;
        if (!agree(t, cap, m, len, key, n, &all[k])) return 8;
        continue;
      }
      uint64_t i = store_set(t, cap, m, len, key, n, value, size);
      if ((i < cap) != fits || i > cap) return 1;
      if (fits) {
        if (t[i] != used + 8) return 2;
        count += !all[k].used;
        all[k].used = 1;
        all[k].size = size;
        memcpy(all[k].value, value, size);
      }
      for (int j = 0; j < 8; j++)
        if (m[len + j] != 0x5a || t[cap] != 77) return 3;
      k = rand() % NAMES;
      n = name(k, key);
      if (!agree(t, cap, m, len, key, n, &all[k])) return 4;
    }
    for (int k = 0; k < NAMES; k++) {
      uint32_t n = name(k, key);
      if (!agree(t, cap, m, len, key, n, &all[k])) return 5;
    }
  }
  return 0;
}
