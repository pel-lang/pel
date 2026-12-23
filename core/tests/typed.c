#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t order(uint16_t *, uint64_t);
extern uint64_t total32(const uint32_t *, uint64_t);
extern uint64_t copy64(uint64_t *, uint64_t, const uint64_t *, uint64_t);
extern uint64_t split32(uint32_t *, uint64_t, uint64_t);

enum { MOST = 40, TAIL = 3 };

static int compare(const void *a, const void *b) {
  return *(const uint16_t *)a - *(const uint16_t *)b;
}

int main(void) {
  srand(5);
  for (int round = 0; round < 4000; round++) {
    uint64_t n = rand() % (MOST + 1), extra = rand() % TAIL, sum = 0;
    uint16_t a[MOST + TAIL], b[MOST + TAIL];
    uint32_t w[MOST + TAIL];
    uint64_t from[MOST + TAIL], to[MOST + TAIL], old[MOST + TAIL];
    for (int i = 0; i < MOST + TAIL; i++) {
      a[i] = b[i] = rand() % 3 ? rand() : rand() % 4;
      w[i] = (uint32_t)rand() * 5u;
      from[i] = (uint64_t)rand() * 0x100000003ull;
      to[i] = old[i] = ~from[i];
    }
    for (uint64_t i = 0; i < n; i++) sum += w[i];
    if (total32(w, n) != sum) return 1;
    qsort(b, n, sizeof *b, compare);
    if (order(a, n) != 0 || memcmp(a, b, sizeof a)) return 2;
    if (copy64(to, n + extra, from, n) != n) return 3;
    if (memcmp(to, from, n * 8)) return 4;
    if (memcmp(to + n, old + n, (MOST + TAIL - n) * 8)) return 5;
    uint64_t mid = n ? rand() % (n + 1) : 0;
    uint32_t guard = w[n];
    if (split32(w, n, mid) != mid || w[n] != guard) return 6;
    for (uint64_t i = 0; i < n; i++)
      if (w[i] != (i < mid ? 1u : 2u)) return 7;
  }
  return 0;
}
