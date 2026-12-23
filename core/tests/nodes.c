#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct node {
  uint32_t kind, left, right, slot;
};

extern uint64_t intern(uint32_t *, uint64_t, struct node *, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t);

enum { CAP = 64, ROOM = 48 };

int main(void) {
  for (int round = 0; round < 500; round++) {
    srand(round);
    uint32_t h[CAP] = {0};
    struct node a[ROOM + 1], old[ROOM + 1];
    memset(a, 0x5a, sizeof a);
    uint64_t n = 0;
    for (int step = 0; step < 200; step++) {
      uint32_t k = rand() % 4, x = rand() % 5, y = rand() % 6, at = 0;
      if (round & 1) x += 4294967290u;
      while (at < n && !(a[at].kind == k && a[at].left == x && a[at].right == y))
        at++;
      memcpy(old, a, sizeof a);
      uint64_t got = intern(h, CAP, a, ROOM, n, k, x, y);
      if (at == n && n == ROOM) at = UINT32_MAX;
      if (got != at) return 1;
      if (got == n && n < ROOM) {
        if (a[n].kind != k || a[n].left != x || a[n].right != y) return 2;
        if (h[a[n].slot] != n + 1) return 3;
        old[n] = a[n];
        n++;
      }
      if (memcmp(old, a, sizeof a)) return 4;
    }
  }
  return 0;
}
