#include <stdint.h>
#include <stdlib.h>

enum { TVAR, TAPP, FUN, CONST = 4, BOUND, APP, LAM, NIL, TARG = 17, DEEP = 200 };

extern uint64_t cover(const uint32_t *, uint64_t, uint64_t, uint64_t);

static uint32_t a[256];
static uint64_t n;

static uint64_t at(uint64_t i, int k) {
  return i < n && i * 4 + k < n ? a[i * 4 + k] : NIL;
}

static int occurs(uint64_t t, uint64_t g, int left) {
  if (!left) return 0;
  if (t == g) return 1;
  uint64_t k = at(g, 0);
  if (k == TAPP) return occurs(t, at(g, 2), left - 1);
  if (k != TARG && k != FUN) return 0;
  return occurs(t, at(g, 1), left - 1) || occurs(t, at(g, 2), left - 1);
}

static int covered(uint64_t t, uint64_t g, int left) {
  if (!left) return 0;
  uint64_t k = at(t, 0);
  if (k == NIL) return 1;
  if (k == TVAR) return occurs(t, g, DEEP);
  if (k == TAPP) return covered(at(t, 2), g, left - 1);
  if (k == TARG || k == FUN || k == APP)
    return covered(at(t, 1), g, left - 1) && covered(at(t, 2), g, left - 1);
  if (k == LAM)
    return covered(at(t, 3), g, left - 1) && covered(at(t, 2), g, left - 1);
  return k >= CONST && k <= BOUND && covered(at(t, 3), g, left - 1);
}

int main(void) {
  const uint32_t kinds[] = {TVAR, TAPP, FUN, CONST, BOUND, APP, LAM, NIL, TARG, 9};
  int yes = 0;
  srand(7);
  for (int round = 0; round < 20000; round++) {
    uint32_t nodes = 1 + rand() % 8;
    n = nodes * 4 - rand() % 4;
    for (uint32_t i = 0; i < nodes; i++) {
      a[4 * i] = i < 2 ? (i ? NIL : TVAR) : kinds[rand() % (rand() % 8 ? 9 : 10)];
      for (int k = 1; k < 4; k++) a[4 * i + k] = i ? rand() % i : 1;
    }
    uint64_t t = rand() % (nodes + 1), g = rand() % (nodes + 1);
    int want = covered(t, g, DEEP);
    if (cover(a, n, t, g) != (uint64_t)want) return 1;
    yes += want;
  }
  return yes > 1000 && yes < 19000 ? 0 : 2;
}
