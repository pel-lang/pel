#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t real_try(uint64_t, uint64_t, uint64_t);

static uint64_t state = 88172645463325252u;

static uint64_t roll(void) {
  state ^= state << 13, state ^= state >> 7, state ^= state << 17;
  return state;
}

static double number(uint64_t x) {
  double y;
  memcpy(&y, &x, 8);
  return y;
}

static uint64_t bits(double x) {
  uint64_t y;
  memcpy(&y, &x, 8);
  return y;
}

static uint64_t any(void) {
  static const uint64_t edges[] = {0, (uint64_t)1 << 63, 0x7ff0000000000000, 0xfff0000000000000,
                                   1, 0x7fefffffffffffff, 0x0010000000000000, 0x3ff0000000000000};
  uint64_t x = roll(), part = x & 0x800fffffffffffff;
  switch (roll() % 8) {
    case 0: return part;
    case 1: return bits((double)(int64_t)(x % 2001) - 1000);
    case 2: return part | (993 + x % 60) << 52;
    case 3: return edges[roll() % 8];
    case 4: return part | (1 + x % 5) << 52;
    default: return x;
  }
}

int main(void) {
  for (int i = 0; i < 10000000; i++) {
    uint64_t x = any(), y = roll() % 16 ? any() : x ^ (uint64_t)1 << 63 ^ (roll() & 7);
    double a = number(x), b = number(y);
    if (isnan(a) || isnan(b)) continue;
    for (int product = 0; product < 2; product++) {
      uint64_t got = real_try((uint64_t)product, x, y);
      volatile double want = product ? a * b : a + b;
      if (isnan(want) ? !isnan(number(got)) : bits(want) != got) {
        fprintf(stderr, "%d %a %a: %a, want %a\n", product, a, b, number(got), want);
        return 1;
      }
    }
  }
  return 0;
}
