#include <stdint.h>
#include <string.h>

uint64_t far(uint8_t *m, uint64_t n, uint8_t *x, uint64_t k, uint64_t i);
uint64_t eight(uint8_t *a, uint64_t n, uint8_t *b, uint64_t k, uint8_t *c,
               uint64_t l, uint64_t i, uint64_t j);

uint64_t arrays(uint8_t *a, uint64_t n, uint8_t *b, uint64_t k, uint8_t *c,
                uint64_t l, uint64_t i, uint64_t j);

static const uint8_t ones[] = {1, 2, 3, 4}, twos[] = {5, 6, 7, 8, 9};
static const uint32_t fours[] = {10, 20, 30};

int main(void) {
  for (uint64_t i = 0; i < 4; i++) {
    uint8_t m[64], x[8], want[64], line[8];
    memset(m, 200, sizeof m);
    memset(x, 201, sizeof x);
    memcpy(want, m, sizeof m);
    memcpy(line, x, sizeof x);
    want[i] = ones[i];
    want[8 + i] = 1;
    want[16 + i] = 2;
    want[24 + i] = 3;
    line[i] = twos[i];
    if (far(m, 64, x, 8, i) != i + 8)
      return 1;
    if (memcmp(m, want, sizeof m) || memcmp(x, line, sizeof x))
      return 2;
  }
  for (uint64_t i = 0; i < 3; i++) {
    uint8_t a[5] = {0}, b[4] = {0}, c[3] = {0};
    if (eight(a, 5, b, 4, c, 3, i, 77) != ones[i] + fours[i])
      return 3;
    if (a[i] != twos[i] || b[i] != 1 || c[i] != 2)
      return 4;
    if (arrays(a, 5, b, 4, c, 3, i, 77) != 6)
      return 5;
  }
  return 0;
}
