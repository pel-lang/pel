#include <stdint.h>
#include <string.h>

extern uint64_t own(uint8_t *, uint64_t, uint8_t *, uint64_t, uint8_t *, uint64_t, uint64_t,
                    uint64_t);

int main(void) {
  for (unsigned i = 0; i < 5; i++)
    for (unsigned x = 0; x < 256; x++) {
      uint8_t a[6], b[6], c[6];
      memset(a, 77, 6), memset(b, 77, 6), memset(c, 77, 6);
      unsigned sum = 2 * i + 1 + (2 + 3 + 4 + 5 + 6 + 7) * (i + 1), more = 5;
      if (x == 12 || x == 18 || x == 24) more = x / 6 - 2;
      if (x % 2 && x < 10) more = x / 2;
      if (own(a, 5, b, 5, c, 5, i, x) != sum + more) return 1;
      for (unsigned k = 0; k < 5; k++) {
        if (a[k] != 5 * (k + 1)) return 2;
        if (b[k] != (k == i ? 2 * i + 1 : 77) || c[k] != (k == i ? 7 * (i + 1) : 77)) return 3;
      }
      if (a[5] != 77 || b[5] != 77 || c[5] != 77) return 4;
    }
  return 0;
}
