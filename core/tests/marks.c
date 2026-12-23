#include <stdint.h>

extern uint64_t marks(uint8_t *, uint64_t, uint64_t, uint64_t);

int main(void) {
  static const int days[] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
  uint8_t out[3] = {7, 7, 7};
  for (int k = 0; k <= 12; k++)
    for (int j = 0; j < 4; j++) {
      uint64_t sum = 1u << j;
      for (int i = k; i < 12; i++) sum += days[i];
      if (marks(out + 1, 1, k, j) != sum) return 1;
      if (out[0] != 7 || out[1] != 1 << j || out[2] != 7) return 2;
    }
  return 0;
}
