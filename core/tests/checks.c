#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint64_t checks(uint8_t *, uint64_t, uint32_t *, uint64_t, uint64_t, uint64_t, uint64_t);

int main(int count, char **given) {
  uint8_t s[8] = {7, 1, 2, 3, 4, 5, 6, 7};
  uint32_t w[4] = {0};
  uint64_t n[3] = {0};
  for (int k = 1; k < count && k < 4; k++) n[k - 1] = strtoull(given[k], 0, 10);
  printf("%llu\n", (unsigned long long)checks(s, 8, w, 4, n[0], n[1], n[2]));
  return 0;
}
