#include <stdint.h>

uint64_t main_later(uint64_t, uint64_t);

int main(void) {
  for (uint64_t a = 0; a < 40; a++)
    for (uint64_t b = 0; b < 40; b++)
      if (main_later(a, b) != (a < b ? b : a) + 1) return 1;
  return 0;
}
