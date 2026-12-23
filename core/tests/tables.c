#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint64_t encode(const uint8_t *, uint64_t, uint8_t *, uint64_t);
uint64_t day(uint64_t, uint64_t);
uint64_t scan(const uint8_t *, uint64_t);

int main(void) {
  static const int before[] = {0,   31,  59,  90,  120, 151,
                               181, 212, 243, 273, 304, 334};
  uint8_t src[256], out[512];
  char text[3];
  for (int i = 0; i < 256; i++) src[i] = (uint8_t)i;
  if (encode(src, 256, out, 512) != 512) return 1;
  for (int i = 0; i < 256; i++) {
    snprintf(text, sizeof text, "%02x", i);
    if (memcmp(text, out + 2 * i, 2) != 0) return 2;
  }
  for (int m = 1; m <= 12; m++)
    for (int d = 0; d <= 31; d++)
      if (day(m, d) != (uint64_t)(before[m - 1] + d)) return 3;
  for (int c = 0; c < 256; c++) {
    uint8_t two[2] = {(uint8_t)c, 'x'};
    int hex = c != 0 && strchr("0123456789abcdefABCDEF", c) != NULL;
    if (scan(two, 2) != (uint64_t)hex) return 4;
  }
  return 0;
}
