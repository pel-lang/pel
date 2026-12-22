#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t validate(const unsigned char *, uint64_t);

int main(void) {
  uint32_t n;
  while (fread(&n, sizeof n, 1, stdin) == 1) {
    unsigned char *text = malloc(n ? n : 1);
    if (!text || fread(text, 1, n, stdin) != n) return 1;
    putchar('0' + (int)validate(text, n));
    free(text);
  }
  return ferror(stdin) || fflush(stdout);
}
