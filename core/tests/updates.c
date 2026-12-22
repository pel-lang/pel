#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t sort(unsigned char *, uint64_t);
extern uint64_t strip(unsigned char *, uint64_t, const unsigned char *,
                      uint64_t);

int main(void) {
  uint32_t n;
  while (fread(&n, sizeof n, 1, stdin) == 1) {
    unsigned char *text = malloc(n + 1);
    unsigned char *copy = malloc(n + 3);
    if (!text || !copy || fread(text, 1, n, stdin) != n) return 1;
    memset(copy, 0xa5, n + 3);
    uint32_t kept = (uint32_t)strip(copy + 1, n + 1, text, n);
    if (kept > n || copy[0] != 0xa5) return 1;
    for (uint32_t i = kept; i < n + 2; i++)
      if (copy[i + 1] != 0xa5) return 1;
    fwrite(&kept, sizeof kept, 1, stdout);
    fwrite(copy + 1, 1, kept, stdout);
    text[n] = 0x5a;
    if (sort(text, n) != n || text[n] != 0x5a) return 1;
    fwrite(text, 1, n, stdout);
    free(copy);
    free(text);
  }
  return ferror(stdin) || fflush(stdout);
}
