#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t packet(unsigned char *, uint64_t, const unsigned char *,
                       uint64_t);

int main(void) {
  uint32_t n;
  while (fread(&n, sizeof n, 1, stdin) == 1) {
    unsigned char *body = malloc(n + 1);
    unsigned char *out = malloc(n + 14);
    if (!body || !out || fread(body, 1, n, stdin) != n) return 1;
    memset(out, 0xa5, n + 14);
    if (packet(out, n + 13, body, n) != n + 10) return 1;
    for (uint32_t i = 0; i < 4; i++)
      if (out[n + 10 + i] != 0xa5) return 1;
    fwrite(out, 1, n + 10, stdout);
    free(out);
    free(body);
  }
  return ferror(stdin) || fflush(stdout);
}
