#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t parse(unsigned char *, uint64_t, const unsigned char *,
                      uint64_t);

int main(void) {
  uint32_t n;
  while (fread(&n, sizeof n, 1, stdin) == 1) {
    unsigned char *text = malloc(n + 1);
    uint32_t *tape = malloc(4 * (size_t)n + 4);
    if (!text || !tape || fread(text, 1, n, stdin) != n) return 1;
    tape[n] = 0xa5a5a5a5;
    uint64_t count = parse((unsigned char *)tape, 4 * (uint64_t)n, text, n);
    if (tape[n] != 0xa5a5a5a5) return 1;
    fwrite(&count, sizeof count, 1, stdout);
    if (count <= n) fwrite(tape, 4, count, stdout);
    free(tape);
    free(text);
  }
  return ferror(stdin) || fflush(stdout);
}
