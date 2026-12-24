#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct answer {
  uint64_t code, at;
};

extern struct answer json_read(uint64_t *, uint64_t, unsigned char *, uint64_t,
                               const unsigned char *, uint64_t);

enum { MOST = 1 << 25 };

static unsigned char *region(void) {
  size_t page = (size_t)getpagesize();
  unsigned char *base = mmap(NULL, MOST + 2 * page, PROT_NONE,
                             MAP_PRIVATE | MAP_ANON, -1, 0);
  if (base == MAP_FAILED ||
      mprotect(base + page, MOST, PROT_READ | PROT_WRITE)) exit(2);
  return base + page;
}

int main(int argc, char **argv) {
  size_t spare = argc > 1 ? strtoul(argv[1], NULL, 10) : 200;
  unsigned char *text = region(), *out = region(), *tape = region();
  uint32_t n;
  while (fread(&n, sizeof n, 1, stdin) == 1) {
    if (spare > 200 || n > MOST / 8 - 200) return 1;
    size_t words = (size_t)n + spare;
    struct answer last = {0, 0};
    for (int side = 0; side < 2; side++) {
      unsigned char *s = side ? text : text + MOST - n;
      if (side) memcpy(s, text + MOST - n, n);
      else if (fread(s, 1, n, stdin) != n) return 1;
      unsigned char *o = side ? out : out + MOST - n;
      uint64_t *t = (uint64_t *)(side ? tape : tape + MOST - 8 * words);
      memset(t, 0xa5, 8 * words);
      memset(o, 0xa5, n);
      if (mprotect(text, MOST, PROT_READ)) return 1;
      struct answer r = json_read(t, words, o, n, s, n);
      if (mprotect(text, MOST, PROT_READ | PROT_WRITE)) return 1;
      if (side) {
        if (r.code != last.code || r.at != last.at) return 1;
        continue;
      }
      last = r;
      fwrite(&r, sizeof r, 1, stdout);
      if (r.code) continue;
      if (r.at > words || t[0] != r.at || t[1] > n) return 1;
      fwrite(t, 8, r.at, stdout);
      fwrite(o, 1, t[1], stdout);
    }
  }
  return ferror(stdin) || fflush(stdout);
}
