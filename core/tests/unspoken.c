#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint8_t B;
uint64_t copy_free(B *, uint64_t, const B *, uint64_t, uint64_t);
uint64_t copy_still(B *, uint64_t, const B *, uint64_t, uint64_t);
uint64_t halves(uint16_t *, uint64_t, const uint16_t *, uint64_t, uint64_t);

static size_t page;

static B *room(void) {
  B *p = mmap(0, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED || mprotect(p + page, page, PROT_READ | PROT_WRITE)) exit(2);
  return p + page;
}

static uint64_t plain(B *out, const B *s, uint64_t n, uint64_t x, int kind) {
  for (uint64_t i = 0; i < n; i++) {
    if (kind < 2) {
      if (s[i] == x) return i;
      out[i] = s[i];
    } else {
      uint16_t v;
      memcpy(&v, s + 2 * i, 2);
      if (v > x) return i;
      memcpy(out + 2 * i, &v, 2);
    }
  }
  return n;
}

int main(void) {
  page = (size_t)getpagesize();
  B *s0 = room(), *out0 = room(), want[400], old[400];
  long loose = 0;
  srandom(7);
  for (int turn = 0; turn < 200000; turn++) {
    int kind = turn % 3, size = kind == 2 ? 2 : 1, end = turn / 3 % 2;
    uint64_t n = (uint64_t)random() % 90, more = (uint64_t)random() % 20;
    uint64_t in = n * size, all = (n + more) * size, x = kind == 2 ? 65000 : 7;
    B *s = end ? s0 + page - in : s0, *out = end ? out0 + page - all : out0;
    int rare = 1 + (int)(random() % 60);
    for (uint64_t i = 0; i < in; i++) s[i] = random() % rare ? (B)(random() % 200 + 8) : kind == 2 ? 255 : 7;
    for (uint64_t i = 0; i < all; i++) old[i] = want[i] = out[i] = (B)random();
    uint64_t right = plain(want, s, n, x, kind), got;
    if (kind == 0) got = copy_free(out, n + more, s, n, x);
    else if (kind == 1) got = copy_still(out, n + more, s, n, x);
    else got = halves((uint16_t *)(void *)out, n + more, (uint16_t *)(void *)s, n, x);
    uint64_t said = kind ? all : right;
    if (got != right || memcmp(out, want, said) || (!kind && memcmp(out + n, old + n, more)))
      return printf("kind %d n %d stop %d\n", kind, (int)n, (int)right), 1;
    if (!kind) loose += memcmp(out + right, old + right, n - right) != 0;
  }
  printf("%ld\n", loose);
  return 0;
}
