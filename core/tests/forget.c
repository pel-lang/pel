#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef struct {
  u64 x, y;
} pair;
extern pair trace_read(const char *, u64, u32 *, u64, u32 *, u64);
extern u64 trace_begin(u32 *, u64, u32 *, u64);
extern pair trace_check(u32 *, u64, u32 *, u64, u32 *, u64, u32 *, u64);
extern u64 trace_forget(u32 *, u64, u32 *, u64, u32 *, u64, u32 *, u64);

__attribute__((unused)) static u64 steps(u64 low, u64 high) {
  u64 n = high > low ? (high - low) / 3000 : 0;
  return n ? n : 1;
}

#include "clauses.h"

enum { HASH = 1 << 22, MEMO = 1 << 18, STEPS = 1 << 24, PAGE = 1 << 14 };

static u32 *room(u64 cells) {
  void *p = mmap(0, cells * 4, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED)
    exit(2);
  return p;
}

static int argc_;
static char **argv_;

static void *run(void *unused) {
  (void)unused;
  static char text[1 << 28];
  static const u32 zero[PAGE / 4];
  u64 size = C_TABLE + STEPS;
  u32 *h = room(HASH), *a = room(C_NODE_ROOM * 8), *q = room(MEMO);
  u32 *s = room(size), *told = room(C_NAMED_ROOM), *then_told = room(C_NAMED_ROOM);
  if (trace_begin(q, MEMO, s, size))
    exit(2);
  for (int i = 1; i < argc_; i++) {
    FILE *file = fopen(argv_[i], "rb");
    if (!file)
      exit(2);
    u64 length = fread(text, 1, sizeof text, file);
    fclose(file);
    pair r = trace_read(text, length, s + C_WORDS, C_TABLE - C_WORDS, s + C_TABLE, STEPS);
    if (r.x)
      r = trace_check(h, HASH, a, C_NODE_ROOM * 8, q, MEMO, s, size);
    if (r.x != 1) {
      printf("%d refused\n", i);
      exit(2);
    }
    s[C_OPEN] = i == 2;
    u64 cells = s[C_NODES] * 8ull, place = 0;
    u32 *b = room(cells + 8), *t = room(size);
    memcpy(b, a, cells * 4);
    for (u64 at = 0; at < size; at += PAGE / 4) {
      u64 n = size - at < PAGE / 4 ? size - at : PAGE / 4;
      if (memcmp(s + at, zero, n * 4))
        memcpy(t + at, s + at, n * 4);
    }
    for (u64 k = 0; k < s[C_REPORTED]; k++)
      told[s[C_REPORT + k * 2]] = a[s[C_REPORT + k * 2 + 1] * 8 + 2] + 1;
    memcpy(then_told, told, C_NAMED_ROOM * 4);
    u64 kept = trace_forget(h, HASH, a, C_NODE_ROOM * 8, s, size,
                            told, C_NAMED_ROOM);
    View now = {s, size}, then = {t, size};
    u64 bad = failed((View){h, HASH}, (View){a, C_NODE_ROOM * 8},
                     (View){b, cells}, now, then, (View){told, C_NAMED_ROOM},
                     (View){then_told, C_NAMED_ROOM}, kept, &place);
    printf("%d %llu %u %u %llu %llu\n", i, (unsigned long long)kept, t[C_NODES],
           s[C_NODES], (unsigned long long)bad, (unsigned long long)place);
    if (!kept || bad)
      exit(kept ? 3 : 4);
    s[C_FILE] -= s[C_OPEN];
    munmap(b, (cells + 8) * 4);
    munmap(t, size * 4);
  }
  exit(0);
}

int main(int argc, char **argv) {
  pthread_t thread;
  pthread_attr_t how;
  argc_ = argc;
  argv_ = argv;
  pthread_attr_init(&how);
  if (pthread_attr_setstacksize(&how, 1ul << 30) ||
      pthread_create(&thread, &how, run, 0))
    return 2;
  pthread_join(thread, 0);
  return 2;
}
