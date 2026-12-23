#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef struct {
  u64 x, y;
} pair;
extern pair trace_read(const char *text, u64, u32 *names, u64, u32 *table, u64);
extern u64 trace_names(const char *text, u64, const u32 *names, u64,
                       const u32 *table, u64, u64 records);
extern pair trace_check(u32 *hash, u64, u32 *store, u64, u32 *memo, u64,
                        u32 *state, u64);

enum { NAMES = 396887040, LOG = 405275648, TABLE = 510133248, REPORTED = 8 };
static const u64 HASH = 1u << 26, STORE = 1u << 28, MEMO = 1u << 18,
                 STEPS = 1u << 27;

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec / 1e9;
}

static void *zeros(u64 n) {
  void *p = mmap(0, n * 4, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  return p == MAP_FAILED ? 0 : p;
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: %s logic.trace FILE.holproof...\n", argv[0]);
    return 2;
  }
  u32 *h = zeros(HASH), *a = zeros(STORE), *q = zeros(MEMO),
      *s = zeros(TABLE + STEPS);
  if (!h || !a || !q || !s) {
    perror("mmap");
    return 1;
  }
  for (int i = 1; i < argc; i++) {
    struct stat st;
    int fd = open(argv[i], O_RDONLY);
    if (fd < 0 || fstat(fd, &st)) {
      perror(argv[i]);
      return 1;
    }
    const char *text = "";
    if (st.st_size)
      text = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (text == MAP_FAILED) {
      perror(argv[i]);
      return 1;
    }
    double t0 = now();
    pair r = trace_read(text, st.st_size, s + NAMES, LOG - NAMES, s + TABLE,
                        STEPS);
    if (r.x && !trace_names(text, st.st_size, s + NAMES, LOG - NAMES, s + TABLE,
                            STEPS, r.y - 2))
      r.x = 0;
    double t1 = now();
    if (r.x)
      r = trace_check(h, HASH, a, STORE, q, MEMO, s, TABLE + STEPS);
    if (!r.x) {
      fflush(stdout);
      fprintf(stderr, "%s: line %llu: rejected\n", argv[i],
              (unsigned long long)r.y);
      return 1;
    }
    printf("%s: %u theorems, %u nodes, %.3f s to read, %.3f s to check\n",
           argv[i], s[REPORTED], s[0], t1 - t0, now() - t1);
  }
  return 0;
}
