#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef struct {
  u64 x, y;
} pair;
extern pair trace_read(const char *, u64, u32 *, u64, u32 *, u64);
extern u64 trace_names(const char *, u64, const u32 *, u64, const u32 *, u64,
                       u64);
extern u64 trace_begin(u32 *, u64, u32 *, u64);
extern void trace_check(void);
extern void on_stack(u64 *args, void *top, void (*code)(void)) __asm__(
    "on_stack");
__asm__(".text\n.p2align 2\n.globl on_stack\non_stack:\n"
        "stp x29, x30, [sp, #-32]!\nstp x19, x20, [sp, #16]\n"
        "mov x19, sp\nmov x20, x0\nmov x16, x2\nmov sp, x1\n"
        "ldp x0, x1, [x20]\nldp x2, x3, [x20, #16]\n"
        "ldp x4, x5, [x20, #32]\nldp x6, x7, [x20, #48]\nblr x16\n"
        "mov sp, x19\nstp x0, x1, [x20]\n"
        "ldp x19, x20, [sp, #16]\nldp x29, x30, [sp], #32\nret\n");

enum {
  BOOK = 851444736,
  NAMES = 855639040,
  TABLE = 864027648,
  REPORTED = 8,
  MARK = 0xa5
};
static const u64 HASH = 1u << 26, STORE = 1u << 28, MEMO = 1u << 18,
                 STEPS = 1u << 24;

static u64 page;

static char *fenced(u64 bytes) {
  u64 size = (bytes + page - 1) / page * page;
  char *p = mmap(0, size + 2 * page, PROT_NONE,
                 MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED || mprotect(p + page, size, PROT_READ | PROT_WRITE))
    exit(2);
  return p + page;
}

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  page = (u64)sysconf(_SC_PAGESIZE);
  u64 room = strtoull(argv[1], 0, 10), depth = 0;
  unsigned char *low = (unsigned char *)fenced(room);
  for (u64 i = 0; i < room; i++)
    low[i] = MARK;
  u32 *h = (u32 *)fenced(HASH * 4), *a = (u32 *)fenced(STORE * 4),
      *q = (u32 *)fenced(MEMO * 4), *s = (u32 *)fenced((TABLE + STEPS) * 4);
  memset(q, MARK, MEMO * 4);
  memset(s, MARK, 12);
  memset(s + NAMES, MARK, 4);
  memset(s + BOOK, MARK, (NAMES - BOOK) * 4);
  if (trace_begin(q, MEMO, s, TABLE + STEPS))
    return 2;
  for (int i = 2; i < argc; i++) {
    struct stat st;
    int fd = open(argv[i], O_RDONLY);
    if (fd < 0 || fstat(fd, &st))
      return 2;
    u64 size = (u64)st.st_size, pad = (page - size % page) % page;
    char *text = fenced(size + pad) + pad;
    for (u64 at = 0; at < size;) {
      ssize_t n = read(fd, text + at, size - at);
      if (n <= 0)
        return 2;
      at += (u64)n;
    }
    close(fd);
    pair r = trace_read(text, size, s + NAMES, TABLE - NAMES, s + TABLE, STEPS);
    if (r.x && !trace_names(text, size, s + NAMES, TABLE - NAMES, s + TABLE,
                            STEPS, r.y - 2))
      r.x = 0;
    if (r.x) {
      u64 args[8] = {(u64)h, HASH, (u64)a, STORE,
                     (u64)q, MEMO, (u64)s, TABLE + STEPS};
      on_stack(args, low + room, trace_check);
      r = (pair){args[0], args[1]};
    }
    for (u64 k = 0; k < room; k++)
      if (low[k] != MARK) {
        depth = room - k > depth ? room - k : depth;
        break;
      }
    printf("%llu %llu %u %u %llu\n", (unsigned long long)r.x,
           (unsigned long long)r.y, s[REPORTED], s[0],
           (unsigned long long)depth);
    if (!r.x)
      return 1;
  }
  return 0;
}
