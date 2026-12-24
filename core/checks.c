#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>

static void stopped(int number, siginfo_t *info, void *context) {
  (void)info;
#ifdef __APPLE__
  const uint32_t *at = (const uint32_t *)((ucontext_t *)context)->uc_mcontext->__ss.__pc;
#else
  const uint32_t *at = (const uint32_t *)((ucontext_t *)context)->uc_mcontext.pc;
#endif
  if (at[0] != 0xd42cad80) {
    signal(number, SIG_DFL);
    return;
  }
  const char *text = (const char *)(at + 1) + at[1];
  _exit(write(2, text, strlen(text)) < 0 ? 135 : 134);
}

__attribute__((constructor)) static void watch(void) {
  struct sigaction own;
  memset(&own, 0, sizeof own);
  own.sa_sigaction = stopped;
  own.sa_flags = SA_SIGINFO;
  sigaction(SIGTRAP, &own, 0);
}
