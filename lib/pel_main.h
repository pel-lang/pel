#ifndef PEL_MAIN_H
#define PEL_MAIN_H
#if defined(PEL_FREESTANDING) && defined(__x86_64__) && defined(__linux__)
__attribute__((noreturn, force_align_arg_pointer)) void _start(void) {
    int status = pel_main();
    __asm__ volatile("syscall" : : "a"(60L), "D"((long)status) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
#elif defined(PEL_FREESTANDING)
#include "pel_io.h"

__attribute__((noreturn)) void _start(void) {
    int status = pel_main();
    pel_io_call(93, status, 0, 0, 0, 0, 0);
    __builtin_unreachable();
}
#else
int main(void) {
    return pel_main();
}
#endif
#endif
