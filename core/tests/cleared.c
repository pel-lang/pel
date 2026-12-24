#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef __APPLE__
#define S(name) "_" name
#else
#define S(name) name
#endif

enum { WORDS = 16, LANES = 24, MOST = 8192 };

typedef struct {
    uint64_t x[WORDS], v[2 * LANES], flags;
    uint8_t under[MOST];
} Found;

void probe(void *call, const uint64_t *args, Found *found, uint64_t bound);

__asm__(".text\n.p2align 2\n.globl " S("probe") "\n" S("probe") ":\n"
        "stp x29, x30, [sp, #-48]!\n"
        "stp x19, x20, [sp, #16]\n"
        "stp x21, x22, [sp, #32]\n"
        "mov x19, x0\nmov x20, x2\nmov x21, x3\n"
        "mov x9, #0xa5a5\nmovk x9, #0xa5a5, lsl #16\nmovk x9, #0xa5a5, lsl #32\nmovk x9, #0xa5a5, lsl #48\n"
        "mov x10, sp\n"
        "1: str x9, [x10, #-8]!\nsubs x3, x3, #8\nb.ne 1b\n"
        ".irp k, 0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\ndup v\\k\\().2d, x9\n.endr\n"
        "mov x8, x1\n"
        "ldp x0, x1, [x8]\nldp x2, x3, [x8, #16]\nldp x4, x5, [x8, #32]\nldp x6, x7, [x8, #48]\n"
        ".irp k, 8,10,11,12,13,14,15\nmov x\\k, x9\n.endr\n"
        "cmn x9, x9\n"
        "blr x19\n"
        "stp x0, x1, [x20], #16\nstp x2, x3, [x20], #16\nstp x4, x5, [x20], #16\nstp x6, x7, [x20], #16\n"
        "stp x8, x9, [x20], #16\nstp x10, x11, [x20], #16\nstp x12, x13, [x20], #16\nstp x14, x15, [x20], #16\n"
        ".irp k, 0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\nstr q\\k, [x20], #16\n.endr\n"
        "mrs x9, nzcv\nstr x9, [x20], #8\n"
        "sub x10, sp, x21\n"
        "2: ldr x9, [x10], #8\nstr x9, [x20], #8\nsubs x21, x21, #8\nb.ne 2b\n"
        "ldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\n"
        "ldp x29, x30, [sp], #48\nret\n");

#define X(name, ...) void name(void);
#include LIST
#undef X

static const struct {
    const char *name;
    void (*call)(void);
    uint64_t bound, results, sizes[4];
} list[] = {
#define X(name, bound, results, ...) {#name, name, bound, results, {__VA_ARGS__}},
#include LIST
};

int main(void) {
    static uint8_t rooms[4][256];
    static Found found;
    for (size_t i = 0; i < sizeof list / sizeof *list; i++) {
        uint64_t args[8];
        for (int k = 0; k < 4; k++) {
            args[2 * k] = (uint64_t)rooms[k], args[2 * k + 1] = list[i].sizes[k];
            memset(rooms[k], 17 * k + 90, sizeof rooms[k]);
        }
        memset(&found, 0x5a, sizeof found);
        probe((void *)list[i].call, args, &found, list[i].bound);
        size_t words = 0, lanes = 0, under = 0;
        for (size_t k = list[i].results; k < WORDS; k++) words += found.x[k] != 0;
        for (size_t k = 0; k < 2 * LANES; k++) lanes += found.v[k] != 0;
        for (size_t k = 0; k < list[i].bound; k++) under += found.under[k] != 0;
        printf("%s %zu %zu %zu %d\n", list[i].name, words, lanes, under, found.flags != 0x60000000);
    }
}
