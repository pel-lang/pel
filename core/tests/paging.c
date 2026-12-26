#include "trap.h"
#include <sys/mman.h>

#if defined(__APPLE__)
enum { MAP = 197, UNMAP = 73 };
#else
enum { MAP = 222, UNMAP = 215 };
#endif
extern uint64_t fresh(const uint8_t *, uint64_t);
static uint8_t args[12296];
static _Alignas(16384) uint8_t blocks[2][131072];
static size_t length, sent;
static int calls, mapped, first, second, closing, writing, grouped;
static volatile sig_atomic_t failed;

static void event(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    if (++calls > 1000) _Exit(70);
    if (REG(c, NUMBER) == MAP) {
        if (!length || mapped >= 2 || REG(c, 0) != 0 || REG(c, 1) != (mapped ? length * 8 : length)
            || REG(c, 2) != (PROT_READ | PROT_WRITE) || REG(c, 3) != (MAP_PRIVATE | MAP_ANONYMOUS)
            || REG(c, 4) != UINT64_MAX || REG(c, 5) != 0) _Exit(71);
        int error = mapped ? second : first;
        if (error) return answer(c, 0, error);
        return answer(c, (uintptr_t)blocks[mapped++], 0);
    }
    if (REG(c, NUMBER) == UNMAP) {
        if (!mapped || REG(c, 0) != (uintptr_t)blocks[mapped - 1]
            || REG(c, 1) != (mapped == 1 ? length : length * 8)) _Exit(72);
        int error = closing & (1 << (mapped - 1)) ? (mapped == 2 ? EINVAL : EBUSY) : 0;
        mapped--;
        return answer(c, 0, error);
    }
    if (REG(c, NUMBER) == WRITE) {
        if (mapped != 1 + grouped || REG(c, 0) != 1 || REG(c, 1) != (uintptr_t)(blocks[0] + sent)
            || REG(c, 2) != length - sent || sent == length) _Exit(73);
        if (writing) return answer(c, 0, writing);
        size_t n = length - sent < 61 ? length - sent : 61;
        for (size_t i = sent; i < sent + n; ++i) {
            if (blocks[0][i] != args[6 + length - i - 1]) failed = 1;
        }
        sent += n;
        return answer(c, n, 0);
    }
    _Exit(74);
}

int main(void) {
    listen(event);
    memcpy(args, "fresh", 6);
    const size_t sizes[] = {0, 1, 2, 61, 63, 4095, 4096, 4101, 12288};
    unsigned tests = 0;
    for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; ++i) {
        length = sizes[i];
        for (size_t j = 0; j < length; ++j) args[j + 6] = 1 + (j * 107) % 255;
        args[length + 6] = 0;
        for (int mask = 0; mask < 64; ++mask) {
            grouped = mask >> 5;
            args[0] = grouped ? 'g' : 'f';
            first = mask & 1 ? ENOMEM : 0;
            second = mask & 2 ? EACCES : 0;
            closing = mask >> 2 & 3;
            writing = mask & 16 ? EIO : 0;
            sent = calls = mapped = 0;
            memset(blocks, 0, sizeof blocks);
            uint64_t got = fresh(args, length + 7);
            int inner = closing & 2 ? EINVAL : 0;
            int outer = closing & 1 ? EBUSY : 0;
            int operation = grouped && writing ? writing : inner ? inner : writing;
            int want = !length ? 0 : first ? first : second ? second : operation ? operation : outer;
            size_t bytes = first || second || (inner && !grouped) || writing ? 0 : length;
            if (failed || got != (uint64_t)want || sent != bytes || mapped || (!length && calls)) {
                fprintf(stderr, "%zu bytes, mask %d: %llu vs %d, %zu sent, %d live\n",
                    length, mask, (unsigned long long)got, want, sent, mapped);
                return 1;
            }
            tests++;
        }
        args[0] = 'p';
        for (int mask = 0; mask < 4; ++mask) {
            first = mask & 1 ? EACCES : 0;
            closing = (mask >> 1) & 1;
            sent = calls = mapped = 0;
            uint64_t got = fresh(args, length + 7);
            int want = length && first ? first : 12;
            int count = !length ? 0 : first ? 1 : 2;
            if (got != (uint64_t)want || calls != count || mapped || sent) return 2;
            tests++;
        }
    }
    printf("%u page histories\n", tests);
    return 0;
}
