#include "trap.h"

extern uint64_t json_check(const uint8_t *, uint64_t, uint8_t *, uint64_t, uint8_t *, uint64_t);

static uint8_t input[1 << 16], room[1 << 16], text[64], said[2][64];
static size_t length, given, heard[2];
static uint64_t seed;
static int calls, broken, interrupted, partial, wrong;

static uint64_t next(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static uint64_t amount(uint64_t most) {
    if (!most) return 0;
    uint64_t n = next() % 3 ? 1 + next() % most : most;
    partial += n < most;
    return n;
}

static void trap(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    if (calls++ == broken) return answer(c, 0, EIO);
    if (next() % 4 == 0) {
        interrupted++;
        return answer(c, 0, EINTR);
    }
    uint64_t a = REG(c, 0), b = REG(c, 1), n = REG(c, 2);
    switch (REG(c, NUMBER)) {
    case READ:
        wrong += a != 0 || (uint8_t *)b < room || (uint8_t *)b + n > room + sizeof room;
        n = amount(n < length - given ? n : length - given);
        memcpy((void *)b, input + given, n);
        given += n;
        return answer(c, n, 0);
    case WRITE:
        wrong += a != 1 && a != 2;
        n = amount(n);
        if (wrong || heard[a - 1] + n > 64) return answer(c, 0, EIO);
        memcpy(said[a - 1] + heard[a - 1], (void *)b, n);
        heard[a - 1] += n;
        return answer(c, n, 0);
    default:
        wrong++;
        return answer(c, 0, ENOSYS);
    }
}

static int expect(int fault, uint64_t status) {
    static const char *const words[] = {"valid\n", "invalid\n", "cannot check the input\n"};
    given = heard[0] = heard[1] = 0;
    calls = 0;
    broken = fault;
    uint64_t found = json_check((const uint8_t *)"check", 6, room, sizeof room, text, sizeof text);
    if (wrong) return 0;
    if (found > 2) return 0;
    if (fault < 0 || calls <= fault) {
        const char *all = words[status];
        return found == status && heard[status / 2] == strlen(all) &&
               !memcmp(said[status / 2], all, strlen(all)) && !heard[1 - status / 2];
    }
    return found == 2 && (heard[0] < strlen(words[status]) || status == 2);
}

int main(void) {
    listen(trap);
    static const struct {
        const char *text;
        uint64_t status;
    } cases[] = {{"{\"a\":[1,2,{\"b\":null}]}", 0}, {"[1,2", 1}, {"", 1}, {" true ", 0}};
    for (uint64_t k = 0; k < 20000; k++) {
        size_t c = k % 5;
        uint64_t status = 2;
        seed = 0x9e3779b97f4a7c15ull * (k + 1);
        if (c < 4) {
            length = strlen(cases[c].text);
            memcpy(input, cases[c].text, length);
            status = cases[c].status;
        } else {
            if (k % 100 != 4) continue;
            length = sizeof input;
            memset(input, ' ', length);
        }
        int fault = next() % 2 ? (int)(next() % 24) : -1;
        if (!expect(fault, status)) {
            printf("case %zu seed %llu fault %d\n", c, (unsigned long long)k, fault);
            return 1;
        }
    }
    if (!interrupted || !partial) return 2;
    puts("ok");
    return 0;
}
