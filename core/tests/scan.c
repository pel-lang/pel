#include "trap.h"

enum { MAX = 65537, TOO_LONG = 256 };
extern uint64_t scan(const uint8_t *, uint64_t, uint8_t *, uint64_t);

static uint8_t input[MAX + 3], room[MAX + 1], stop;
static size_t length, capacity, chunk, given, base, complete, sent, remaining;
static int failure, interrupt, terminal, calls, wrong;
static unsigned histories, records, short_reads, short_writes, interruptions, probes, oversized;

static void event(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *c = context;
    PC(c) += 4;
    if (++calls > 256) _Exit(70);
    if (interrupt) {
        static uint64_t previous[4];
        uint64_t request[] = {REG(c, NUMBER), REG(c, 0), REG(c, 1), REG(c, 2)};
        if (calls % 2) {
            memcpy(previous, request, sizeof request);
            interruptions++;
            return answer(c, 0, EINTR);
        }
        if (memcmp(previous, request, sizeof request)) goto bad;
    }

    uint8_t *data = (uint8_t *)REG(c, 1);
    size_t n = REG(c, 2);
    if (REG(c, NUMBER) == READ) {
        if (REG(c, 0) != 0 || terminal != -1 || sent != complete || remaining) goto bad;
        base = sent;
        size_t pending = given - base;
        if (memcmp(room, input + base, pending)) goto bad;
        if (pending == capacity) {
            if (n != 1) goto bad;
            probes++;
        } else {
            size_t space = capacity - pending;
            if (data != room + pending || n != (space < 65536 ? space : 65536)) goto bad;
        }
        if (given == length) {
            terminal = failure;
            if (!failure) complete = given;
            return answer(c, 0, failure);
        }
        if (pending == capacity) {
            *data = input[given++];
            terminal = TOO_LONG;
            oversized++;
            return answer(c, 1, 0);
        }
        size_t count = n < chunk ? n : chunk;
        if (count > length - given) count = length - given;
        short_reads += count < n;
        memcpy(data, input + given, count);
        for (size_t i = 0; i < count; i++) {
            if (input[given++] == stop) complete = given;
        }
        return answer(c, count, 0);
    }
    if (REG(c, NUMBER) != WRITE || sent == complete) goto bad;
    if (REG(c, 0) == 2) {
        if (remaining) goto bad;
        const uint8_t *end = memchr(input + sent, stop, complete - sent);
        remaining = end ? (size_t)(end - (input + sent)) + 1 : complete - sent;
        uint64_t header[] = {remaining, complete - base, given - base};
        if (n != sizeof header || memcmp(data, header, n)) goto bad;
        records++;
        return answer(c, n, 0);
    }
    if (REG(c, 0) != 1 || !remaining || n != remaining || data != room + (sent - base)) goto bad;
    if (memcmp(data, input + sent, n)) goto bad;
    if (n > chunk) {
        n = chunk;
        short_writes++;
    }
    sent += n;
    remaining -= n;
    return answer(c, n, 0);
bad:
    wrong = calls;
    answer(c, 0, EIO);
}

static void trial(size_t size, size_t limit, int error, int retry) {
    capacity = size;
    chunk = limit;
    failure = error;
    interrupt = retry;
    given = base = complete = sent = remaining = 0;
    calls = wrong = 0;
    terminal = -1;
    memset(room, 0xa5, capacity + 1);
    uint64_t got = scan(&stop, 1, room, capacity);
    if (wrong || (interrupt && calls % 2) || terminal == -1 || got != (uint64_t)terminal
        || remaining || sent != complete || room[capacity] != 0xa5) {
        fprintf(stderr, "trial %u, delimiter %u, length %zu, capacity %zu, chunk %zu, error %d, retry %d, "
            "bad call %d, status %llu vs %d, read %zu, sent %zu of %zu\n",
            histories, stop, length, capacity, chunk, failure, interrupt, wrong,
            (unsigned long long)got, terminal, given, sent, complete);
        exit(1);
    }
    histories++;
}

int main(void) {
    listen(event);
    stop = '\n';
    for (length = 0; length <= 5; length++) {
        for (unsigned mask = 0; mask < 1u << length; mask++) {
            for (size_t i = 0; i < length; i++) input[i] = mask & (1u << i) ? stop : 'a' + i;
            for (size_t size = 1; size <= 5; size++) {
                for (int error = 0; error <= 1; error++) {
                    trial(size, size, error ? EIO : 0, 0);
                    trial(size, 1, error ? EAGAIN : 0, 1);
                }
            }
        }
    }
    for (unsigned d = 0; d < 256; d++) {
        stop = d;
        for (size_t i = 0; i < 256; i++) input[i] = i;
        input[256] = input[257] = stop;
        input[258] = stop ^ 1;
        length = 259;
        trial(256, 256, 0, 0);
        trial(256, 107, EIO, 1);
    }
    stop = 0;
    for (size_t size = MAX - 2; size <= MAX; size++) {
        for (unsigned mask = 0; mask < 16; mask++) {
            size_t prefix = mask & 1 ? 2 : 0;
            length = prefix + size + ((mask >> 1) & 1);
            memset(input, 0xfe, length);
            if (prefix) input[prefix - 1] = stop;
            if (mask & 4) input[length - 1] = stop;
            trial(size, size, mask & 8 ? EIO : 0, 1);
        }
    }
    printf("%u histories, %u records, %u short reads, %u short writes, %u interruptions, "
        "%u probes, %u oversized\n", histories, records, short_reads, short_writes, interruptions, probes, oversized);
    return histories < 1800 || !records || !short_reads || !short_writes || !interruptions || !probes || !oversized;
}
