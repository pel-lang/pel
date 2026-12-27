#include "host.h"

typedef struct { size_t count, status; } Result;
extern Result reverse_rows(const uint16_t *, size_t, uint16_t *, size_t, size_t);

enum { N = 19 };
static uint16_t input[N], output[N + 1];

static Result run(size_t n, size_t minimum, size_t deny) {
    reset(deny);
    memset(output, 0xa5, sizeof output);
    Result r = reverse_rows(input, n, output, n, minimum);
    clean();
    require(r.count <= n);
    for (size_t i = 0; i < r.count; i++) {
        uint16_t expected = r.status ? input[i] : (uint16_t)~input[n - i - 1];
        require(output[i] == expected);
    }
    for (size_t i = r.count; i <= N; i++) require(output[i] == 0xa5a5);
    return r;
}

int main(void) {
    for (size_t i = 0; i < N; i++) input[i] = i * 3401;
    for (size_t n = 0; n <= N; n++) {
        Result r = run(n, 0, 0);
        require(!r.status && r.count == n);
        if (!n) require(!attempts);
    }
    size_t total = attempts;
    require(total > N + 1 && total < 2 * N);
    size_t retained = 0;
    for (size_t i = 1; i <= total; i++) {
        Result r = run(N, 0, i);
        require(r.status == 12 && attempts == i);
        if (r.count) retained++;
    }
    require(retained == total - N - 1);
    Result reserved = run(N, N + 1, 0);
    require(!reserved.status && reserved.count == N && attempts == N + 1);
    Result overflow = run(N, SIZE_MAX, 0);
    require(overflow.status == 75 && !overflow.count && !attempts);
    return 0;
}
