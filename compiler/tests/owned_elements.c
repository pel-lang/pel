#include "host.h"

typedef struct { size_t value, status; } Result;
extern Result owned_elements(size_t);

static void exercise(size_t n) {
    reset(0);
    Result result = owned_elements(n);
    require(!result.status && result.value == 91 + n * (n + 1) / 2 + (n ? 2 : 0));
    clean();

    size_t tree = 2 * n + 1;
    require(moved && releases >= tree + 2);
    for (size_t i = 0; i < tree; ++i) {
        require(release_order[i] == sizes[tree - 1 - i]);
    }
    require(release_order[tree] == 5 && release_order[tree + 1] == 7);

    size_t total = attempts;
    for (size_t fail = 1; fail <= total; ++fail) {
        reset(fail);
        result = owned_elements(n);
        require(result.status == ENOMEM && !result.value && attempts == fail);
        clean();
    }
}

int main(void) {
    exercise(0);
    exercise(19);
    return 0;
}
