#include <stdint.h>

extern uint64_t compiled_twice(uint64_t);
extern uint64_t multiply_twice(uint64_t);
extern uint64_t move_twice(uint64_t);
extern uint64_t product_a(uint64_t, uint64_t);
extern uint64_t product_b(uint64_t, uint64_t);
extern uint64_t choose_a(uint64_t, uint64_t, uint64_t);
extern uint64_t same_product(uint64_t, uint64_t);
extern uint64_t same_twice(uint64_t);
extern uint64_t choose_b(uint64_t, uint64_t, uint64_t);

static int check(uint64_t x, uint64_t y) {
    return same_product(x, y) == x * y &&
           product_a(x, y) == x * y && product_b(x, y) == x * y &&
           choose_a(x, y, 1) == x * y && choose_b(x, y, UINT64_MAX) == x * y;
}

int main(void) {
    for (uint64_t i = 0; i < 256; ++i) {
        if (same_twice(i) != i + i || compiled_twice(i) != i + i || multiply_twice(i) != i + i ||
            move_twice(i) != i + i || choose_a(i, 91, 0) != i + i ||
            choose_b(i, 17, 0) != i + i)
            return 1;
        for (uint64_t j = 0; j < 256; ++j)
            if (!check(i, j) || !check(~i, ~j) || !check(i, ~j) ||
                !check(i << 56, j + 1))
                return 2;
    }
    return 0;
}
