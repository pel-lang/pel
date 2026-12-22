#include <stdint.h>

extern uint64_t compiled_twice(uint64_t);
extern uint64_t multiply_twice(uint64_t);
extern uint64_t move_twice(uint64_t);
extern uint64_t product_a(uint64_t, uint64_t);
extern uint64_t product_b(uint64_t, uint64_t);

static int check(uint64_t x, uint64_t y) {
    return product_a(x, y) == x * y && product_b(x, y) == x * y;
}

int main(void) {
    for (uint64_t i = 0; i < 256; ++i) {
        if (compiled_twice(i) != i + i || multiply_twice(i) != i + i ||
            move_twice(i) != i + i)
            return 1;
        for (uint64_t j = 0; j < 256; ++j)
            if (!check(i, j) || !check(~i, ~j) || !check(i, ~j) ||
                !check(i << 56, j + 1))
                return 2;
    }
    return 0;
}
