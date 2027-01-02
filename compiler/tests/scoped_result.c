extern W inspect_pair(W, W, W, W);
extern W inspect_batch(W, W, W);
extern W check_divisor(W, W);
extern W edit(W *, W, W);
int main(void) {
    W prior[] = {101, 0, 47, 39, 0, 0};
    for (W a = 0; a <= 11; a += 11) {
        for (W b = 0; b <= 22; b += 22) {
            W closing = b ? b : a ? a : 101;
            reset(0);
            require(inspect_pair(a, b, 33, 0) == 1033 && !attempts);
            clean();
            reset(1);
            require(inspect_pair(a, b, 0, 0) == 21000 + ENOMEM && attempts == 1);
            clean();
            for (W mode = 0; mode < 6; mode++) {
                reset(0);
                W actual = inspect_pair(a, b, 0, mode);
                W expected = 21000 + (mode ? prior[mode] : closing);
                if (actual != expected) {
                    fprintf(stderr, "outer %zu inner %zu mode %zu returned %zu, wanted %zu\n",
                            (size_t)a, (size_t)b, (size_t)mode, (size_t)actual, (size_t)expected);
                    return 1;
                }
                require(attempts == 1 && releases == 1 && high == 7);
                clean();
            }
            for (W mode = 0; mode < 5; mode++) {
                W order = b || (mode != 0 && mode != 2) ? 21 : 221;
                require(inspect_batch(a, b, mode) == order * 1000 + (mode == 3 ? 0 : closing));
            }
        }
    }
    W slot = 5;
    require(edit(&slot, 1, 22) == 22 && slot == 5);
    require(edit(&slot, 1, 0) == 1 && slot == 9);
    require(check_divisor(1, 22) == 22);
    require(check_divisor(1, 0) == 11);
    signal(SIGTRAP, trapped);
    check_divisor(0, 0);
    return 4;
}
