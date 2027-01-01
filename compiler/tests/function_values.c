typedef struct { W value, error; } Result;
W compute(W, W, W);
W update(uint8_t *, W, W);
Result copies(W);
Result replay(const uint8_t *, W);
Result end(const uint8_t *, W, W);

static W transform(W x, W mode) {
    switch (mode) {
        case 0: return x + 1;
        case 1: return x - 1;
        case 2: return x * 2;
        case 3: return x / 2;
        default: return x;
    }
}

int main(void) {
    for (W i = 32; i < 2000; ++i) {
        Result c = copies(i);
        if (c.error || c.value != 3 * (i + 1) + 12 * (i * 2)) return 9;
        for (W a = 0; a < 5; ++a) {
            for (W b = 0; b < 5; ++b) {
                W first = transform(i, a);
                W next = transform(first, b);
                W expected = first + (i % 2 ? next : transform(next, b));
                if (compute(i, a, b) != expected) return 1;
            }
        }
    }
    uint8_t data[] = {23, 37, 11};
    for (W i = 0; i < 2; i++) {
        Result x = end(data, 3, i), y = end(data, 0, i);
        if (x.error != 0 || x.value != (i ? 11 : 23)) return 2;
        if (y.error != (i ? 17 : 11) || y.value != (i ? 3 : 7)) return 3;
    }
    if (update(data, 1, 1) != 2 || update(data, 0, 0) != 6) return 4;
    if (update(data, 2, 1) || data[0] != 37 || data[1] != 23) return 5;
    if (update(data, 3, 0) || data[0] || data[1] != 23 || data[2] != 11) return 6;
    uint8_t changes[] = {0, 0, 1, 0, 0, 0, 2, 4};
    Result count = replay(changes, 6);
    if (count.error || count.value != 3) return 7;
    if (replay(changes, 7).error != 22 || replay(changes + 7, 1).error != 34) return 8;
    return 0;
}
