W ascending(const W*, W, const W*, W, W*, W);
W descending(const W*, W, const W*, W, W*, W);

enum { MAX = 131079, QUERIES = 8199 };
static W a[MAX], q[QUERIES], positions[QUERIES];

static W rank(W n, W x, int reverse) {
    W l = 0, r = n;
    while (l < r) {
        W at = (l + r) / 2;
        if (reverse ? a[at] >= x : a[at] < x) l = at + 1;
        else r = at;
    }
    return reverse || (l < n && a[l] == x) ? l : n;
}

static int trial(W n, int reverse, int mode) {
    for (W i = 0; i < n; i++) {
        W v = i * (UINT64_MAX / n);
        if (mode == 1) v = i < n - 1 ? 11 : UINT64_MAX;
        if (mode == 2) v = UINT64_MAX - (n - i) / 19;
        if (mode == 3) v = 0;
        if (mode == 4) v = (i / 257) << 54;
        if (mode == 5) v = (i + 1) / 16;
        if (mode == 6) v = i < n - 3 ? i / 32 : UINT64_MAX - 1;
        a[reverse ? n - 1 - i : i] = v;
    }
    for (W i = 0; i < QUERIES; i++) {
        W v = a[(i * 11269) % n];
        if (i % 4 == 1) v++;
        if (i % 4 == 2) v--;
        if (i % 4 == 3) v = i * UINT64_C(11400714819323198485);
        q[i] = i < 31 ? a[0] : v;
    }
    q[QUERIES - 2] = 0;
    q[QUERIES - 1] = UINT64_MAX;
    W (*find)(const W*, W, const W*, W, W*, W) = reverse ? descending : ascending;
    for (W trim = 0; trim <= 1; trim++) {
        W room = trim ? QUERIES - 9 : QUERIES;
        for (W i = 0; i < QUERIES; i++) positions[i] = UINT64_MAX;
        if (find(a, n, q, QUERIES, positions, room) != (trim ? 34 : 0)) return 1;
        for (W i = 0; i < room; i++) {
            if (positions[i] != rank(n, q[i], reverse)) return 2;
        }
        for (W i = room; i < QUERIES; i++) {
            if (positions[i] != UINT64_MAX) return 3;
        }
    }
    a[n - 2] = reverse ? 0 : UINT64_MAX;
    a[n - 1] = reverse ? UINT64_MAX : 0;
    positions[0] = UINT64_MAX;
    if (find(a, n, q, QUERIES, positions, QUERIES) != 23) return 4;
    return positions[0] != UINT64_MAX;
}

int main(void) {
    W sizes[] = {21, 2047, 2048, 2049, 4095, 4096, 4097, 8191, 8192, 8193, 65535, 65536, 65537, MAX};
    for (W k = 0; k < sizeof(sizes) / sizeof(*sizes); k++) {
        for (int reverse = 0; reverse < 2; reverse++) {
            for (int mode = 0; mode < 7; mode++) {
                int result = trial(sizes[k], reverse, mode);
                if (result) return result;
            }
        }
    }
    return 0;
}
