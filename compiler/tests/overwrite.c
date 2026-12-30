#undef pel_realloc
#undef pel_free
#undef pel_read

typedef struct { W value, status; } Result;
extern W copy_all(const uint8_t *, W, uint8_t *, W);
extern W stamp(W);
extern W short_input(const uint8_t *, W, W);
extern W narrow(const W *, W);
extern W stop(W, W);
extern W padded(W);
extern Result receive(W);

static uint8_t before_growth[512], at_release[512];

void *pel_realloc(void *old, size_t n) {
    if (old) {
        size_t bytes = current(old)->bytes;
        require(bytes <= sizeof before_growth);
        memcpy(before_growth, old, bytes);
    }
    return host_realloc(old, n);
}

void pel_free(void *p) {
    size_t bytes = current(p)->bytes;
    require(bytes <= sizeof at_release);
    memcpy(at_release, p, bytes);
    host_free(p);
}

ssize_t pel_read(int fd, void *p, size_t n) {
    for (size_t i = 0; i < n; ++i) require(((uint8_t *)p)[i] == 0);
    return host_read(fd, p, n);
}

static void copies(void) {
    uint8_t src[161], out[161];
    for (W i = 0; i < sizeof src; ++i) src[i] = i * 73 + 1;
    for (W n = 0; n <= sizeof src; ++n) {
        for (int mode = 0; mode < 3; ++mode) {
            reset(mode == 1);
            memset(out, 0x55, sizeof out);
            W count = mode == 0 ? n : mode == 1 ? 0 : n / 2;
            W expected = count == n ? 0 : mode == 1 ? 12 : 34;
            require(copy_all(src, n, out, mode == 2 ? count : n) == expected);
            clean();
            require(attempts == (n != 0) && (!n || sizes[0] == n));
            require(releases == (n != 0 && mode != 1));
            require(!releases || (release_order[0] == n && !memcmp(at_release, src, n)));
            require(!memcmp(out, src, count));
            for (W i = count; i < sizeof out; ++i) require(out[i] == 0x55);
        }
    }
}

static void growth(void) {
    for (W deny = 0; deny <= 2; ++deny) {
        reset(deny);
        require(stamp(32) == (deny ? 12 : 0));
        clean();
        require(sizes[0] == 256 && attempts == (deny == 1 ? 1 : 2));
        if (deny == 1) { require(!releases); continue; }
        require(sizes[1] == 264 && releases == 1 && release_order[0] == (deny ? 256 : 264));
        W expected[33] = {0};
        for (W i = 0; i < 32; ++i) expected[i] = i;
        require(!memcmp(before_growth, expected, 256));
        require(!memcmp(at_release, expected, release_order[0]));
    }
    reset(1);
    W n = INT64_MAX / 8;
    require(stamp(n + 1) == 75 && !attempts && !releases);
    require(stamp(n) == 12 && attempts == 1 && sizes[0] == 8 * n && !releases);
    clean();
}

int main(void) {
    copies();
    growth();
    reset(0);
    require(short_input((uint8_t[]){4, 8}, 2, 5) == 34);
    require(!memcmp(at_release, (uint8_t[]){4, 8, 0, 0, 0}, 5));
    clean();
    reset(0);
    require(narrow((W[]){255, 256, 7}, 3) == 34);
    require(!memcmp(at_release, (uint8_t[]){255, 0, 0}, 3));
    clean();
    reset(0);
    require(stop(5, 2) == 29);
    require(!memcmp(at_release, (uint8_t[]){3, 3, 0, 0, 0}, 5));
    clean();
    reset(0);
    require(!padded(2) && sizes[0] == 32);
    require(!memcmp(at_release, (W[]){0, 0, 0, 1}, 32));
    clean();
    reset(0);
    from[0] = 7;
    end = 1;
    Result r = receive(4);
    require(r.value == 1 && !r.status && reads == 1);
    require(!memcmp(at_release, (uint8_t[]){7, 0, 0, 0}, 4));
    clean();
    return 0;
}
