typedef struct { W value, code; } Answer;
extern Answer commit(W);
extern W cause(W);

static void check(size_t limit, int mode, size_t count, W code, size_t calls) {
    reset(0);
    io_mode = mode;
    write_size = limit;
    Answer answer = commit(4);
    require(answer.value == (count == 6 ? 6 : 65 + count) && answer.code == code);
    require(writes == calls && written == count && !memcmp(to, "ABCDEF", count));
    require(attempts == 2 && releases == 2);
    require(release_order[0] == (count < 2 ? 4 : 2));
    require(release_order[1] == (count < 2 ? 2 : 4));
    clean();
}

extern W send_packet(W, W, W);
extern Answer inspect_size(W);

static void status_cases(void) {
    for (size_t fail = 1; fail <= 3; fail++) {
        reset(fail);
        require(send_packet(1, 1, 67) == 12 && !writes && attempts == fail);
        require(releases == fail - 1);
        clean();
    }
    reset(0);
    require(send_packet(0, 0, 67) == 22 && !writes && attempts == 1);
    clean();
    reset(0);
    require(send_packet(1, 2, 256) == 28 && !writes);
    clean();
    reset(0);
    require(send_packet(1, 0, 256) == 34 && !writes);
    clean();
    reset(0);
    io_mode = 4;
    require(send_packet(1, 1, 67) == EPIPE && writes == 2 && written == 1 && to[0] == 65);
    clean();
    reset(0);
    require(!send_packet(1, 1, 67) && written == 3 && !memcmp(to, "ABC", 3));
    clean();
    W codes[] = {0, 1, 2, 34, 75, UINT64_MAX};
    for (size_t i = 0; i < sizeof codes / sizeof *codes; i++) {
        Answer a = inspect_size(codes[i]);
        require(a.code == codes[i] && a.value == (a.code ? 0 : 9));
    }
}

int main(void) {
    status_cases();
    require(cause(0) == 0 && cause(UINT64_MAX) == UINT64_MAX);
    check(4, 0, 6, 0, 2);
    check(4, 1, 6, 0, 3);
    check(1, 0, 1, 0, 1);
    check(3, 0, 5, 0, 2);
    check(4, 4, 2, EPIPE, 2);
    check(4, 5, 0, 0, 1);
    reset(0);
    Answer empty = commit(0);
    require(empty.value == 0 && empty.code == 22 && writes == 1 && releases == 1);
    clean();
    for (size_t fail = 1; fail <= 2; fail++) {
        reset(fail);
        Answer oom = commit(4);
        require(!oom.value && oom.code == 12 && !writes && releases == fail - 1);
        clean();
    }
}
