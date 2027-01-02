#include "host.h"

typedef uint64_t W;
typedef struct { W value, code; } Pair;
extern Pair recover(W);
extern W batch(W);
extern W partial(W);
extern W peek(const uint8_t *,W,W);
extern W mark(uint8_t *,W,W);
extern Pair rows(W);
extern Pair nested_rows(W);
extern Pair heal(W);
extern W nested_try(W);
extern W iterations(W);
extern W checked(W,W);
extern W fallback(uint8_t *,W,W);
extern Pair retry(void);

static size_t cases;

static void done(void) {
    clean();
    cases++;
}

static void growth(void) {
    reset(0);
    Pair answer = recover(23);
    require(answer.value == 224 && !answer.code);
    require(attempts == 2 && releases == 1 && moved == 7 && release_order[0] == 23);
    done();
    reset(1);
    answer = recover(23);
    require(!answer.value && answer.code == 12 && attempts == 1 && !releases);
    done();
    reset(2);
    answer = recover(23);
    require(answer.value == 1220 && !answer.code && failed_unchanged == 7 && moved == 7);
    require(attempts == 3 && releases == 1 && sizes[2] == 41 && release_order[0] == 41);
    done();
    reset(0);
    answer = recover(UINT64_MAX);
    require(answer.value == 1283 && !answer.code && attempts == 2 && releases == 1);
    done();
    reset(2);
    answer = recover(UINT64_MAX);
    require(!answer.value && answer.code == 12 && failed_unchanged == 7 && !moved);
    require(releases == 1 && release_order[0] == 7);
    done();
}

static void retries(void) {
    for (W limit=1; limit<=38; limit++) {
        for (W interrupt=0; interrupt<=1; interrupt++) {
            reset(0);
            write_size=limit;
            io_mode=interrupt ? 4 : 0;
            Pair result=retry();
            int partial=interrupt && limit<37;
            require(result.value==(partial ? limit : 0) && result.code==(partial ? EPIPE : 0));
            require(writes==(36/limit)+1+partial && written==37);
            for (W i=0; i<37; i++) require(to[i]==i);
            require(attempts==2 && releases==2);
            require(release_order[0]==(partial ? 7 : 37));
            require(release_order[1]==(partial ? 37 : 7));
            done();
        }
    }
    for (W i=1; i<=2; i++) {
        reset(i);
        Pair result=retry();
        require(!result.value && result.code==12 && releases==i-1 && !writes);
        done();
    }
    reset(0);
    io_mode=5;
    Pair stalled=retry();
    require(!stalled.value && stalled.code==5 && writes==2 && !written);
    require(releases==2 && release_order[0]==7 && release_order[1]==37);
    done();
}

static void pairs(void) {
    for (W i = 0; i < 3; i++) {
        for (W j = 0; j < 2; j++) {
            reset(i);
            W status = batch(j ? 43 : 0);
            require(status == (i ? 12 : j ? 43 : 32));
            require(releases == (i ? i - 1 : 2));
            if (!i) require(release_order[0] == 19 && release_order[1] == 13);
            done();
        }
        reset(i);
        require(partial(18) == (i ? 12 : 32) && releases == (i ? i - 1 : 2));
        if (!i) require(release_order[0] == 19 && release_order[1] == 13);
        done();
    }
    reset(0);
    require(partial(UINT64_MAX) == 75 && attempts == 1 && releases == 1);
    require(release_order[0] == 13);
    done();
}

static void matrix(Pair (*test)(W)) {
    for (W n = 0; n <= 29; n++) {
        reset(0);
        Pair answer = test(n);
        require(answer.value == n * (test == rows ? n + 1 : n - 1) / 2 && !answer.code);
        W count = attempts;
        done();
        for (W fail = 1; fail <= count; fail++) {
            reset(fail);
            answer = test(n);
            require(!answer.value && answer.code == 12 && attempts == fail);
            done();
        }
    }
}

static void views(void) {
    uint8_t in[] = { 34, 6, 0, 200, 255, 55, 0, 12, 9 };
    uint8_t copy[sizeof in];
    for (W n = 0; n <= 7; n++) {
        for (W i = 0; i < 102; i++) {
            memcpy(copy, in, sizeof in);
            W expected = i == 91 ? 91 : i == n ? 0 : i >= n ? 34 : in[i + 1];
            require(peek(copy + 1, n, i) == expected && !memcmp(copy, in, sizeof in));
            require(mark(copy + 1, n, i) == (i < n ? 133 : 9));
            for (W k = 0; k < sizeof in; k++)
                require(copy[k] == (i < n && 1 + i == k ? 133 : in[k]));
            cases += 2;
        }
    }
}

int main(void) {
    for (W n=0; n<=15; n++) {
        for (W fail=0; fail<=1; fail++) {
            reset(fail);
            uint8_t out[17];
            memset(out,0xd2,sizeof out);
            W value=fallback(out+1,n,37);
            require(value==(fail ? 1000+n : 37) && releases==1-fail);
            for (W k=0; k<sizeof out; k++) require(out[k]==(k==1 && n && fail ? 99 : 0xd2));
            done();
        }
    }
    growth();
    retries();
    pairs();
    matrix(rows);
    matrix(nested_rows);
    for (W i=0; i<20; i++) {
        reset(i);
        W score = iterations(17);
        W expected = i==13 ? 72 : i && i<=12 && !(i%2) ? 42-i : 42;
        require(score==expected && attempts==(i==13?17:13));
        done();
    }
    for (W i=0; i<34; i++) {
        reset(0);
        require(nested_try(i)==(i>22 ? 34 : !i ? 23 : i==22 ? 111 : 0));
        done();
        reset(1);
        require(nested_try(i)==12);
        done();
        for (W j=0; j<3; j++) {
            reset(j);
            Pair got=heal(i);
            if (j==1 || (j==2 && i>7)) require(!got.value && got.code==12);
            else require(!got.code && got.value==(i>7?166:0));
            done();
        }
    }
    views();
    require(checked(UINT64_MAX, 0) == 33 && checked(UINT64_MAX, 1) == 75);
    require(checked(UINT64_MAX - 17, 1) == UINT64_MAX && checked(89, 3) == 46);
    printf("%zu typed alternatives, local recovery, loans and release paths\n", cases + 4);
}
