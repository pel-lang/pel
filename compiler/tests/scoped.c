#include "host.h"

typedef struct { size_t value, code; } Pair;
extern Pair exits(size_t *,size_t,size_t,size_t,size_t);
extern Pair export_buffer(size_t *,size_t,size_t);
static size_t cases;

static void run(size_t mode, size_t refuse, size_t mask) {
    size_t got[24] = {0}, want[24] = {0}, freed[12] = {0};
    size_t k = 0, f = 0, code = 0, value = 0;
    reset(0);
    Pair result = exits(got, 24, refuse, mask, mode);
    clean();
    want[k++] = 1;
    if (refuse == 1) {
        code = 61;
    } else {
        want[k++] = 2;
        if (refuse == 2) {
            code = 62;
        } else {
            if (mode == 1) code = 41;
            if (mode == 2) { value = 7; code = 42; }
            if (mode == 3) code = 33;
            if (mode == 5) code = 51;
            if (mode == 4 || mode == 6) {
                for (int i = 0; !code && i < (mode == 4 ? 1 : 2); i++) {
                    want[k++] = 3;
                    freed[f++] = 3;
                    if (refuse == 3) {
                        code = 63;
                    } else {
                        if (mode == 4) want[k++] = 5;
                        want[k++] = 103;
                        if (mask & 8) code = 83;
                    }
                }
            }
            if (!code) want[k++] = 8;
            freed[f++] = 10;
            want[k++] = 102;
            if (!code && (mask & 4)) code = 82;
        }
        freed[f++] = 2;
        freed[f++] = 9;
        want[k++] = 101;
        if (!code && (mask & 2)) code = 81;
    }
    freed[f++] = 1;
    if (!code) value = 19;
    require(result.value == value && result.code == code);
    require(!memcmp(got, want, sizeof got));
    require(releases == f && attempts == f);
    require(!memcmp(freed, release_order, f * sizeof *freed));
    cases++;
}

extern Pair reply(size_t *,size_t,const uint8_t *,size_t,size_t);

static void combined(void) {
    for (size_t n=0;n<=3;++n) {
        for (size_t length=0;length<=278;length+=139) {
            const uint8_t message[]={77,(uint8_t)(length>>8),(uint8_t)length};
            for(size_t mask=0;mask<=14;mask+=2) for(size_t fail=0;fail<5;fail++) {
                size_t log[12]={0}, want[12]={0}, at=0, code=0, value=0;
                reset(fail);
                Pair r=reply(log,12,message,n,mask);
                clean();
                if(n<3) {
                    want[at++]=3;
                    if(fail==1) code=12;
                    else {
                        want[at++]=34;
                        want[at++]=103;
                        if(mask&8) code=83;
                        else value=1034;
                    }
                } else {
                    want[at++]=1;
                    if(fail==1) code=12;
                    else {
                        if(fail==2 && length!=0) {
                            want[at++]=12;
                            value=1012;
                        } else {
                            want[at++]=2;
                            if(fail==(length ? 3u : 2u)) code=12;
                            else {
                                want[at++]=102;
                                if(!length) code=34;
                                else if(mask&4) code=82;
                                else value=length+17;
                            }
                        }
                        want[at++]=101;
                        if(!code && (mask&2)) code=81;
                    }
                }
                require(r.value==(code?0:value) && r.code==code);
                require(!memcmp(log,want,sizeof log));
                cases++;
            }
        }
    }
}

extern Pair route(size_t *, size_t, size_t, size_t, size_t);

static void routed(size_t flags, size_t width, size_t fault, size_t fail) {
    size_t got[12] = {0}, want[12] = {0}, free_order[6] = {0};
    size_t used = 0, count = 0, code = fail ? 12 : 0;
    reset(fail);
    Pair result = route(got, 12, flags, width, fault);
    clean();
    size_t done = fail ? fail - 1 : 5;
    int left = done >= 1, right = done >= 2, tail = done >= 3;
    if (tail) want[used++] = 1;
    if (done >= 4) {
        if (flags & 1) {
            free_order[count++] = 11;
            left = 0;
        }
        want[used++] = 2;
        if (done == 5) {
            if (flags & 2) {
                want[used++] = 17;
                free_order[count++] = 17;
                right = 0;
            }
            if (flags & 4) {
                code = 49;
            } else {
                if (width != SIZE_MAX) {
                    free_order[count++] = 29;
                    tail = 0;
                }
                want[used++] = width == SIZE_MAX ? 75 : width == 1 ? 76 : 29;
                if (flags & 8) code = 50;
            }
            want[used++] = 102;
            if (!code && (fault & 4)) code = 82;
            free_order[count++] = 2;
        }
        want[used++] = 101;
        if (!code && (fault & 2)) code = 81;
        free_order[count++] = 1;
    }
    if (tail) free_order[count++] = 29;
    if (right) free_order[count++] = 17;
    if (left) free_order[count++] = 11;
    require(result.code == code && result.value == (code ? 0 : 53));
    require(!memcmp(got, want, sizeof got));
    require(count == done && releases == count && attempts == done + (fail != 0));
    require(!memcmp(free_order, release_order, count * sizeof *free_order));
    cases++;
}

extern Pair epochs(size_t, size_t, size_t);

static void epoch(size_t width, size_t stop, size_t skip, size_t fail) {
    size_t want[9], free_count = 0, attempts_wanted = 1, value = 0;
    reset(fail);
    Pair r = epochs(width, stop, skip);
    clean();
    int aborted = fail == 1, ticket = !aborted;
    for (size_t i = 0; i < 4 && !aborted; i++) {
        if (++attempts_wanted == fail) {
            aborted = 1;
            break;
        }
        if (++attempts_wanted == fail) {
            want[free_count++] = 11 + i;
            aborted = 1;
            break;
        }
        int early = (skip >> i) & 1;
        if (early || width == SIZE_MAX) {
            want[free_count++] = 11 + i;
        } else {
            want[free_count++] = 21 + i;
            want[free_count++] = 11 + i;
        }
        if (!early) {
            value += width == SIZE_MAX ? 75 : width == 1 ? 37 : 32 + 2 * i;
            if (i == stop) {
                ticket = 0;
                want[free_count++] = 5;
            }
        }
        if (early || width == SIZE_MAX) want[free_count++] = 21 + i;
        if (!ticket) break;
    }
    if (ticket) want[free_count++] = 5;
    require(r.code == (aborted ? 12 : 0) && r.value == (aborted ? 0 : value));
    require(releases == free_count && attempts == attempts_wanted);
    require(!memcmp(want, release_order, free_count * sizeof *want));
    cases++;
}

int main(void) {
    combined();
    const size_t widths[] = {0, 1, SIZE_MAX};
    for (size_t w = 0; w < 3; w++)
        for (size_t stop = 0; stop <= 4; stop++)
            for (size_t skip = 0; skip < 16; skip++)
                for (size_t fail = 0; fail <= 9; fail++)
                    epoch(widths[w], stop, skip, fail);
    for (size_t flags = 0; flags < 16; flags++)
        for (size_t w = 0; w < 3; w++)
            for (size_t fault = 0; fault <= 6; fault += 2)
                for (size_t fail = 0; fail <= 5; fail++)
                    routed(flags, widths[w], fault, fail);
    for (size_t mode = 0; mode <= 6; mode++)
        for (size_t refuse = 0; refuse <= 3; refuse++)
            for (size_t mask = 0; mask <= 14; mask += 2)
                run(mode, refuse, mask);
    size_t log[24];
    for (size_t i = 1; i <= 6; i++) {
        reset(i);
        Pair r = exits(log, 24, 0, 6, 6);
        require(!r.value && r.code == 12 && i == attempts && releases == i - 1);
        clean();
        cases++;
    }
    for (size_t length = 0; length < 5; length++) {
        reset(0);
        Pair r = exits(log, length, 0, 0, 0);
        require(r.code == 34 && r.value == 0);
        clean();
        cases++;
    }
    for (size_t failure = 0; failure < 3; failure++) {
        for (size_t mask = 0; mask <= 2; mask += 2) {
            reset(failure);
            Pair r = export_buffer(log, 24, mask);
            require(r.code == (failure ? 12 : mask ? 81 : 0));
            require(r.value == (r.code ? 0 : 91));
            require(releases == (failure ? failure - 1 : 2));
            if (releases) require(release_order[0] == 1);
            if (!failure) require(release_order[1] == 31);
            clean();
            cases++;
        }
    }
    printf("scoped exits %zu, events and cleanup order checked\n", cases);
}
