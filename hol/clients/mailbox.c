#include "mail.h"

#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)

enum { OFFER, SEND, RECEIVE, CONSUME, SEAL };
enum { DEPTH = 8, OPERATIONS = 65536, BYTES = 264 };

typedef struct {
    uint8_t bytes[BYTES + 2];
    size_t accepted, returned, queued;
    int sending, held, sealed;
    uint8_t capacity;
} model;

static model frames[DEPTH + 1];
static uint8_t messages[OPERATIONS + 512], before[BYTES];
static uint32_t seed = 49774682;

static uint32_t random_word(void) {
    seed = seed * 1664525u + 1013904223u;
    return seed >> 3;
}

static int audit(model *m) {
    const uint8_t *h = m->bytes + 1;
    CHECK(h[-1] == 99 && h[BYTES] == 99);
    CHECK(m->accepted == m->returned + m->held + m->queued + m->sending);
    size_t first = m->returned + m->held;
    CHECK(h[0] == m->queued && h[1] == first % 256 && h[2] == m->capacity);
    CHECK(h[3] == m->sealed && h[4] == m->sending && h[6] == m->held);
    if (m->held) CHECK(h[7] == messages[m->returned]);
    if (m->sending) CHECK(!m->sealed && h[5] == messages[m->accepted - 1]);
    for (size_t i = 0; i < m->queued; i++) CHECK(h[8 + (first + i) % 256] == messages[first + i]);
    return 0;
}

static int start(model *m, uint8_t capacity) {
    m->accepted = m->returned = m->queued = 0;
    m->sending = m->held = m->sealed = 0;
    m->capacity = capacity;
    for (size_t i = 0; i < sizeof m->bytes; i++) m->bytes[i] = 99;
    CHECK(mail_init(&capacity, 1, m->bytes + 1, BYTES) == 1);
    return audit(m);
}

static int step(model *m, int op, uint8_t value) {
    uint8_t *h = m->bytes + 1;
    for (size_t i = 0; i < BYTES; i++) before[i] = h[i];
    size_t expected = 0, got;
    if (op == OFFER) {
        got = mail_offer(&value, 1, h, BYTES);
        if (!m->sending && !m->sealed) {
            CHECK(m->accepted < sizeof messages);
            messages[m->accepted++] = value;
            m->sending = 1;
            expected = 1;
        }
    } else if (op == SEND) {
        got = mail_send(&value, 0, h, BYTES);
        if (m->sending && m->queued < m->capacity) {
            m->sending = 0;
            m->queued++;
            expected = 1;
        }
    } else if (op == RECEIVE) {
        got = mail_receive(&value, 0, h, BYTES);
        if (!m->held && m->queued) {
            m->queued--;
            m->held = 1;
            expected = 1;
        } else if (!m->held && m->sealed) {
            CHECK(m->returned == m->accepted);
            expected = 2;
        }
    } else if (op == CONSUME) {
        got = mail_consume(&value, 0, h, BYTES);
        expected = m->held ? messages[m->returned++] : 256;
        m->held = 0;
    } else {
        got = mail_seal(&value, 0, h, BYTES);
        if (!m->sending) {
            m->sealed = 1;
            expected = 1;
        }
    }
    CHECK(got == expected);
    if (op == CONSUME ? got == 256 : got != 1) {
        for (size_t i = 0; i < BYTES; i++) CHECK(h[i] == before[i]);
    }
    return audit(m);
}

static int explore(int depth) {
    if (depth == DEPTH) return 0;
    for (int op = 0; op <= SEAL; op++) {
        model *prior = frames + depth, *next = prior + 1;
        for (size_t i = 0; i < sizeof *next; i++) ((uint8_t *)next)[i] = ((uint8_t *)prior)[i];
        int status = step(next, op, (uint8_t)random_word());
        if (status) return status;
        status = explore(depth + 1);
        if (status) return status;
    }
    return 0;
}

static int stress(uint8_t capacity) {
    model *m = frames;
    CHECK(!start(m, capacity));
    for (size_t i = 0; i < capacity; i++) {
        CHECK(!step(m, OFFER, (uint8_t)i) && !step(m, SEND, 0));
    }
    CHECK(!step(m, OFFER, 0) && !step(m, SEND, 0) && !step(m, SEAL, 0));
    CHECK(m->sending && !m->sealed && m->queued == capacity);
    for (size_t i = 0; i < OPERATIONS; i++) {
        uint32_t x = random_word();
        int status = step(m, (int)((x >> 22) % 4), (uint8_t)(x >> 8));
        if (status) return status;
    }
    if (m->sending) {
        if (m->held) CHECK(!step(m, CONSUME, 0));
        if (m->queued == capacity) CHECK(!step(m, RECEIVE, 0));
        CHECK(!step(m, SEND, 0));
    }
    CHECK(!step(m, SEAL, 0) && m->sealed);
    CHECK(!step(m, OFFER, 255) && !step(m, SEND, 0));
    size_t remaining = 2 * m->queued + m->held;
    while (remaining) {
        CHECK(!step(m, m->held ? CONSUME : RECEIVE, 0));
        remaining--;
        CHECK(remaining == 2 * m->queued + m->held);
    }
    CHECK(m->returned == m->accepted && m->returned > 4096);
    CHECK(!step(m, RECEIVE, 0) && !step(m, CONSUME, 0));
    return 0;
}

static int pel_main(void) {
    static const uint8_t limits[] = {1, 2, 3, 7, 63, 127, 128, 254, 255};
    for (int cap = 1; cap <= 2; cap++) {
        CHECK(!start(frames, (uint8_t)cap));
        int status = explore(0);
        if (status) return status;
    }
    for (size_t i = 0; i < sizeof limits; i++) {
        int status = stress(limits[i]);
        if (status) return status;
    }
    return 0;
}

#include "pel_main.h"
