#include "fifo.h"

static uint64_t sample(size_t i) {
    return UINT64_MAX - 23 * i - 1;
}

static int check(size_t cap, size_t head, size_t count) {
    uint8_t bytes[25], out8[25];
    uint64_t words[25], out64[25];
    uint64_t sb[4], sw[4];
    for (size_t trial = 0; trial < 2 + 19 + (21 - cap); ++trial) {
        for (size_t i = 0; i < 25; ++i) {
            bytes[i] = (uint8_t)sample(i);
            words[i] = sample(i);
            out8[i] = (uint8_t)i;
            out64[i] = i;
        }
        sb[0] = sw[0] = 963;
        sb[1] = sw[1] = head;
        sb[2] = sw[2] = count;
        sb[3] = sw[3] = 245;
        size_t start = head, size = count, moved = 0, slot = 25;
        size_t old = cap - head, dest = 25, end = 25;
        if (trial == 0) {
            size_t added = count < cap;
            if (fifo_offer8(sb + 1, 2, bytes + 1, cap, UINT8_MAX) != added) return 1;
            if (fifo_offer64(sw + 1, 2, words + 1, cap, UINT64_MAX) != added) return 2;
            if (added) slot = 1 + (head + count) % cap;
            size += added;
        } else if (trial == 1) {
            moved = count != 0;
            if (fifo_poll8(sb + 1, 2, bytes + 1, cap, out8 + 1, 1) != moved) return 3;
            if (fifo_poll64(sw + 1, 2, words + 1, cap, out64 + 1, 1) != moved) return 4;
        } else if (trial < 21) {
            size_t limit = trial - 2;
            moved = count < old ? count : old;
            if (moved > limit) moved = limit;
            if (fifo_drain8(sb + 1, 2, bytes + 1, cap, out8 + 1, limit) != moved) return 5;
            if (fifo_drain64(sw + 1, 2, words + 1, cap, out64 + 1, limit) != moved) return 6;
        } else {
            size_t next = cap + trial - 21;
            if (fifo_expand8(sb + 1, 2, bytes + 1, next, cap) != next) return 7;
            if (fifo_expand64(sw + 1, 2, words + 1, next, cap) != next) return 8;
            if (count > old && next > cap) {
                start = next - old;
                dest = start + 1;
                end = next + 1;
            }
        }
        if (moved) {
            start = (head + moved) % cap;
            size -= moved;
        }
        if (sb[0] != 963 || sw[0] != 963 || sb[3] != 245 || sw[3] != 245) return 9;
        if (sb[1] != start || sw[1] != start || sb[2] != size || sw[2] != size) return 10;
        for (size_t i = 0; i < 25; ++i) {
            size_t source = i >= dest && i < end ? head + 1 + i - dest : i;
            uint64_t value = slot == i ? UINT64_MAX : sample(source);
            uint64_t selected = i && i <= moved ? sample(head + i) : i;
            if (bytes[i] != (uint8_t)value || words[i] != value) return 11;
            if (out8[i] != (uint8_t)selected || out64[i] != selected) return 12;
        }
    }
    return 0;
}

static int pel_main(void) {
    for (size_t cap = 0; cap <= 16; ++cap) {
        for (size_t head = 0; head < (cap ? cap : 1); ++head) {
            for (size_t count = 0; count <= cap; ++count) {
                int rc = check(cap, head, count);
                if (rc) return rc;
            }
        }
    }
    return 0;
}

#include "pel_main.h"
