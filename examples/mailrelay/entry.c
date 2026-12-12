#include "pel_broker.h"

static int produce(int fd) {
    uint8_t input[1024], reply[2];
    for (;;) {
        long n = pel_io_read(0, input, sizeof input);
        if (n == -PEL_INTERRUPTED) continue;
        if (n < 0) return 1;
        if (!n) break;
        for (long i = 0; i < n; i++) {
            if (pel_mail_message(fd, PEL_MAIL_OFFER, input[i]) || pel_actor_read(fd, reply, 2) || reply[0] != PEL_MAIL_ACCEPTED) return 1;
        }
    }
    return pel_mail_message(fd, PEL_MAIL_SEAL, 0) || pel_actor_read(fd, reply, 2) || reply[0] != PEL_MAIL_ACCEPTED;
}

static int consume(int fd) {
    uint8_t reply[2];
    for (;;) {
        if (pel_mail_message(fd, PEL_MAIL_RECEIVE, 0) || pel_actor_read(fd, reply, 2)) return 1;
        if (reply[0] == PEL_MAIL_END) return 0;
        if (reply[0] != PEL_MAIL_ACCEPTED || pel_actor_write(1, PEL_FILE, reply + 1, 1)) return 1;
    }
}

static int pel_main(void) {
    return pel_actors(produce, consume, pel_broker);
}

#include "pel_main.h"
