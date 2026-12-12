#ifndef PEL_BROKER_H
#define PEL_BROKER_H
#include "mail.h"
#include "pel_actors.h"

enum { PEL_MAIL_OFFER = 0, PEL_MAIL_RECEIVE = 2, PEL_MAIL_SEAL = 4, PEL_MAIL_ACCEPTED = 1, PEL_MAIL_END = 2 };

static inline int pel_mail_message(int fd, uint8_t type, uint8_t value) {
    uint8_t frame[] = {type, value};
    return pel_actor_write(fd, PEL_SOCKET, frame, sizeof frame);
}

static inline int pel_broker(int producer, int consumer) {
    static uint8_t state[264];
    uint8_t request[2], cap = 7, empty = 0;
    int sending = 0, reading = 0, sealed = 0;
    if (mail_init(&cap, 1, state, sizeof state) != 1) return 1;
    for (;;) {
        if (sending && mail_send(&empty, 0, state, sizeof state)) {
            if (pel_mail_message(producer, PEL_MAIL_ACCEPTED, 0)) return 1;
            sending = 0;
        }
        if (reading) {
            size_t got = mail_receive(&empty, 0, state, sizeof state);
            if (got == 2) return pel_mail_message(consumer, PEL_MAIL_END, 0);
            if (got) {
                size_t value = mail_consume(&empty, 0, state, sizeof state);
                if (value > 255 || pel_mail_message(consumer, PEL_MAIL_ACCEPTED, (uint8_t)value)) return 1;
                reading = 0;
                continue;
            }
        }
        int ready = pel_actor_ready(sending || sealed ? -1 : producer, reading ? -1 : consumer);
        if (ready <= 0) return 1;
        if (ready & 1) {
            if (pel_actor_read(producer, request, 2)) return 1;
            if (request[0] == PEL_MAIL_OFFER) {
                if (!mail_offer(request + 1, 1, state, sizeof state)) return 1;
                sending = 1;
            } else if (request[0] == PEL_MAIL_SEAL) {
                if (!mail_seal(&empty, 0, state, sizeof state) || pel_mail_message(producer, PEL_MAIL_ACCEPTED, 0)) return 1;
                sealed = 1;
            } else return 1;
        }
        if (ready & 2) {
            if (pel_actor_read(consumer, request, 2) || request[0] != PEL_MAIL_RECEIVE) return 1;
            reading = 1;
        }
    }
}

#endif
