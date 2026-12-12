#include "pel_broker.h"

static int barrier[2];

static int send_many(int fd) {
    uint8_t response[2], signal = 1;
    for (size_t i = 0; i < 2048; i++) {
        if (pel_mail_message(fd, PEL_MAIL_OFFER, (uint8_t)i)) return 1;
        if (i == 7 && pel_actor_write(barrier[0], PEL_SOCKET, &signal, 1)) return 1;
        if (pel_actor_read(fd, response, 2) || response[0] != PEL_MAIL_ACCEPTED) return 1;
    }
    return pel_mail_message(fd, PEL_MAIL_SEAL, 0) || pel_actor_read(fd, response, 2) || response[0] != PEL_MAIL_ACCEPTED;
}

static int receive_many(int fd) {
    uint8_t signal, response[2];
    if (pel_actor_read(barrier[1], &signal, 1) || !signal) return 1;
    for (size_t i = 0; i < 2048; i++) {
        if (pel_mail_message(fd, PEL_MAIL_RECEIVE, 0) || pel_actor_read(fd, response, 2)) return 1;
        if (response[0] != PEL_MAIL_ACCEPTED || response[1] != (uint8_t)i) return 1;
    }
    return pel_mail_message(fd, PEL_MAIL_RECEIVE, 0) || pel_actor_read(fd, response, 2) || response[0] != PEL_MAIL_END;
}

static int wait_for_input(int fd) {
    uint8_t byte;
    return pel_actor_read(fd, &byte, 1);
}

static int leave(int fd) {
    return pel_io_shutdown(fd) != 0;
}

static int incomplete(int fd) {
    uint8_t type = PEL_MAIL_OFFER;
    return pel_actor_write(fd, PEL_SOCKET, &type, 1);
}

static int wrong_producer(int fd) {
    return pel_mail_message(fd, PEL_MAIL_RECEIVE, 0);
}

static int wrong_consumer(int fd) {
    return pel_mail_message(fd, PEL_MAIL_SEAL, 0);
}

static int pel_main(void) {
    if (pel_io_pair(barrier)) return 1;
    int status = pel_actors(send_many, receive_many, pel_broker);
    pel_actor_drop(barrier);
    if (status) return 2;
    if (!pel_actors(leave, wait_for_input, pel_broker)) return 3;
    if (!pel_actors(wait_for_input, leave, pel_broker)) return 4;
    if (!pel_actors(incomplete, wait_for_input, pel_broker)) return 5;
    if (!pel_actors(wait_for_input, incomplete, pel_broker)) return 6;
    if (!pel_actors(wrong_producer, wait_for_input, pel_broker)) return 7;
    if (!pel_actors(wait_for_input, wrong_consumer, pel_broker)) return 8;
    return 0;
}

#include "pel_main.h"
