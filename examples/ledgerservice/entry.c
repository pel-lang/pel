#include "pel_channel.h"
#include "pel_commands.h"

static pel_channel connection;
static pel_ledger ledger;

static int serve(void) {
    for (;;) {
        int status = pel_channel_poll(&connection, 1024);
        if (status == PEL_EOF) return 0;
        if (status == PEL_WAIT && connection.error == PEL_INTERRUPTED) continue;
        if (status != PEL_FRAME) return 1;
        uint8_t response[16];
        size_t n = pel_command(&ledger, connection.state + 5, connection.state[4], response);
        if (pel_channel_accept(&connection) < 0) return 1;
        if (pel_channel_queue(&connection, response, n) != PEL_FRAME) return 1;
        do {
            status = pel_channel_flush(&connection, 255);
        } while (status == PEL_MORE || (status == PEL_WAIT && connection.error == PEL_INTERRUPTED));
        if (status != PEL_FRAME) return 1;
    }
}

static int pel_main(void) {
    pel_ledger_init(&ledger);
#ifdef __APPLE__
    int on = 1;
    if (setsockopt(0, SOL_SOCKET, SO_NOSIGPIPE, &on, sizeof on)) return 1;
#endif
    if (pel_channel_acquire(&connection, PEL_SOCKET, 0)) return 1;
    int status = serve();
    if (pel_channel_close(&connection)) return 1;
    return status;
}

#include "pel_main.h"
