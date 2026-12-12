#include "pel_commands.h"
#include "pel_lines.h"

static pel_ledger ledger;

static int answer(const uint8_t *line, size_t n) {
    uint8_t out[16];
    size_t size = n > 255 ? pel_text(out, "invalid") : pel_command(&ledger, line, n, out);
    return pel_reply(out, size);
}

static int pel_main(void) {
    pel_ledger_init(&ledger);
    return pel_lines(answer);
}

#include "pel_main.h"
