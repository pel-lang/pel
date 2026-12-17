#include "rows.h"
#include "slot_client.h"

static int pel_main(void) {
    int r = exercise(sizeof(uint16_t), rows_push16, rows_set16, rows_get16, 0, 0, 0);
    if (r) return r;
    return exercise(sizeof(uint32_t), rows_push32, rows_set32, rows_get32, 0, 0, 0);
}

#include "pel_main.h"
