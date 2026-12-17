#include "entries.h"
#include "slot_client.h"

typedef struct __attribute__((aligned(8))) {
    uint8_t kind;
    uint32_t key;
    uint16_t weight;
} ItemRow;

typedef struct __attribute__((packed)) {
    uint8_t kind;
    uint32_t key;
} Wire;

_Static_assert(sizeof(ItemRow) == 16 && _Alignof(ItemRow) == 8 && offsetof(ItemRow, weight) == 8, "ItemRow");
_Static_assert(sizeof(Wire) == 5 && _Alignof(Wire) == 1, "Wire");

static int pel_main(void) {
    int r = exercise(sizeof(ItemRow), entries_pushitem, entries_setitem, entries_getitem,
                     entries_keyitem, offsetof(ItemRow, key), 0);
    if (r) return r;
    return exercise(sizeof(Wire), entries_pushwire, entries_setwire, entries_getwire,
                    entries_keywire, offsetof(Wire, key), 1);
}

#include "pel_main.h"
