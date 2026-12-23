#define PACK lz4_best
#define SLOTS 196625
#define PREPARE \
    if (draw(4)) table[0] = (uint16_t)(1 + draw(40)), table[1] = (uint16_t)(4 + draw(100))
#include "lz4_pack.c"
