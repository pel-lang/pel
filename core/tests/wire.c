#include <arpa/inet.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct seen {
  uint64_t first, second;
};
extern struct seen wire(uint8_t *p, uint64_t len, uint64_t port, uint64_t place,
                        uint64_t stamp);

int main(void) {
  srandom(7);
  for (int i = 0; i < 100000; i++) {
    uint8_t p[24], want[24];
    for (int k = 0; k < 24; k++)
      p[k] = want[k] = (uint8_t)random();
    uint16_t source, port = (uint16_t)random();
    uint32_t place = (uint32_t)random() << 1;
    uint64_t stamp = (uint64_t)random() << 33 ^ (uint64_t)random();
    uint32_t old;
    memcpy(&source, p, 2);
    memcpy(&old, p + 4, 4);
    uint16_t net_port = htons(port);
    uint32_t net_place = htonl(place), high = htonl((uint32_t)(stamp >> 32)),
             low = htonl((uint32_t)stamp);
    memcpy(want + 2, &net_port, 2);
    memcpy(want + 4, &net_place, 4);
    memcpy(want + 8, &high, 4);
    memcpy(want + 12, &low, 4);
    struct seen got = wire(p, 24, port, place, stamp);
    if (got.first != ntohs(source) || got.second != ntohl(old) ||
        memcmp(p, want, 24)) {
      fprintf(stderr, "round %d\n", i);
      return 1;
    }
  }
  return 0;
}
