#include "net.h"

uint64_t udp_open(uint64_t *t, uint64_t tn, const uint64_t *k, uint64_t kn);
uint64_t udp_bind(uint64_t *t, uint64_t tn, uint64_t port);
Two udp_step(uint64_t *t, uint64_t tn, const uint8_t *p, uint64_t pn, uint8_t *d, uint64_t dn);
Two udp_send(uint64_t *t, uint64_t tn, uint8_t *d, uint64_t dn, const uint8_t *s, uint64_t sn, uint64_t peer, uint64_t port);

uint64_t net_open(uint64_t *t, uint64_t tn, uint8_t *m, uint64_t mn, const uint64_t *k, uint64_t kn) {
    (void)m, (void)mn;
    return udp_open(t, tn, k, kn);
}

uint64_t net_bind(uint64_t *t, uint64_t tn, uint64_t port) { return udp_bind(t, tn, port); }

Two net_step(uint64_t *t, uint64_t tn, uint8_t *m, uint64_t mn, const uint8_t *p, uint64_t pn, uint8_t *d, uint64_t dn) {
    (void)m, (void)mn;
    return udp_step(t, tn, p, pn, d, dn);
}

Two net_datagram(uint64_t *t, uint64_t tn, uint8_t *d, uint64_t dn, const uint8_t *s, uint64_t sn, uint64_t peer, uint64_t port) {
    return udp_send(t, tn, d, dn, s, sn, peer, port);
}

#include "net.c"
