# A network stack

[net](../../core/examples/net.pel) speaks ARP, ICMP echo, UDP and TCP over IPv4. It makes no
system call, reads no clock and keeps no global state. The caller owns the state and
moves the packets, so every run can be repeated exactly. **The stack with TCP has no
proof yet, not even for memory safety.** The part below TCP has one, and so has the
table of connections, see [here](#the-stack-without-tcp) and [here](#the-table-of-connections).

```
net_step(t: &mut [u64], m: &mut [u8], p: &[u8], d: &mut [u8]) -> (usize, usize)
```

- `net_open(t, m, k)` prepares the state from the eleven numbers in `k`: the time, the
  own address, the mask, the gateway, the MAC address, the MTU, 14 for Ethernet or 0
  for bare IP packets, two secret random numbers, the number of connections and the
  size of a stream buffer, a power of two from 2048. `m` needs two buffers for each
  connection. IP addresses are the four bytes as they are in a packet, read as a
  little-endian number. Ports are ordinary numbers.
- Before each call the caller writes the time in microseconds into `t[0]`. It never goes
  back and stays below 2^60. `p` is
  one packet from the network, or empty. A call is also due when the time in `t[1]`
  has come, and after `net_send`, `net_receive`, `net_connect` or `net_end`.
- `d` receives the packets to send. Each has its length in 32 bits before it and is
  padded to a multiple of four. The first result is the end of the last packet.
- The second result is a set of bits. 1: `d` was too short, call again with an empty
  `p`. 2: `net_event` has news. 4: `p` holds a datagram for a port that `net_bind`
  opened. Then `t[16]` and `t[17]` are its place and size in `p`, `t[18]` is the
  address of the sender with its port from bit 32, and `t[19]` the own port.
- `net_datagram(t, d, s, peer, port)` writes a datagram. `Again` means that the MAC
  address is not known yet: `d` holds a question, and the caller tries again later.
- Damaged packets, fragments and packets for others are dropped and counted from
  `t[128]`. IP options are skipped. A frame is not padded to the 60 bytes that a
  network card needs.

| TCP call | Effect |
| --- | --- |
| `net_listen(t, port)` | accepts connections on one of up to 32 ports |
| `net_connect(t, ip, port, from)` | the number of a new connection or 0; `from` is the own port or 0 |
| `net_send(t, m, s, id)` | copies as much of `s` as fits and returns how much |
| `net_receive(t, m, s, id)` | reads; `Ended` after the last byte |
| `net_end(t, id, how)` | 0: nothing more to send; 1: also done with the number; 2: reset, or only forget it if both sides have already finished |
| `net_nodelay(t, id, on)` | 1: small pieces leave at once, which a server wants; 0: they wait for the acknowledgement of the last ones, as at the start |
| `net_event(t)` | a connection and bits: 1 open, 2 readable, 4 writable, 8 the peer has finished, 16 ended with the reason from bit 8, 32 accepted |

TCP follows RFC 9293 with window scaling, selective acknowledgements (2018, 6675),
the timer of RFC 6298, the congestion control of RFC 5681 and 6582, the reset rules of
RFC 5961 and initial numbers from SipHash as in RFC 6528. Four ranges can arrive out of
order; more are dropped and sent again. The smallest timer is 200 ms and not 1 s. There
are no timestamps, so a segment delayed by more than 4 GiB of data can be taken for a new
one. There is no keep-alive: a reader whose peer has vanished waits until its caller
gives up. IPv6, fragments, SYN cookies, ECN and CUBIC are missing.

[tcp_state](../../core/examples/tcp_state.pel) states what holds between calls as specification
functions: the order of the positions in the stream, the ranges, the lists, the states
and their order, the timers, and that the buffers hold the bytes of the stream.
`slot_safe` and `cell_safe` are the part that memory safety needs. They hold for free
connections too. The functions for the table and for received bytes are proved to keep
them, the others have contracts without a proof.

The tests run two stacks over a simulated link that drops, repeats, delays, reorders and
damages packets, evaluate these conditions after every call, and send segments made up
around the windows of open connections. Guard pages surround the slices.
`core/tests/net_long.sh FROM COUNT JOBS` does the same for many more seeds. A
connection gives up after 16 attempts without an answer. With a fifth of the packets
lost this can happen by chance, and the test allows it for one stream in 1,000 runs.
The tests also run with [net_plain](../../core/examples/net_plain.pel) in place of
[net_bytes](../../core/examples/net_bytes.pel), which has the same functions without vectors.
[A host for Linux](../../core/tests/net_tap.c) connects the stack to a TAP or TUN device.

A bulk transfer between two stacks over a link in memory, 64 MiB, stream buffers of
256 KiB, on a busy Apple M4 Pro, best of 15 runs, both ends together:

| MTU | Pel, per segment | lwIP 2.2.1, per segment |
| --- | ---: | ---: |
| 1500 | 231 ns, 6.3 GB/s | 237 ns, 6.2 GB/s |
| 9000 | 900 ns, 9.9 GB/s | 812 ns, 10.1 GB/s |

Two runs of the same program differ by about 3 %. With a checksum in NEON, lwIP takes
232 ns and 822 ns. The stack computes checksums and copies with [vectors](../reference.md#vectors).

The work is not equal: lwIP hands packets to its user, who copies them once, while
`net_step` copies into the stream buffer and `net_receive` copies again. A datagram
takes 18 ns without data and 32 ns with 1,472 bytes, checksums included.

Through a TAP device in a Linux container on the same machine, MTU 1500, in Gbit/s,
best of 5 runs of 1 GB:

| Peer of the Linux kernel | to the peer | from the peer |
| --- | ---: | ---: |
| Pel, buffers of 256 KiB | 12.0 | 6.7 |
| Pel, buffers of 4 MiB | 14.2 | 13.0 |
| a second Linux kernel behind another TAP device and a relay | 8.6 | 8.2 |

The table is from before the checksum with vectors. Under a higher load both versions
ran at the same speed. These numbers mostly measure the system call for each packet. The relay needs two for
each packet and the Pel host one, so they do not show that Pel is faster than the
kernel. Over loopback without offloads two sockets of the same kernel reach 22 Gbit/s at this MTU,
and 86 with them.

## The stack without TCP

[net_udp](../../core/examples/net_udp.pel) is the same code for ARP, IPv4, ICMP echo and UDP with
functions of its own and without vectors. **Its four functions are proved memory safe.**
**This does not cover `net.pel`:** `net_step` and `net_datagram` copy and add with the
vector loops of `net_bytes.pel`, which have no proof yet. The proved functions use the
plain loops of `net_plain.pel`.

| Function | As |
| --- | --- |
| `udp_open(t, k)` | `net_open`, with `t` of at least 512 words |
| `udp_bind(t, port)` | `net_bind` |
| `udp_step(t, p, d)` | `net_step` |
| `udp_send(t, d, s, peer, port)` | `net_datagram` |

For the machine code, any packet `p` and any contents of `d`: every access lies inside
the slices of the caller, and every call ends. The calls need `link_right(t)`, which
`udp_open` makes and each call keeps. The caller changes only the time, and keeps it
below 2^60. The proof does not say that the replies are right: the checksums, the
addresses, the answers and the limits on questions and errors are tested.

To check one of them, give `net_plain.pel` in the place of `net_bytes.pel`:

```sh
cd core/examples
../../target/release/pel-core select net_udp.pel udp_step out net_wire.pel net_link.pel net_plain.pel
python3 -IB ../verify.py out/chosen.pel
```

## The table of connections

[net_table](../../core/examples/net_table.pel) runs the functions that manage the connections of
`net.pel`, without packets and without vectors. **`table_run(t, m, p, acts)` is proved
memory safe** for every packet `p` and every list `acts`. The list holds the eleven numbers of `net_open`
and then two numbers for each act: open a connection, find it, make it ready, report an
event, end it, or store the bytes of `p` from any place at any position of its stream.

- The proof covers the machine code: every access lies inside the slices of the caller,
  and every call ends.
- A change of one connection keeps `slot_safe` for all others. This is the lemma that a
  proof of `net_step` needs as well.
- Bytes can arrive in any order, twice, outside the window and after the end of the stream.
- **It does not cover the rest of TCP:** headers, options, acknowledgements, timers,
  states and sending. It does not say that the bytes are the right ones or that a
  connection is found: the tests do.
