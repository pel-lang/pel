# Serving TCP clients on the loopback interface

[The TCP service](../core/lib/tcp_service.pel) lets a single Pel application handle up to 256 clients on `127.0.0.1`. It uses nonblocking sockets and the system event queue. The application chooses how to split requests and when a reply may be sent. See [the echo service](../core/tests/tcp_echo.pel) for both newline and binary length framing.

## Storage and lifetime

Import `system` and `tcp_service`. Choose `clients` between 1 and 256 and `width` between 1 and 1,048,576 bytes. Allocate the following three slices once and keep them until shutdown.

| Slice | Type | Minimum length |
| --- | --- | --- |
| `t` | `&mut [u64]` | `tcp_cells(clients)` words |
| `input` | `&mut [u8]` | `clients * width` bytes |
| `output` | `&mut [u8]` | `clients * width` bytes |

`tcp_cells` returns zero for an invalid client count. `tcp_start(t, port, clients, width)` opens a listener on the requested nonzero TCP port. On failure it returns an error and closes any descriptors it opened. After success keep the metadata private to the library and call `tcp_stop(t)` on every exit, including errors. Stop closes all clients and the listener immediately and discards pending replies. Stop can be called again.

## One turn

1. Call `let turn = tcp_next(t, input, output)?;` inside an I/O loop. It waits for a nonempty request prefix. Slots start at zero. Reset any application state for the slot when `turn.fresh` is true. A slot can be reused after any disconnect.
2. Borrow the pending bytes with `let request = tcp_request(t, input, turn.slot);` and the full reply window with `let mut reply = tcp_reply(t, output, turn.slot);`. Parse one or more frames, initialize exactly the reply bytes to send and finish using both loans. The window may contain bytes left by an earlier call.
3. Call `tcp_advance(t, input, turn.slot, used, written, closing)?;`. It consumes that many request bytes and queues the first `written` bytes of the reply window. Leave both buffers to the service until the next turn. No further turn for that slot is delivered until the queued bytes have been accepted by the socket or the connection has closed.

| Advance | Effect |
| --- | --- |
| `used > 0`, `written == 0` | Consume input without a reply. Any suffix can be delivered immediately. |
| `used == 0`, `written == 0` | Keep the prefix and wait for more input. A full window or end of stream closes that client. |
| `used == 0`, `written > 0` | Send a chunk and deliver the same request again. Keep progress in the application. |
| `closing == true` | Close after the queued reply, immediately if it has zero bytes. Discard any trailing requests. |

A complete frame at exactly `width` bytes fits. A frame still incomplete at that size cannot grow. The transport moves a retained suffix only when it needs more input. It rotates turns among buffered slots and polls without waiting when work is already available. Otherwise it sleeps in the event queue. A client that stops reading holds at most one pending output window. It cannot prevent another connected client from making progress.

An excess connection is closed when every slot is occupied. There is no automatic eviction or idle deadline. A stalled connection can retain its slot indefinitely, including after a peer disappears if the operating system still reports the socket as established. A reset during a large upload on macOS can have this effect. The service provides no delivery guarantee after a disconnect and no persistence or authentication.

## Native test

From the source root on an AArch64 machine, build the Pel test application and run the loopback clients.

```sh
bin/pel build core/tests/tcp_echo.pel echo_service --out echo-service \
  --room t=16384 --room input=67108864 --room output=67108864
python3 -IB core/tests/tcp_service.py ./echo-service
```

The suite tests two framing policies, 48 simultaneous clients, a full listener, socket reuse, fragmented and pipelined messages, partial input at EOF, slow readers and resets. These are execution tests. The service has no formal proof.
