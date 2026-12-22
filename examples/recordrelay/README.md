# Buffered record relay

The command borrows two nonblocking connected streams on Linux ARM64,
descriptors 3 and 4. It uses the [recordio protocol](../README.md#sharing-a-decoder).
Each complete request produces a single count byte.

Pass the read end of a control pipe as descriptor 5. Keep the write end
open and quiet until cancellation. Writing a byte or closing the last
writer signals the relay. Any nonzero event on this row, including an
error, takes priority over data readiness. The relay leaves the control
byte unread.

Keep all descriptors distinct and open for the duration of the command.
Do not run competing readers or writers. Ignore `SIGPIPE` in the parent
so a disconnected write can return an error.

Each stream owns a 4,096-byte window, a three-byte decoder state and two offsets. A read uses the window only after its previous reply has drained. Decoding reuses the front of the window for replies. The interval between the offsets holds exactly the bytes still to send. If both peers are ready, the previous dispatch gives the other peer priority.

The relay polls for output while a reply is pending. A short write advances only the lower bound. A retry on EAGAIN or EINTR preserves the suffix and any deferred protocol error. A malformed record stops new reads for that peer. Earlier complete replies remain eligible to drain. A truncated final record is an error at EOF.

| Phase | Next action |
| --- | --- |
| 0 | Clean EOF |
| 1 | Stop after a read error |
| 2 | Read into an empty window |
| 3 | Stop after malformed input and a drained reply |
| 4 | Stop after a truncated record at EOF |
| 5, 6 | Send the remaining bytes for valid or malformed input |
| 7, 8 | Retain the suffix after a write error for valid or malformed input |

## Exit status

| Status | Reason |
| --- | --- |
| 0 | Both peers reached clean EOF |
| 1 | Malformed or truncated input |
| 2 | A 250 ms wait expired while a peer still needed service |
| 3 | The control row signaled cancellation |
| 4 | A terminal read or write error, including a disconnected writer |
| 5 | A hard poll error |

Each retry starts a fresh wait. A stopped peer can leave the other peer
active. [Status selection](relay_status.pel) gives clean completion
priority, then cancellation, poll failure, timeout, transfer failure
and protocol failure. The command does not close inherited descriptors
or print diagnostics.

## What the proof covers

Each [`throughout` clause](main.pel) checks the corresponding stream
after every observed transfer. The bytes accepted by the kernel must
form a prefix of the replies due up to the first invalid input byte.
This holds even before the program updates the cursor and when the
call never returns.

At dispatch boundaries the bytes sent followed by the pending slice
equal the replies due. On return, `reply_retained` accounts for an
abandoned suffix in the local window. `reply_accounted` bounds its size.
The observed transfers and [last wait](wake.peli) determine the exit
status. The transfer log omits failed attempts and individual error
numbers. It cannot tell how many retries took place.

Progress depends on the process being scheduled, readiness and the
peers continuing to transfer data. There is no delivery deadline.

## Decoder boundary

[The scheduler](rounds.pel) starts each stream with
[`frame_reset`](frame_reset.pel). At end of input,
[`read_pending`](read_pending.pel) asks [`frame_finished`](frame_finished.pel)
whether the last record is complete. The [adapter](decoder.peli) connects
those operations to the three-byte state used by this decoder.

The scheduler's [`using` clause](../../docs/reference.md#choosing-proof-inputs)
lists the operations and laws available to its proof. It can reason about
combining two chunks, retaining a partial write and stopping on malformed
input without inspecting a selector byte. The entry point still proves
the concrete completion condition for both streams.

## Check the relay

From the source checkout on Apple silicon, use a matching Pel installation, Go, Swift and an uncompressed Linux ARM64 kernel. Choose a fresh work directory.

```sh
python3 -IB hol/recordrelay.py --bin ./kit/bin --work ./relay-check \
  --kernel "$PEL_LINUX_KERNEL" --guest-verifier ./linux-kit/bin/pel-verify
```

The runner stages the application with its local record library. It
checks the linked images and both proof graphs with the Go and Python
checkers and verifies the deliveries again in the guest. It also checks
that advancing a cursor by one extra byte, forgetting a deferred error,
polling the wrong control row, sending the other peer's buffer or
crossing the two observed streams fails at the corresponding obligation.
The receipts and test outcomes are in `relay-check/result.json`.
Use `--host-only` in place of the kernel and guest verifier options to
skip guest execution.

The guest fills one socket until even a one-byte write would block. It waits for the command to consume 4,096 bytes from that peer and requires two replies on the other socket before it drains the fill. It then checks all 63 pending reply bytes and the next turn against an independent decoder. The same scenarios run with the sockets exchanged. Separate one-page pipe cases force short writes and retries through the same `write_pending` operation with larger buffers.
