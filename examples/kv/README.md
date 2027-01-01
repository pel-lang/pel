# A small persistent RESP2 server

Run from the directory containing `examples`, with Pel on your path.
The server takes one snapshot path. It opens the file or creates an
empty snapshot, listens on `127.0.0.1` with an OS-assigned port and prints
the decimal port followed by a newline. Keep the file in a trusted local
directory and run only one server per path.

```sh
work=$(mktemp -d)
pel build examples/kv --keep-call bulk_end --objects "$work/objects" -o "$work/kv"
```

This Python client pipelines three requests on a single connection.
It stops the server, starts a fresh process and reads the binary value again.

```sh
python3 - "$work" <<'PY'
from pathlib import Path
import socket
import subprocess
import sys

work = Path(sys.argv[1])

def exchange(data):
    with subprocess.Popen([work / "kv", work / "notes.db"], stdout=subprocess.PIPE) as server:
        try:
            port = int(server.stdout.readline())
            with socket.create_connection(("127.0.0.1", port), timeout=5) as peer:
                peer.sendall(data)
                peer.shutdown(socket.SHUT_WR)
                with peer.makefile("rb") as replies:
                    return replies.read()
        finally:
            server.terminate()

ping = b"*1\r\n$4\r\nPING\r\n"
put = b"*3\r\n$3\r\nSET\r\n$4\r\nnote\r\n$3\r\nA\x00B\r\n"
get = b"*2\r\n$3\r\nGET\r\n$4\r\nnote\r\n"
print(exchange(ping + put + get))
print(exchange(get))
PY
```

Expect `b'+PONG\r\n+OK\r\n$3\r\nA\x00B\r\n'` followed by
`b'$3\r\nA\x00B\r\n'`. To leave the server running, start
`"$work/kv" "$work/notes.db"`. In another terminal, set `port` to its
printed number. An optional client command is
`redis-cli -2 -h 127.0.0.1 -p "$port" PING`. Stop the server with Ctrl-C.

## Protocol and limits

The [request parser](resp.pel) accepts RESP2 arrays of one to three bulk
strings. Use unsigned decimal lengths with no leading zeroes except for
zero itself. Headers and bulk payloads end in CRLF. There is no inline
syntax. Command names are ASCII and case insensitive. Keys and values
are byte strings, including empty strings and embedded zero bytes.

| Command | Reply |
| --- | --- |
| `PING` | `+PONG` |
| `PING message` | The message as a bulk string |
| `GET key` | A bulk string, or `$-1` for a missing key |
| `SET key value` | `+OK` after publishing the snapshot |
| `DEL key` | `:1` after deletion or `:0` for a missing key |

The limits are 132,224 bytes per frame including headers, 131,072
bytes per bulk string and 1,024 bytes per key.

Invalid framing or an oversized request ends the session with an error.
A write-side EOF with a partial request also reports an error. Earlier
complete requests still take effect. An unsupported command, wrong arity
within the array limit, overlong key, full database or failed update
returns an error and leaves the connection usable. A disconnected peer
may miss its reply.

## Concurrent clients

The [connection loop](main.pel) serves up to 16 local clients. Each
has a 132,224-byte input buffer and a reply buffer of the same size.
One turn handles a nonblocking read or write and at most one command.
While a reply is pending, the server waits for that socket to become
writable and continues serving other clients. It resumes at the first
unsent byte. After the reply it checks for another buffered request
before reading again.

Commands run one at a time against the shared store. Requests on one
connection keep their order. Requests from different clients can
interleave, even within a pipeline. A GET reply keeps the value it
read if another client changes the key before the reply finishes.
Snapshot publication is synchronous and can delay all clients.

When all slots are busy, new connections wait in the OS backlog until
a slot opens. A full backlog can prevent a connection. Use trusted local
clients only. Idle clients can hold slots indefinitely. There is no
authentication, encryption, timeout or file locking.

From a source checkout, `python3 -IB core/tests/kv_clients.py -v` tests
stalled readers and writers, slot reuse, failed updates and recovery
in the default and `--without-search` builds.

## Snapshot behavior

The [store](snapshot.pel) holds at most 256 keys. The complete file
must fit in 1,048,576 bytes. It starts with `PKV1` and an entry count.
Each entry has key and value lengths, then the key and value bytes.
All counts and lengths use little-endian unsigned 32-bit integers.
Order is unspecified. Startup rejects truncation, duplicate keys, bad
headers, oversized fields and trailing bytes. There is no checksum.

For an update, `byte_map.visit` copies the live entries into a separate
map. A second traversal writes the changed map through `publish_replace`.
Only after publication does it replace the live map. This costs a full
copy and rewrite per change. Both maps must fit in memory. A rejected
write leaves the old map available. A missing-key delete skips the write.

Creation uses a hard link. Replacement syncs and closes a temporary file
before renaming it over the destination. Use a regular file on a local
filesystem with those operations. Replacement changes the inode and can
change its permissions. Interruption may leave a temporary file or an
update without a reply. The directory is never synced. Power-loss
durability and recovery of damaged files are outside this example.

## Check the linked length calculation

The build above retains a direct call to `bulk_end`. Given `start <= limit`,
it returns zero when the buffered bytes cannot hold the payload and its
two trailing bytes. Otherwise it returns the offset just past them.
Review the [declaration in the parser](resp.pel) against the following
recipient declaration. Use a new proof directory for each check.

```sh
cat > "$work/bulk_end.peli" <<'PELI'
fn bulk_end(start: usize, length: usize, limit: usize) -> usize
    stack 0
    requires start <= limit
    ensures limit - start < 2 ==> result == 0,
        limit - start >= 2 && length > limit - start - 2 ==> result == 0,
        limit - start >= 2 && length <= limit - start - 2 ==> result == start + length + 2;
PELI
pel check examples/kv bulk_end --keep-call bulk_end --out "$work/proof"
pel verify "$work/proof" "$work/bulk_end.peli" --object "$work/objects/pel.program.o" \
    --program "$work/kv" --python
```

Both readers check the linked helper. The caller's bounds, the actual
CRLF bytes, command handling, persistence and complete server remain
open. To inspect the obligations first, run
`pel goals examples/kv bulk_end --keep-call bulk_end`. It exits 1 while
they are pending. In a source checkout, `python3 -IB core/tests/kv.py -v`
runs the loopback tests in the default and `--without-search` builds
and checks both linked helpers in separate builds.

## Check a snapshot entry

On startup, [the decoder](snapshot.pel) calls `entry_end(data, pos)` for
each entry. It reads two little-endian 32-bit lengths at byte offsets
`pos` and `pos + 4`. For a short header, an oversized key or value,
or a truncated payload, it returns the pair `(0, 1002)`. On success
the first word is the offset just past the value and the second is
zero. An empty key and empty value form a valid eight-byte entry
ending at `pos + 8`.

The function has no handwritten postcondition. Review the generated
cases against the [recipient declaration](entry_end.peli). This example
uses the default build and the same `work` directory as above.

```sh
pel build examples/kv --objects "$work/entry-objects" -o "$work/kv-entry"
pel define examples/kv entry_end --exact-result
pel check examples/kv entry_end --exact-result --out "$work/entry-proof"
pel verify "$work/entry-proof" examples/kv/entry_end.peli --object "$work/entry-objects/pel.program.o" \
    --program "$work/kv-entry" --python
```

This checks one entry's length fields and end offset. The caller still
splits the key from the value and checks the file signature, entry count,
duplicate keys and trailing bytes. Those checks, map updates and file
operations remain outside the proof.

## Check the command reader

The [`verb` function](resp.pel) returns `false` when the lengths
differ. Otherwise it tests `(data[i] | 32) == name[i]` at every
position. Only the command byte changes. For example, `A` matches
`a`, but `a` does not match `A`. The same bit is set on nonletters.

Keep the function as a call so that its complete body has a symbol
in the executable.

```sh
verb_work=$(mktemp -d)
pel define examples/kv resp.verb --exact-result --keep-call resp.verb > "$verb_work/verb.peli"
pel build examples/kv --keep-call resp.verb --objects "$verb_work/objects" -o "$verb_work/kv"
pel check examples/kv resp.verb --exact-result --keep-call resp.verb --out "$verb_work/proof"
```

Read the declaration before accepting it. Then check the proof
against the object and executable from the separate build.

```sh
pel verify "$verb_work/proof" "$verb_work/verb.peli" --object "$verb_work/objects/pel.program.o" --program "$verb_work/kv"
```

This covers the result from the start of `verb` through its return.
The caller chooses the two slices. Parsing, dispatch and the server's
response remain open.

## Check the PING comparison

In [`execute`](main.pel), the call `verb(command, "ping")` compares four
letters without regard to ASCII case. The [source loop](resp.pel) sets
bit 5 before comparing each byte to a lowercase letter. The
[recipient declaration](ping.peli) clears the same bit with `0xdf`
and compares each byte to its uppercase letter.

Build with the default search settings and ask Pel to find the
comparison in the linked executable.

```sh
ping_work=$(mktemp -d)
pel build examples/kv -o "$ping_work/kv"
pel sites examples/kv/ping.peli --program "$ping_work/kv" --expressions --out "$ping_work/sites"
```

Review the mapping before using it. In the AArch64 build with one
match in `pel_local_execute`, the six instructions start at byte 100
and end just before byte 124. The inputs `[5, null, 0]` place the
slice address in `x5` and the byte position in `x0`. The length is
quantified because the comparison reads no length register.
The result goes in `x10`. If the layout changes, use the site
selected for your executable.

```sh
site="$ping_work/sites/0.json"
pel check examples/kv/ping.peli --program "$ping_work/kv" --site "$site" --out "$ping_work/proof"
pel verify "$ping_work/proof" examples/kv/ping.peli --program "$ping_work/kv" --site "$site" --python
```

Both readers check that the result is true exactly when the next four
bytes spell PING in any ASCII case, with memory unchanged. The proof
assumes execution starts at the selected instructions with a readable
slice and at least four bytes left at the given position. How the
caller reaches this point, checks the command length and arity, and
sends the reply remains open.
