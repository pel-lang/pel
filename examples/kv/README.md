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

The [connection loop](main.pel) handles short reads and consumes one
complete frame at a time. It retains any following requests in a bounded
input buffer. A frame can contain 132,224 bytes including headers, a
bulk string 131,072 bytes and a key 1,024 bytes. The buffer reserves
twice its logical capacity to keep unread bytes contiguous.

Invalid framing or an oversized request ends the session with an error.
A write-side EOF with a partial request also reports an error. Earlier
complete requests still take effect. An unsupported command, wrong arity
within the array limit, overlong key, full database or failed update
returns an error and leaves the connection usable. A disconnected peer
may miss its reply.

There is one blocking client at a time. An idle client or one that stops
reading can stall the service. Only use this example with trusted local
clients. It has no authentication, encryption, timeouts or file locking.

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
`pos` and `pos + 4`. It returns zero for a missing or short header, an
oversized key or value, or a payload that extends past the input.
Otherwise it returns the absolute offset just past the value. An empty
key and empty value form a valid eight-byte entry ending at `pos + 8`.

Use the same `work` directory as above. This build keeps a direct call
to the snapshot helper. Review the byte limits in the recipient declaration
before replaying the proof.

```sh
pel build examples/kv --keep-call entry_end --objects "$work/entry-objects" -o "$work/kv-entry"
pel check examples/kv entry_end --keep-call entry_end --out "$work/entry-proof"
cat > "$work/entry_end.peli" <<'PELI'
fn entry_end(data: &[u8], pos: usize) -> usize
    stack 0
    ensures pos > data.len() ==> result == 0,
        pos <= data.len() && data.len() - pos < 8 ==> result == 0,
        pos <= data.len() && data.len() - pos >= 8 &&
            (data[pos: le u32] > 1024 || data[pos + 4: le u32] > 131072 ||
             data[pos: le u32] + data[pos + 4: le u32] > data.len() - pos - 8)
            ==> result == 0,
        pos <= data.len() && data.len() - pos >= 8 &&
            data[pos: le u32] <= 1024 && data[pos + 4: le u32] <= 131072 &&
            data[pos: le u32] + data[pos + 4: le u32] <= data.len() - pos - 8
            ==> result == pos + 8 + data[pos: le u32] + data[pos + 4: le u32];
PELI
pel verify "$work/entry-proof" "$work/entry_end.peli" --object "$work/entry-objects/pel.program.o" \
    --program "$work/kv-entry" --python
```

This checks one entry's length fields and end offset. The caller still
splits the key from the value and checks the file signature, entry count,
duplicate keys and trailing bytes. Those checks, map updates and file
operations remain outside the proof.
