# Export a KV snapshot as RESP2

`kv_dump SNAPSHOT` writes one binary-safe `SET` request per key to standard
output. Keys and values may be empty or contain any bytes. Order is
unspecified. An empty snapshot produces no requests.

Run from the directory containing `examples`, with Pel on your path.
This example creates a one-key snapshot with the value `A\0B`.

```sh
work=$(mktemp -d)
pel build examples/kv_dump -o "$work/kv_dump"
python3 - "$work/notes.db" <<'PY'
from pathlib import Path
import struct
import sys

Path(sys.argv[1]).write_bytes(struct.pack("<4sIII", b"PKV1", 1, 4, 3) + b"noteA\0B")
PY
"$work/kv_dump" "$work/notes.db" > "$work/notes.resp"
```

Use a stable [KV snapshot](../kv/README.md#snapshot-behavior). The exporter
opens it read-only and never creates a missing snapshot. It checks the
entire file before emitting commands. A malformed file produces an error
on stderr and no commands. Redirect to a different path from the source.
Discard partial output if writing fails.

## Replay into a fresh server

A client can pipe these bytes directly to a RESP2 connection. This example
starts a new [KV server](../kv/README.md), sends the exported commands and
checks the reply for the one key above.

```sh
pel build examples/kv -o "$work/kv"
python3 - "$work" <<'PY'
from pathlib import Path
import socket
import subprocess
import sys

work = Path(sys.argv[1])
with subprocess.Popen([work / "kv", work / "copy.db"], stdout=subprocess.PIPE) as server:
    try:
        port = int(server.stdout.readline())
        with socket.create_connection(("127.0.0.1", port)) as peer:
            subprocess.run([work / "kv_dump", work / "notes.db"], stdout=peer, check=True)
            peer.shutdown(socket.SHUT_WR)
            with peer.makefile("rb") as replies:
                assert replies.read() == b"+OK\r\n"
    finally:
        server.terminate()
PY
```

Replay overwrites matching keys and leaves other keys alone. Each command
takes effect separately. A failed replay can leave some updates applied.

## Check the shared entry-length calculation

Keep [pel.paths](pel.paths) beside the entry file. Its single line,
`../kv`, lets both programs use [snapshot.pel](../kv/snapshot.pel) and
the [RESP encoder](../kv/resp.pel). Retain the entry-length calculation
in both executables and replay one proof against the
[expected result](../kv/entry_end.peli).

```sh
for app in kv_dump kv; do
    pel build "examples/$app" --keep-call entry_end --objects "$work/$app-obj" -o "$work/$app-checked"
done
pel check examples/kv_dump entry_end --keep-call entry_end --exact-result --out "$work/proof"
for app in kv_dump kv; do
    pel verify "$work/proof" examples/kv/entry_end.peli --object "$work/$app-obj/pel.program.o" \
        --program "$work/$app-checked" --python
done
```

This checks the two lengths and the end offset of one snapshot entry.
File validation, duplicate detection, encoding, I/O and replay remain open.
