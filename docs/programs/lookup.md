# Look up keys in a notes file

[`lookup FILE`](../../core/examples/lookup_notes.pel) reads a closed
[notes](notes.md) file once and answers keys from standard input in order.
Each note sets a key to the bytes after the first tab. A note without a
tab deletes the key. The last change wins.

```sh
pel build core/examples/notes.pel notes --out notes
pel build core/examples/lookup_notes.pel lookup --out lookup
```

Append two groups of changes, then send four requests. The third request
asks for the value of `blank`.

```sh
(
  set -eu
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  printf 'red\told\nblue\tsky\n' | ./notes "$d/colors" > /dev/null
  printf 'red\tnew\nblue\nblank\t\n' | ./notes "$d/colors" > /dev/null
  printf 'red\nblue\nblank\nred' | ./lookup "$d/colors"
)
```

```text
+new
-
+
+new
```

Each reply ends in LF. A hit starts with `+` followed by the value, so
a lone `+` means the value is empty. A lone `-` means the key is absent.
A blank request looks up the empty key. A nonempty final request needs
no LF. Empty input sends no requests.

Keys and values can contain NUL, CR and non-UTF-8 bytes. LF separates
records. Tabs after the first belong to the value. A tab in a request
cannot match a stored key. A note starting with a tab sets the empty key
and a blank note deletes it.

## Limits and errors

Use a seekable file that stays unchanged. The command opens it read-only
and checks the [notes format](read_log.md#what-the-command-checks) before
answering any request. It takes no lock and never repairs a damaged tail.
A cut between complete frames can leave a valid shorter file.

The archive can be up to 256 MiB. Each key in a note or request can be
up to 1 MiB. The command uses [temporary pages](../reference.md#temporary-page-allocations)
for the archive, a [growing map](tally.md#using-the-byte-map) and a request
buffer. The map copies keys and stores the byte range of each current
value in the archive. Each insertion takes at least 18 archive bytes,
so dividing the file size by 18 bounds the number of live keys. Including
the archive and index, the mappings reserve about 4.7 times the file size
plus 1 MiB of address space. The map starts with eight active slots.

Status 0 means success, 1 an I/O or memory failure, 2 invalid arguments,
3 an invalid or incomplete archive and 4 a size limit exceeded. A long
request leaves earlier replies in place. A write failure may leave a
partial reply.

The [native tests](../../core/tests/lookup_notes.py) compare replies with
a dictionary, restart the writer and exercise corrupt archives and I/O
errors. The command has no machine-code proof.
