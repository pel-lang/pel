# Compact a closed timed store

[`live_archive FILE CUTOFF_MS`](../../core/examples/live_archive.pel) writes
a [PelTree1 archive](btree.md#binary-backup-and-restore) to standard output.
Give the cutoff as unsigned decimal Unix milliseconds. The command keeps
persistent records and those with an absolute deadline **after** the cutoff.
It preserves the [format marker](timed_store.md), keys, encoded values and
deadlines byte for byte. A cutoff of zero keeps every record. Dropped
records are absent from the restored file even if its clock moves backward.

Stop the writer first. Build both commands, choose the cutoff and stage the
archive in a new directory. Restore only after a successful export.

```sh
pel build core/examples/live_archive.pel live_archive --out live_archive
pel build core/examples/btree_tool.pel btree \
  --room state=8388608 --room area=33554432 --room room=134217728 --out btree
dir=$(mktemp -d ./backup.XXXXXXXX) &&
./live_archive data.db 1812345678901 > "$dir/live.bin" &&
./btree "$dir/fresh.db" restore < "$dir/live.bin" &&
./btree "$dir/fresh.db" check
```

Keep the original until you have checked the restored database. The
exporter opens only its input file, read-only, and holds the B-tree lock
throughout. Shell redirection can truncate a file before the command starts.
Never redirect onto the source. An I/O error or interruption can leave a
partial archive. Discard the output on any failure.

Before writing, the command checks the tree and free lists, validates all
timed record headers and counts the live entries. It walks the tree again
to emit them in order. It uses 128 cache frames and a 262,684-byte buffer
shared between the page check, record scan and output. This limits the
tree to 2,101,471 logical pages of 4 KiB each and each payload to 256 KiB,
even if expired.

## Back up a disk server

When the restored file will be used by the [disk server](disk_server.md),
add `--disk-server` before the filename. The ordinary command preserves
typed payloads as opaque bytes, including formats used by other programs.

```sh
dir=$(mktemp -d ./backup.XXXXXXXX) &&
./live_archive --disk-server data.db 1812345678901 > "$dir/server.bin" &&
./btree "$dir/fresh.db" restore < "$dir/server.bin" &&
./btree "$dir/fresh.db" check
```

The option checks every retained value during the counting pass. It
accepts strings of up to 262,112 bytes, the largest standalone `GET`
reply payload. Collections must be nonempty and correctly framed.

- Hashes need complete field and value pairs and distinct field names.
  Different fields can hold the same value.
- Sets need distinct members. Lists can repeat elements.
- Sorted sets need distinct members, ordered by score and then by member
  bytes. Infinities are valid. NaNs and stored negative zero are invalid.

Names are compared by exact bytes, even when they share a hash bucket.
An unknown type or incompatible value gives exit status 3 with no archive
bytes. A row expiring at or before the cutoff still needs a valid timed
header, but its payload is omitted and bypasses these application checks.
Successful output is byte-for-byte identical to the ordinary export at
the same cutoff. Checking the export leaves server startup unchanged.

The extra pass over hash and set names uses a reusable table of 65,536
slots and 524,296 bytes of name storage, about 1 MiB in total. The table
is allocated only in this mode. Collisions can require more comparisons.
Large collection replies can still exceed the server's response buffer.

## Exit status

Exit status is 0 on success, 1 for a lock, allocation or I/O failure, 2
for invalid arguments, 3 for a foreign or damaged store, B-tree recovery
fallback or an incompatible retained server record, and 4 for a size limit.

The [archive tests](../../core/tests/live_archive.py) compare the stream
with an independent encoder. The [server tests](../../core/tests/disk_server.py)
reopen restored databases and read the collections. The exporter has no
machine-code proof.
