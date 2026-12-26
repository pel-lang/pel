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
records and counts the live entries. It walks the tree again to emit them
in order. It uses 128 cache frames and a 262,684-byte buffer shared between
the page check, record scan and output. This limits the tree to 2,101,471
logical pages of 4 KiB each and each payload to 256 KiB, even if expired.

Exit status is 0 on success, 1 for a lock, allocation or I/O failure, 2
for invalid arguments, 3 for a foreign or damaged store including B-tree
recovery fallback, and 4 for a size limit. The [native tests](../../core/tests/live_archive.py)
compare the stream with an independent encoder and exercise restored data.
The exporter has no machine-code proof.
