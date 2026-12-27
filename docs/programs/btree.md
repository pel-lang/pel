# An ordered store in one file

[btree](../../core/examples/btree.pel) keeps keys in order in a B-tree on disk. A committed
write stays when the program or the machine stops at any moment. **It has no
proof yet**, not even for memory safety.

```sh
pel build core/examples/btree_tool.pel btree \
  --room state=8388608 --room area=268435456 --room room=134217728 --out btree
./btree data.db put colour blue
./btree data.db get colour
printf 'a\t1\nb\t2\n' | ./btree data.db load
./btree data.db scan a
./btree data.db check
```

`back` lists downwards from a key or from the end. `del` removes a key.
`check` reads the whole tree and the free lists. The status is 1 for a
missing key and 2 for damage or a failed call.

## Load tab-separated rows

`load [N]` reads rows from standard input. Each row must end with a newline
(LF) and fit in `room` minus 64 bytes, including the newline. The first tab
separates the key from the value. Either can be empty. Additional tabs,
carriage returns and zero bytes in the value are preserved.

The program commits every `N` rows (100,000 by default) and prints the
cumulative row count, including overwrites. At EOF it commits any remaining
rows and prints the total, even if that repeats the last count. Empty input
prints `0`. A malformed or unterminated row leaves only earlier commits
in place. For example, with `load 2`, a missing newline on row six leaves
the first four rows committed and prints `2` and `4` on separate lines.

## Commit several changes together

`batch` reads one transaction from standard input. Frame each command as
a RESP2 array of bulk strings. Begin with `MULTI`, send any number of
`SET key value` and `DEL key` commands, then finish with `EXEC` and EOF.
Keys and values can contain any byte. Deleting a missing key succeeds.

```sh
{
  printf '*1\r\n$5\r\nMULTI\r\n'
  printf '*3\r\n$3\r\nSET\r\n$3\r\nred\r\n$1\r\n1\r\n'
  printf '*2\r\n$3\r\nDEL\r\n$4\r\nblue\r\n'
  printf '*1\r\n$4\r\nEXEC\r\n'
} | ./btree data.db batch
./btree data.db get red
```

Each command must fit in `room`. The program applies changes in order and
commits once. An incomplete command, a read error, an unknown operation
or even one extra byte after `EXEC` aborts the batch. On success the
program exits with status 0 and prints nothing. Check the file again
after a failed sync.

## Binary backup and restore

`dump` writes an ordered stream to standard output. It preserves every
byte of a key and value, including zeros, tabs and newlines. `restore`
reads that stream from standard input. Use a new path or an empty tree.

```sh
./btree data.db dump > snapshot.bin &&
./btree fresh.db restore < snapshot.bin &&
./btree fresh.db check
```

For compressed backups, [stage the output and check the entire pipeline](backup.md).
A decoder can emit the last record before it discovers a bad checksum.

The new tree holds the live entries. It does not copy the original pages,
free lists or transaction numbers. A restore commits once, after the end
record and EOF. It rejects truncated records, bad checksums, duplicate or
out-of-order keys and extra bytes. A failed restore can leave an empty
file or uncommitted pages. It never intentionally replaces a nonempty
tree. As with any commit, inspect the tree again after a failed sync.

The transfer buffers one record at a time or more. A record needs
`12 + key.len() + value.len()` bytes of `room`. Increase `--room room`
on both builds if a single record is larger than the buffer. The whole
archive can be much larger than memory.

The [format](../../core/examples/btree_archive.pel) uses little-endian
integers and XXH32 with seed zero. The checksums are for accidental damage.

| Part | Bytes |
| --- | --- |
| Header | `PelTree1` and a 64-bit entry count |
| Each entry | 32-bit key length, 32-bit value length, key, value and a 32-bit checksum over both lengths and both strings |
| End | `done` and a 32-bit checksum of the header |

[Tests](../../core/tests/btree_archive.py) use an independent encoder and
interrupt the process during restore. The transfer and the tree as a whole
have no machine-code proof.

## Store interface

| Function | Use |
| --- | --- |
| `btree_open`, `btree_close` | open or create a file, for changes or only for reading |
| `btree_get`, `btree_put`, `btree_delete` | one key |
| `btree_commit`, `btree_undo` | keep or drop all changes since the last commit |
| `btree_seek`, `btree_edge`, `btree_step` | move a cursor to a key or an end, then one key in either direction |
| `btree_value`, `btree_prefix` | copy the current value or its first bytes |
| `btree_keep`, `btree_leave` | let a cursor see the last committed state while changes go on |
| `btree_check` | check order, checksums, and that each page is used once |

The caller gives two slices: 8 MiB of cells and 512 MiB of pages is one choice,
552 KiB of pages the least. Pages stay in memory until others need the room, and
a transaction may be larger than the memory. Results of the cursor are offsets in
the page memory, valid until the next call.

After a successful `btree_step`, call `btree_prefix(t, area, cursor, out)`
to copy exactly `out.len()` bytes from the start of the value. A request
longer than the value returns `LARGE`. The function checks the pages it
visits and stops once it has enough bytes. This can leave later pages
of a long value unchecked. Copy any needed key bytes before the call.

- A key has 0 to 512 bytes, a value up to 1 GiB. Above 1000 bytes together the
  value lies in pages of its own.
- Pages have 4096 bytes and a checksum. A page that belongs to the last commit is
  never overwritten. A parent holds the number and a stamp of each child, so a
  lost or misplaced write is found too.
- A commit writes the changed pages and one of two root records, then syncs once.
  If it wrote more than 256 pages, it syncs before the record as well. Opening the
  file takes the newer record if its pages are complete, and the other one
  otherwise. The assumptions about the disk are those of the log below.
- Damaged pages, a cut file and a full disk give an error. Each page is checked when it
  is read from the file, also for cells that lie over each other.
- `btree_open` reports in a cell if it dropped an unfinished commit. Damage to the
  last small commit looks the same until `btree_close`.
- One process opens the file at a time, and one transaction runs at a time.
- The file never gets shorter. Free pages are used again.

Nanoseconds for one operation, 1,000,000 keys of 16 bytes, values of 100 bytes, all
pages in memory, M4 Pro, best of 5 on a busy machine. SQLite 3.53.4 runs with a WAL,
`synchronous=full`, `fullfsync=1`, a table without row numbers and prepared
statements:

| Operation | Pel | SQLite |
| --- | ---: | ---: |
| put in order, 100,000 in a transaction | 224 | 1,052 |
| put at random, 100,000 in a transaction | 1,436 | 3,488 |
| get at random | 555 | 1,486 |
| scan forward | 34 | 118 |
| put with one commit each | 4,293,640 | 4,363,575 |

SQLite does much more for each call: it has types, SQL and several processes. The
file of the store is larger, up to about 2.4 times here, because changed pages go
to new places. A small commit writes about six pages, SQLite one or two.

The conditions of a page, a file and the page cache are specification functions in
[btree_page](../../core/examples/btree_page.pel) and [btree_check](../../core/examples/btree_check.pel).
[btree_specs.py](../../core/tests/btree_specs.py) turns them into C, and the test evaluates
them between random operations. They agree with `btree_check` on pages with changed
bytes and a corrected checksum. That recovery finds the last commit is not among
them: contracts cannot speak about the content of a file yet.

[A test](../../core/tests/btree.c) runs random changes against a model on a simulated disk,
checks the whole file after each commit, and stops the store at each write and
sync of a workload, with lost, torn and reordered writes. It also changes bytes in
files. [Another](../../core/tests/btree.py) kills the command while it loads.
