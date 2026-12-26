# Keeping the first occurrence of each line

[distinct](../../core/examples/distinct.pel) reads standard input and writes each
different line once, in the order it first appears. It writes a new line as
soon as the line is complete. It takes no arguments.

```sh
pel build core/examples/distinct.pel distinct --out distinct
printf 'red\nblue\nred\ngreen' | ./distinct
```

The output is `red\nblue\ngreen`, with no newline after `green`. Only LF
separates lines. The comparison excludes the LF and includes every other
byte, even CR and NUL. An empty line counts once. An empty input or an LF
at the end supplies no extra line. A final line without LF is compared
like any other and kept as it was if new.

## Storage and errors

The launcher reserves four buffers at startup. The default is 16 MiB each.
Choose their sizes in bytes at build time, for example with

```sh
pel build core/examples/distinct.pel distinct --out distinct \
  --room chunk=65536 --room line=1048576 \
  --room slots=8388608 --room keys=67108864
```

| Buffer | Use |
| --- | --- |
| `chunk` | One read, at least one byte. Short reads are allowed. |
| `line` | Longest line in bytes, including the LF if present. From one byte through 2^32 − 1. |
| `slots` | Eight bytes per index slot, at least 64 bytes. Use a power of two for the full reservation. |
| `keys` | Eight header bytes, then eight bytes plus the key length for each different line. |

A line can span any number of reads. The limit for a line applies even
when it fits in one read. Repeated lines consume no further set storage.
The example allows up to 1,048,576 different lines if their records fit in
64 MiB. Total input can be larger than all four buffers together.

The exit status is 0 on success, 2 for extra arguments and 1 for an I/O
error, an oversized line or exhausted set storage. A diagnostic names
the problem. Output already written remains on standard output.

## A byte set for other programs

[byte_set](../../core/lib/byte_set.pel) stores arbitrary byte strings,
including empty keys and keys containing LF. Add `use byte_set;` to the
file. In your function, pass the same two slices to each operation and
keep the new state returned by insertion.

```pel
let s = set_init(slots, keys);
let (next, status) = set_insert(slots, keys, s, key);
let found = set_contains(slots, keys, next, key);
```

`slots` is a slice of at least eight `u64` words. `keys` is a slice of at
least eight bytes. Neither needs to be cleared beforehand. Each key must
be shorter than 2^32 bytes. `ByteSet` holds a count and an active capacity.
Insertion returns `Insertion::Added` for a new key or `Insertion::Present`
for a duplicate. `Insertion::NoSlots` and `Insertion::NoBytes` distinguish
the two limits. Duplicates and failed insertions leave both slices and
the state unchanged, even if the set is full.

The index starts with eight slots. Before inserting a new key at three
quarters full, the set doubles the active index if the reservation permits.
It clears that prefix and rehashes the records without moving them. At
the largest power of two that fits, up to 2^31 slots, the remaining slots
can fill. Growth stays within the caller's reservation. There is no heap
allocation. The [store](store.md) supplies the record format, hashing and
linear probing. A lookup compares the key length and all bytes on a hash
collision. Many collisions can make a lookup scan the entire active index.

`set_valid` specifies that the records fill the used region, each has an
index entry, the occupied count matches, and probes can reach every key.
The set and command are **unproved**. The [native tests](../../core/tests/distinct.py)
compare output with a Python model and inspect the records and index
after each operation, including growth, collisions and rejected insertions.

```sh
python3 -IB core/tests/verification.py Verification.test_distinct
```
