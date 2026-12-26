# Running counts for a stream of lines

[tally](../../core/examples/tally.pel) reads standard input. As each line
arrives, it writes the number of times that line has appeared so far, a
tab, the line itself and an LF.

```sh
pel build core/examples/tally.pel tally --out tally
printf 'red\nblue\nred\nblue\nred' | ./tally
```

```text
1	red
1	blue
2	red
2	blue
3	red
```

Only LF separates lines. Tabs, CR, NUL and all other bytes belong to
the key. An empty line counts. An empty input or a trailing LF adds no
extra line. A nonempty final line without LF counts at end of input.
The output always ends each record with LF. Split at the first tab to
recover the count and original key.

## Memory limits

Set the limits at run time with `tally MAX_KEYS MAX_BYTES MAX_LINE`.
For example, to allow 4,096 distinct keys in 2 MiB of storage and lines
of up to 1 MiB, run

```sh
./tally 4096 2097152 1048576 < events.txt
```

| Limit | What it counts | Default |
| --- | --- | --- |
| `MAX_KEYS` | Distinct lines, from 1 to 2³² − 1 | 65,536 |
| `MAX_BYTES` | Key bytes plus eight bytes for each count, at least eight | 16 MiB |
| `MAX_LINE` | Bytes in one line before the LF, at least one | 1 MiB |

Repeated lines use no additional storage. The [record reader](../reference.md#reading-delimited-records)
reserves `MAX_LINE` bytes plus one for the LF. The index and metadata have
their own storage. [Temporary page allocations](../reference.md#temporary-page-allocations)
reserve all four variable-size buffers before the first read.

The exit status is 0 on success, 2 for invalid arguments and 1 for an
I/O error, an allocation or release failure, an exhausted buffer or a
count that would overflow. Earlier records remain on standard output.
A failed write may leave a partial record.

## Using the byte map

[byte_map](../../core/lib/byte_map.pel) maps arbitrary byte strings,
including the empty string and strings containing LF, to unsigned 64-bit
integers. Add `use byte_map;` and provide two distinct `&mut [u64]` slices
for the slots and metadata and one `&mut [u8]` for data. No clearing is
needed. Keep the three slices together, leave their contents to the map
and use the latest returned state.

```pel
let s = map_init(slots, meta, data);
let (added, status) = map_put(slots, meta, data, s, key, 7);
let (value, found) = map_get(slots, meta, data, added, key);
let (updated, change) = map_put(slots, meta, data, added, key, 8);
let (remaining, removed) = map_delete(slots, meta, data, updated, key);
```

`map_room(keys)` returns the lengths of the slot and metadata slices
in 64-bit words. Allow `max(8, keys)` slots and `10 + 5 * keys`
metadata words for a positive limit below 2³². The data slice holds the
records separately.

`map_init` needs at least eight slots and ten metadata words. A new key
needs a free index slot, five additional metadata words for a pool
descriptor and space for the record. `map_get` returns `(0, false)` on a
miss. A stored zero gives `(0, true)`. Deletion returns a flag indicating
whether it removed a record. A miss leaves the map unchanged.

| Result of `map_put` | Effect |
| --- | --- |
| `MapChange::Added` | Copies a new key and stores its value. |
| `MapChange::Replaced` | Updates the value in place, even when storage is full. |
| `MapChange::NoSlots` | No index slot or pool descriptor remains. |
| `MapChange::NoBytes` | Free bytes cannot hold the record, even after compaction. |
| `MapChange::Exhausted` | The pool has issued all 2^64 − 1 allocation stamps. |

A rejected insertion preserves the map and all three buffers. The index
starts with eight active slots. When a new entry would push occupancy
above three quarters, the map doubles the active prefix up to the caller's
limit and rehashes the live records. The final size need not be a power
of two. At the limit the index can fill completely.

Slots hold descriptor positions in the [byte pool](tail.md#variable-size-blocks).
A record holds the eight-byte little-endian integer followed by the exact
key. Lookup starts at the FNV-1a hash modulo the active capacity and probes
linearly, comparing whole keys. Deletion releases the record and moves back
entries whose probe path crosses the gap. Both operations can visit the
entire index. If only fragmented space remains for an insertion, the map
packs the live records and retries. Descriptor positions stay valid when
the bytes move. All storage stays within the caller's reservations.

## What has been checked

`map_valid` describes the pool, the number of indexed records and the
requirement that a lookup for each stored key reaches its own slot.
`map_kept` describes preservation of other live records. Native tests
check these properties against a [dictionary model](../../core/tests/byte_map.py)
after each operation. The [command tests](../../core/tests/tally.py)
compare running counts and exercise short reads, I/O errors and the limits
of each buffer.

Machine-code proofs cover the buffer lengths (`map_room`), the start index
(`map_home`), the decision to move
an entry during deletion (`map_shift`) and the exact borrowed key range
given a bounded record (`map_key`, checked separately).
**Initialization, probing, lookup, insertion, replacement, growth, deletion,
compaction and the command remain unproved.**

```sh
pel check core/lib/byte_map.pel
pel check core/lib/byte_map.pel map_key
python3 -IB core/tests/verification.py Verification.test_byte_map_contracts \
  Verification.test_byte_map Verification.test_tally
```
