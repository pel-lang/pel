# Keeping the last lines of a stream

[tail](../../core/examples/tail.pel) reads standard input to the end and
writes the last ten lines in their original order. Use `-n` with an
unsigned decimal count to choose another number. A count of zero reads
the input without storing or writing any lines.

```sh
pel build core/examples/tail.pel tail --out tail
printf 'red\ngreen\nblue' | ./tail -n 2
```

The output is `green\nblue` with no newline after `blue`. Only LF separates
lines. Empty lines count, a trailing LF ends its line, and a nonempty
final line counts even without LF. Every byte is kept, including CR and NUL.

The command stores one block per retained line. A circular queue of
handles records the order. Once the queue is full, each new line releases
the oldest block before asking for space. Handles survive compaction, so
the order stays the same when the bytes move.

## Sizing the command

The launcher reserves five buffers at startup, each 16 MiB by default.
The sizes given with `--room` are in bytes. For example, this build can
keep up to 1,024 lines of up to 1 MiB each, provided the retained lines
together fit in 2 MiB.

```sh
pel build core/examples/tail.pel tail --out tail \
  --room chunk=4096 --room line=1048576 --room data=2097152 \
  --room meta=41040 --room order=16384
```

| Buffer | Space needed |
| --- | --- |
| `chunk` | At least one byte for each read. Short reads are allowed. |
| `line` | The longest input line, including LF when present. A line may span many reads. |
| `data` | The largest total byte length of any window of up to N consecutive lines. |
| `meta` | 80 bytes plus 40 per requested line. |
| `order` | 16 bytes per requested line, at least 16 bytes. |

The first three buffers must each hold at least one byte. The count must
fit the metadata and queue even for a short input. Total input can be
much larger than all the buffers combined. An earlier window that exceeds
`data` still fails, even if the final window would fit.

Status 0 means success. Status 2 reports a usage error. Status 1 reports
a read or write failure, an exhausted counter, or insufficient room.
Input or storage errors produce no lines. A write failure can leave part
of the output on standard output.

## Variable-size blocks

[byte_pool](../../core/lib/byte_pool.pel) manages two separate slices
owned by the caller, `meta: &mut [u64]` and `data: &mut [u8]`. It uses no
heap and makes no system calls. Add `use byte_pool;` to a Pel file.

| Operation | Result |
| --- | --- |
| `pool_init(meta, data, id)` | Starts an empty pool and returns the number of whole descriptors after the ten-word header. Each live block also needs at least one data byte. |
| `block_alloc(meta, size)` | Returns a `Block` and an `Allocation` status. Only `Allocation::Ok` issues a handle. |
| `block_live(meta, b)` | Checks the pool ID, descriptor position and generation. |
| `block_view(meta, data, b)` | Lends exactly the requested bytes for writing. A bad handle or a different data length gives an empty slice and an error. |
| `block_release(meta, b)` | Releases one live block in constant time. A stale, invalid or repeated release returns an error and leaves the pool unchanged. |
| `block_compact(meta, data)` | Moves live blocks toward the start in address order. Returns the size of the single remaining gap at the end. |

Use a different nonzero ID for each pool or reinitialization whose handles
might still be presented. The caller must keep each initialized metadata
slice paired with its original data slice and leave the metadata to the
allocator. A handle identifies a descriptor and its generation within
that pool. The ID is supplied by the caller. It cannot distinguish two
pools with the same ID, and a slice length cannot identify a buffer.

Finish using a view before releasing its block or compacting the pool.
Ask for a new view after compaction. Blocks have byte alignment, with no
padding or guarantee of wider alignment. Allocation and release leave the
data bytes alone. Initialize a new block before reading from it.

The allocator links live descriptors in address order. Free space is the
gap between neighbors, so removing a descriptor immediately joins adjacent
gaps. Released descriptors are reused before new ones. A search starts at
the previous allocation cursor and examines at most one gap per live
block plus one. Allocation leaves existing blocks in place.

An allocation failure leaves both slices unchanged. `Empty` rejects zero
bytes. `NoBytes` means that even the sum of all gaps is too small.
`NoSlots` means the descriptor table is full. `Exhausted` prevents reuse
of a generation after 2^64 − 1 successful allocations. `Fragmented` means
there is enough free space but no single gap fits. In that case `tail`
compacts and retries. Compaction visits every live descriptor and can
copy all the live bytes.

## What has been checked

`pool_valid` describes the ordered, nonoverlapping blocks, their total
size, and the list of free descriptors. The machine code of `pool_init`
establishes the empty state. The proof of `block_live` gives the exact
handle check. The private helpers for lending a slice and copying
overlapping bytes to the left have also been checked separately.
**Allocation, release, compaction and the command remain unproved.**

The [pool test](../../core/tests/byte_pool.py) checks the live contents and
metadata after allocations, out-of-order releases, compactions and failures.
The [command test](../../core/tests/tail.py) compares output with a Python
model. Both use native Pel executables.

```sh
pel check core/lib/byte_pool.pel
pel check core/lib/byte_pool.pel block_view
pel check core/lib/byte_pool.pel slide_left
python3 -IB core/tests/verification.py Verification.test_byte_pool_contracts Verification.test_tail
```
