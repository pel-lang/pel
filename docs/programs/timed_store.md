# Values with deadlines in a B-tree

[`timed_store`](../../core/examples/timed_store.pel) adds absolute expiry
times to the [ordered store](btree.md). It uses the same state and page
buffers. The caller supplies Unix time in milliseconds.

`TreeBuffers` groups the tree state and page cache. `TimedStore` pairs
them with a scratch buffer for the encoded value. For example, a caller
with three disjoint writable slices can read an entry with

```
let tree = TreeBuffers { state, cache };
let db = TimedStore { tree, scratch };
let entry = timed_get(db, key, now)?;
```

When `entry.present` is true, the payload occupies
`db.scratch[TIMED_PREFIX..TIMED_PREFIX + entry.size]`. Use it before
passing the scratch buffer to another operation. The caller owns all
three buffers throughout the call.

`timed_open` takes a path ending in a zero byte. A missing path creates a
tree and commits its format marker. An existing file must already have
the marker, even if it has no user keys. The first open checks the marker
read-only before allowing B-tree recovery writes. The second checks it
again under the exclusive edit lock. Use a stable path, reserve its
`.new` name and allow only one creator. A failed initialization can leave
an unmarked file that requires inspection.

## On disk

The empty tree key holds the 16 bytes `PelTimedStore-v1`. A user key
starts with byte `01` followed by zero to `TIMED_KEY` (511) arbitrary bytes.
Each user value has a `TIMED_PREFIX` of 16 bytes. Integers are little-endian.

| Offset | Size in bytes | Contents |
| --- | --- | --- |
| 0 | 4 | `PTV1` for ordinary bytes or `PTK` followed by a nonzero type byte |
| 4 | 4 | Payload length |
| 8 | 8 | Deadline, or zero for a persistent value |
| 16 | Payload length | Exact bytes, possibly empty |

The ordinary `btree` command can check or dump a closed file. Its dump
includes the marker, the key prefixes and expired entries.

## Calls

- `timed_put` copies the payload into scratch space after its header.
  Allow 16 bytes plus the largest value. The B-tree's 1 GiB value limit
  includes the header.
- `timed_save` writes a payload already in the scratch buffer after the
  header. Pass its length and an application-defined kind from 0 to 255.
  Kind zero is the ordinary byte format used by `timed_put`. Other kinds
  stay opaque to the store. A caller must validate the payload before
  interpreting it. Changing a deadline preserves both type and contents.
- `timed_get` reports a miss when a nonzero deadline is at or before
  `now`. A present entry can have size zero. `timed_value(buf, entry)`
  borrows its payload until the buffer is reused. `entry.kind` gives the
  type of a present entry. It is zero for a miss.
- `timed_expire` needs the same key and unchanged buffer from a just-read
  present entry. It replaces the deadline without fetching the value again.
  Pass zero to remove the deadline. `timed_delete` accepts a missing key.
- `timed_count` scans the current transaction, including pending changes.
  It reads every record into the supplied scratch buffer. Expiry is lazy.
  An expired record can become visible again if the supplied time moves
  backward.

Only initialization commits automatically. Finish changes with
`btree_commit` or `btree_undo` and release the lock with `btree_close`.
A short buffer returns `SMALL`, an oversized key or payload returns
`LARGE` and a malformed record returns `DAMAGED`.

The [native tests](../../core/tests/timed_store.py) compare reads, counts
and raw dumps with a separate model. They exercise eviction, rollback,
reopening and process termination. Power loss is outside this test.
The timed store and the B-tree have no machine-code proof.
