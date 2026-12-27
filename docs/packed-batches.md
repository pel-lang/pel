# Editing a packed set or hash

[packed_batch](../core/lib/packed_batch.pel) applies a sequence of edits to one
[packed byte string collection](packed.md). Names and values are arbitrary
bytes, including the empty string. A set stores one record per name. A hash
stores alternating name and value records.

Call `packed_batch(data, used, edits, op, work)` with the full destination
buffer and its occupied length. Pass only the occupied bytes of `edits`.
The operation determines how to read them.

| PackedEdit | Collection | Packed edits | Result count |
| --- | --- | --- | --- |
| `Add` | Set | Names | Newly inserted names |
| `Remove` | Set | Names | Names removed |
| `Set` | Hash | Name and value pairs | Newly inserted fields |
| `Delete` | Hash | Names | Fields removed |

The result follows input order. Existing entries keep their positions.
New names appear in order of first insertion. For repeated assignments the
last value wins. Removing a missing name does nothing. If the input collection
already contains duplicate names, each assignment replaces the first match
and each removal deletes the first remaining match. Adding an existing set
member leaves the collection unchanged.

## Storage and failure

Provide a separate `work` buffer of at least `data.len() + m * EDIT_BYTES`
bytes for `m` edits. Each assignment counts as one edit, including repeated
assignments. `EDIT_BYTES` is 16. Reuse the workspace without clearing it.
Its contents are unspecified after the call.

Read `status`, `size` and `count` from the returned `BatchResult`.

- `Done` leaves the result in `data[..size]` and preserves bytes at and
  beyond `size`. An empty edit sequence still validates the collection.
- `Invalid` reports malformed packing, an incomplete pair, `used` beyond
  the buffer or a destination or edit buffer of at least 2³² bytes.
- `Workspace` reports insufficient scratch space.
- `Full` means the collection would exceed capacity at some step. A later
  assignment that shrinks it cannot rescue an earlier oversized assignment.

Every failure leaves all of `data` intact, returns the original `used` as
`size` and sets `count` to zero.

## How it works

An iterative heap sort orders references to the edits by binary name and
input position. A scan of the stored entries uses binary search to find the
edits for each name. The index also records the previous encoded size for
each assignment. This lets the library check intermediate sizes in input
order while assembling only the final record values. The library publishes
the result after validation. Set additions copy only the new suffix.

For `r` stored entries and `m` edits the algorithm makes
`O((r + m) log(m + 1))` name comparisons. Comparing long common prefixes
costs more than comparing short names. Record parsing and payload copying
are linear in the total encoded bytes. The sorted index lives only in
scratch space. The [disk server](programs/disk_server.md) stores the same
packed bytes as for individual updates.

## Check against a sequential model

From the repository root, build the native test driver and run the extended
[model tests](../core/tests/packed_batch.py).

```sh
bin/pel build core/tests/packed_batch_driver.pel packed_batch_driver --out batch \
  --room buf=262160 --room edits=262144 --room work=1310720
python3 -IB core/tests/packed_batch.py ./batch --scale
```

The tests compare the status, counts and every destination byte, including
unused space and guard bytes. The [server tests](../core/tests/collection_batches.py)
also exercise transactions, watches and restarts. The library and its server
integration have native test coverage only. The contracts have no machine
proof here.
