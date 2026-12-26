# Packed byte strings

Use [packed](../core/lib/packed.pel) to keep variable-length binary values in a buffer you own.
Each value starts with a four-byte little-endian unsigned length, followed by exactly that many
bytes. There is no sequence header, padding or terminator. An empty sequence takes zero bytes.
An empty value takes four.

For example, these two records hold an empty value and the three bytes `61 00 ff`.

```text
00 00 00 00    03 00 00 00 61 00 ff
```

## Read

Pass only the occupied part of the buffer, `buf[..used]`. Start at offset zero.

- `packed_next(data, at)` returns `(part, true)` for one complete record at `at`.
  Its value is `data[part.first..part.last]`. Use `part.last` as the next offset,
  even when the value is empty. At the end, beyond it, or with a short length or payload,
  both offsets are zero and the flag is false.
- `packed_count(data)` returns the number of complete records from the start and a flag.
  The flag is true exactly when they consume all of `data`. For the bytes above the answer
  is `(2, true)`. Dropping the last byte gives `(1, false)`.

Use `packed_count` to validate an entire sequence received from another program. A
successful `packed_next` only checks the record at the supplied offset.

## Edit

Pass the full writable buffer and the occupied size. Both operations return the new size
and a success flag. Choose record boundaries for `from` and `to`, including the length
of each record to be removed. The functions check `from <= to <= used <= buf.len()`.
They trust the caller to choose boundaries, which lets an edit skip scanning the prefix.

| Call | Effect on `buf[from..to]` |
| --- | --- |
| `packed_splice(buf, used, from, to, value)` | Replace the range with one length and its value. Equal offsets insert a record. Use `used` for both to append. |
| `packed_erase(buf, used, from, to)` | Remove the range. Equal offsets leave the sequence unchanged. |

The value must be separate from the writable buffer. Splicing fails if its length exceeds
`4294967295` or the result would exceed capacity. Any failure returns `(used, false)` and
preserves every byte. On success the prefix stays in place and the suffix moves intact,
including when its old and new positions overlap. Bytes after the new end stay unchanged,
so a shorter sequence can leave old data in unused space. Recompute offsets after an edit.

This function removes the first complete record. It leaves an empty sequence or an
incomplete first record alone.

```pel
use packed;

pub fn drop_first(buf: &mut [u8], used: usize) -> (usize, bool)
    ensures 4 <= used && used <= buf.len() && 4 + old(buf.read_u32_le(0)) <= used ==> result.1 == true,
        result.1 == true ==> used <= buf.len() && result.0 + 4 + old(buf.read_u32_le(0)) == used,
        result.1 == false ==> result.0 == used,
        forall i in 0..result.0: result.1 == true ==> buf[i] == old(buf[used - result.0 + i]),
        forall i in 0..buf.len(): result.1 == false || i >= result.0 ==> buf[i] == old(buf[i])
{
    if used > buf.len() { return (used, false); }
    let (part, ok) = packed_next(buf[..used], 0);
    if !ok { return (used, false); }
    let (end, removed) = packed_erase(buf, used, 0, part.last);
    return (end, removed);
}
```

## Check the library

The count proof covers the maximal complete prefix and checks `packed_next` as a Pel
helper. The two edit proofs cover the resulting bytes, size and failure behavior for
byte ranges. The caller is responsible for keeping the sequence well formed across edits.

```sh
work=$(mktemp -d)
bin/pel check core/lib/packed.pel
bin/pel check core/lib/packed.pel packed_count --out "$work/count"
bin/pel verify "$work/count" core/lib/packed.pel packed_count --python
```

The [native test driver](../core/tests/packed_driver.pel) also runs edit histories
and malformed inputs against a [Python model](../core/tests/packed.py).

```sh
python3 -IB core/program.py core/tests/packed_driver.pel packed_driver --out "$work/packed"
python3 -IB core/tests/packed.py "$work/packed"
```
