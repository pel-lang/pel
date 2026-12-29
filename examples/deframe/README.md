# Decode a stream of packets

Each record starts with a two-byte unsigned little-endian payload length,
followed by that many bytes. Lengths from zero through 65,535 are valid.
The program writes the payloads in order without separators. For example,
the following three records produce `onetwo`.

```sh
printf '\003\000one\000\000\003\000two' | pel run examples/deframe
```

An empty stream succeeds. EOF partway through a header or payload gives
exit code 1. Earlier complete records stay on stdout and the incomplete
record contributes no bytes. An output error can leave a partial write.

The decoder reuses one 65,537-byte input buffer. [The slice module](../../lib/slice.pel)
borrows the first `n` elements with `prefix(data, n)` and the remainder
with `drop_prefix(data, n)`. Both count at most `data.len()` elements.
Complete records are written directly from these views. Before reading more
input, the decoder moves any incomplete record to the start of the buffer.

Run `pel check examples/deframe missing` to check the linked function that
computes how many more bytes a header or record needs. This result covers
the arithmetic of that function. The decoder loop, buffer handling and I/O
remain open.
