# Keep the last N bytes

Run from the repository root.

```sh
printf 'abcdef' | pel run examples/tail_bytes -- 3
```

The output is `def` with no added newline. The program reads standard input
until EOF, including when N is zero. If there are fewer than N bytes, it
writes them all. Zero bytes and line breaks count like any other byte.

Supply one unsigned decimal count. The program allocates N bytes for the
ring and reads in blocks of up to 64 KiB. Invalid counts, allocation failures
and read errors give exit code 1 before any output to stdout. A write error
can leave partial output.

## Reuse the ring

[The ring module](../../lib/ring.pel) works with copyable elements.
`ring[T](size)?` creates an empty ring of fixed capacity, which may be zero.
`extend(r, source)?` copies a slice into the ring, dropping the oldest
elements when necessary. Only the last `capacity(r)` elements of an
oversized input need copying. `length(r)` gives the number retained.

`front(r)` borrows the oldest contiguous chunk. Finish reading that view
before calling `discard(r, n)?` to remove the first n elements. A count
greater than the current length gives status 34 and leaves the ring unchanged.
The example drains even a wrapped ring in at most two chunks.

## Check the index arithmetic

```sh
work=$(mktemp -d)
pel check examples/tail_bytes advance contiguous --out "$work/proofs"
```

Review the proposed declarations in `symbols/advance/contract.peli` and
`symbols/contiguous/contract.peli` under the output directory. The checks
cover the linked functions under their stated preconditions. One computes
the next index modulo the capacity. The other limits a chunk to the space
before the end of storage. Whether callers satisfy those preconditions
remains open, as do the ring contents, I/O and the program as a whole.
