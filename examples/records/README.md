# Measure records in a stream

Build from the repository root and give the program a file and a width in bytes.

```sh
pel build examples/records -o records
printf 'one\nthree\nseven\nend' > sample.txt
./records sample.txt 4
```

The output is `4 2 6 4`. The file has four records. Two exceed the width.
The longest record is six bytes and the first one of that length starts
at byte offset four.

A record includes its terminating LF. A final nonempty suffix counts as
a record even without an LF. An empty file gives `0 0 0 0`.

The reader keeps one block in memory. A record can span any number of
blocks. The [delimiter search](main.pel) returns the first LF at or
after the supplied offset, or the length of the block.

## Check the search

```sh
pel check examples/records delimiter --exact-result
```

The check identifies the first newline at or after the starting offset.
If there is none, the result equals the length of the block. The proof
covers the named function. The default executable can also process
64 bytes at once. It records the position of each newline with a bit.
You can [check two ranges](../../docs/programming.md#finding-code-from-a-result)
in the executable. The [first](marks.peli) constructs the mask from
a readable block and eight position weights. The [second](pop.peli)
consumes the first newline in a nonzero mask. Each has its own
entry assumptions. The surrounding loop, counting, formatting and
I/O remain open.
The formatter uses a fixed 96-byte local array for four decimal words
and their separators.
