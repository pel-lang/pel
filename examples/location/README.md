# Map byte offsets to line and column

A diagnostic tool often needs the positions of many tokens from the same source file. Build the line index once. Later batches can arrive in any order, and repeated offsets keep their original positions in the output.

Build from the repository root. This example asks for the start of the second line, the first byte, a newline, the end of the file and the start of the second line again.

```sh
pel build examples/location -o locate
printf 'alpha\nbeta\n' > sample.txt
./locate --index sample.txt > sample.lix
python3 -c 'import struct, sys
sys.stdout.buffer.write(struct.pack("<5Q", 6, 0, 5, 11, 6))' > offsets
./locate sample.lix offsets > positions
python3 -c 'import struct
print(list(struct.iter_unpack("<QQ", open("positions","rb").read())))'
```

The result is `[(2, 1), (1, 1), (1, 6), (3, 1), (2, 1)]`.

## File formats

Every integer is an unsigned 64-bit word in little-endian byte order. Offsets start at zero. The request file is a sequence of offsets. The answer has one pair of words per request, first the line and then the column. Both start at one. Columns count bytes, including individual bytes of a multibyte character.

Only LF starts a new line. The LF itself belongs to the preceding line. End of file is a valid offset. An empty file and a file ending in LF both have a final empty line. CR counts like any other byte.

The index begins with `LIX1`, four zero bytes, the source size in bytes, then the line starts. The first start is zero, followed by the offset immediately after every LF. The resolver accepts nondecreasing starts up to the source size. If an imported index repeats a start, the last equal entry wins. The application checks the index structure on each batch. It does not retain a copy or hash of the source, so regenerate the index after editing that file.

The resolver finds the first start strictly greater than the requested offset. Its position is the one-based line number. The preceding start gives the beginning of that line. A checked pass establishes the order required by `after` before processing requests.

Invalid index data, a partial offset word or an offset beyond EOF rejects the entire batch before any output is written. The tool reports these errors on stderr and exits with status 1. Input or output failures also return a nonzero status. An output device failure can leave a written prefix. Input, index and result bytes are buffered in memory.

## Check the search

The default build inlines a binary search. To see the loop and its
proposed contract in the executable you just ran, use a fresh directory.

```sh
pel sites examples/location after --program locate --out search
cat search/guide.peli search/0.json
```

[Check the loop](../../docs/programming.md#checking-an-inlined-loop)
against the [rule for duplicate starts](after.peli). This assumes the input is ordered
at the start of the loop.

## Follow the search result

Where does the resolver get the line number? In the default `locate` above,
the loop ends with the answer in one register. A branch takes execution
back to an instruction that copies the answer to another register.
Use `--handoff` to include that branch and move in the proof.

```sh
pel sites examples/location after --program locate --handoff --out delivery
pel check examples/location/after.peli --program locate --site delivery/0.json --guide delivery/guide.pel --out delivered
```

As the recipient, choose your own [declaration](after.peli) and executable.
Find the site independently. Check that the proposal names
`pel_local_resolve` and review the loop inputs, result and receiving register.

```sh
pel sites examples/location/after.peli --loops --handoff --program locate --out selected
cat selected/0.json
pel verify delivered examples/location/after.peli --program locate --site selected/0.json --python
```

Both readers check that the receiving register holds the first index
whose start exceeds the offset, or the slice length if none does.
They assume an ordered readable slice at loop entry. The path into the
loop, other lookup paths and what the resolver does after the move remain
open. See [how to review the handoff](../../docs/programming.md#following-a-loop-result).

## Other checks

The [batch step](advance.peli) describes two index updates that share
a stride. You can [find and check this calculation](../../docs/programming.md#checking-a-step-in-a-batch)
without keeping a call or naming the registers in your source.
To check the next read at the computed index as well, use the
[two-step declaration](refine.peli) and the [instructions for dependent
reads](../../docs/programming.md#checking-two-dependent-reads).
You can also [start with a short Pel function](../../docs/programming.md#starting-from-a-reference-function)
and review the proposed bounds and equations.

To check a separate function instead, keep the call when building.

```sh
pel check examples/location after --exact-result --keep-call after
```

Build with `--keep-call after` to use this same executable. Its caller
validates the index once and calls `pel_body_after` for each offset.
The exported `after` retains its own validation. The proof of
`pel_body_after` assumes ordered starts. It identifies the first start greater
than the offset, including when starts repeat. The check covers the
linked function. The code that validates the index, processes batches
and handles files remains open.
