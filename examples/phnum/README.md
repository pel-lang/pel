# Read the program header count

`phnum` prints the raw `e_phnum` field of a little-endian ELF file. The
field is at byte 44 in ELF32 and byte 56 in ELF64. A value of 65535 marks
extended numbering. The tool prints that value without reading the section
table. It checks the magic, class, encoding and minimum header length.

In a working directory containing `examples/`, try a small header
with a count of 17.

```sh
pel build examples/phnum -o phnum
python3 -c 'open("sample.elf", "wb").write(b"\x7fELF\x02\x01" + bytes(50) + b"\x11" + bytes(7))'
./phnum sample.elf
```

## Check the call

In [the program](main.pel), `phnum` calls `count_offset` and uses its
answer to load a 16-bit field. The `?` propagates the error if the header
is too short or uses an unsupported class or encoding.

```sh
pel define examples/phnum phnum --through count_offset
pel check examples/phnum phnum --through count_offset --contract examples/phnum/phnum.peli --out phnum-proof
pel verify phnum-proof examples/phnum/phnum.peli --through count_offset --program phnum --python
```

The first command proposes a declaration from the body and the linked
stack frame. The next two use [a separate declaration](phnum.peli).
Read it before accepting the result. It covers both return words,
including zero and the error code on failure.

The proof starts at `phnum` in this executable. It accounts for the call,
the stack and the return under the declared slice and machine assumptions.
It leaves the standalone behavior of `count_offset`, the magic check in
`read_count`, file handling and the command's output open.

For a recipient who has only a checker, see
[checking a linked interval](../../docs/replay.md#check-a-linked-interval).
