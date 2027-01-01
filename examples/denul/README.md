# Remove NUL bytes

`denul` reads a file or standard input and writes the nonzero bytes in
order. It processes up to 64 KiB at a time. Run these commands from the
directory containing `examples`.

```sh
work=$(mktemp -d)
pel build examples/denul --objects "$work/obj" -o "$work/denul"
printf 'a\000b\000c\n' | "$work/denul"
```

The output is `abc` followed by a newline. Pass a path to read a file.
A single `-` selects standard input. If an I/O error occurs, the command
may already have written some output.

## Check the buffer update

`compact` returns the number of bytes to write. For input
`[0, 65, 0, 66]` it returns 2 and leaves `[65, 66, 0, 66]` in memory.
The last two bytes keep their original values.

```sh
pel define examples/denul compact --exact-result
cat examples/denul/compact.peli
```

The [declaration](compact.peli) counts the nonzero bytes before each
input position. That count is the output index of the next retained
byte. All reads inside `old(...)` refer to the input before any stores.

```sh
pel check examples/denul compact --exact-result --out "$work/proof"
pel verify "$work/proof" examples/denul/compact.peli --object "$work/obj/pel.program.o" --program "$work/denul" --python
```

The default build can process 64 bytes at a time with AArch64 vector
instructions. For shorter inputs or too few surviving bytes it uses a
scalar loop. To check the scalar implementation on its own, add
`--without-search` to both `pel build` and `pel check`, then verify the
new proof against the same declaration and the new binary.

The proof covers the complete `compact` function for every valid input
slice. It leaves the caller, file operations and output handling open.
