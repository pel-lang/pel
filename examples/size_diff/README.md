# Compare function sizes

Build two versions of a Pel program with `--objects`, then compare the
`pel.program.o` files. The two programs may target different operating systems.

```sh
work=$(mktemp -d)
pel build examples/cat --objects "$work/cat" -o "$work/copy"
pel build examples/reverse_lines --objects "$work/reverse" -o "$work/lines"
pel run examples/size_diff -- "$work/cat/pel.program.o" "$work/reverse/pel.program.o"
```

Each row gives the old size, new size and symbol name. The largest absolute
changes come first. Ties keep the order in which the readers first encounter
each name, starting with the old object. A missing symbol contributes zero
bytes. Repeated names are summed. Inlined functions count toward their callers.

The readers handle the thin AArch64 Mach-O and little-endian ELF64 relocatable
objects Pel emits. ELF supplies function sizes. For Mach-O, the next higher
symbol address in the same code section, or the end of that section, determines
the size. Aliases can therefore cover the same bytes. Names must be printable
ASCII. Mach-O names lose one leading underscore.

Run `pel check examples/size_diff difference` to check the absolute difference
of two sizes in the linked code. See [the declaration and independent replay](../../docs/programming.md#checking-a-linked-function).
The proof covers the named function. To find arithmetic inlined into
the sort, use the [same declaration](difference.peli) with
[`pel sites`](../../docs/programming.md#checking-an-inlined-calculation).
Repeat `--site` on `check` and `verify` to check several matches together.
The parsers, sorting and I/O remain open.

The tool keeps both input files in memory. Rows refer to names by their
offsets in these files. The index uses one slot per row of capacity and
checks the full name on a hash match. Many names in a single bucket can
make a lookup linear.

The tool releases the index before sorting. For two or more distinct names
the stable key sort needs one scratch row per name and 2 KiB of stack space
for its offsets. The tool sizes and assembles the entire report in memory
before the first write to standard output.

The report describes the objects before linking. It makes no claim about
execution time or the correctness of a function.
