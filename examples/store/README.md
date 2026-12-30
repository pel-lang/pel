# Keep a small key-value log

Run from the top of the checkout or extracted archive. Each command opens the file in a new process.

```sh
work=$(mktemp -d)
store="$work/store"
db="$work/notes.db"
pel build examples/store --keep-call record_size --keep-call first_difference \
    --objects "$work/objects" -o "$store"
"$store" init "$db"
printf 'draft\n' | "$store" put "$db" title
printf 'final\n' | "$store" put "$db" title
"$store" get "$db" title
"$store" del "$db" title
```

The lookup prints `final`. After deletion, another lookup or deletion of
`title` reports `key not found` on standard error and exits 1. A later
`put` can reuse the key. `init` refuses an existing path.

Keys are nonempty command arguments, compared byte for byte. Values can
contain any bytes. `put` reads standard input to EOF. `get` writes the
exact bytes with no added newline. An empty value succeeds with no output.

## File format and limits

The file begins with `PEL1`. Each update appends a tag (`P` for put or
`D` for delete), two unsigned little-endian 32-bit lengths, the key bytes,
the value bytes and a final `~`. The lengths give the key and value sizes
in that order. A delete has a zero value length. The last matching record
wins. The [reader](main.pel) checks the entire log before returning a
value or appending, so even a truncated last record blocks further use.

Keep the log and each new value small enough to fit together in memory.
Use a trusted directory with hard links and allow only one process to
access the file at a time. Deleting a key leaves earlier values on disk.
The writer requests a sync after appending. A write or sync failure can
leave a partial or complete record. There is no rollback, locking, checksum
or guarantee of durability after a crash.

## Check both functions in the executable

`--keep-call` keeps the calls to both helpers in the program object.
Use the same options to build and check it. To inspect a proposal first,
see [inspecting a claim](../../docs/programming.md#inspecting-a-claim-before-checking-it).
Review the two local declarations before replaying the proof.

```sh
pel check examples/store record_size first_difference --exact-result \
    --keep-call record_size --keep-call first_difference --out "$work/proof"
pel verify "$work/proof" examples/store/record_size.peli examples/store/first_difference.peli \
    --object "$work/objects/pel.program.o" --program "$store" --python
```

[record_size](record_size.peli) returns the bytes needed after the record
header, including the final marker. It returns zero for an empty key or
insufficient space. [first_difference](first_difference.peli) returns the
first unequal byte position in two equal-length slices, or their length
if all bytes agree.

The checks cover those two linked functions under their declarations.
Their callers, the rest of the parser, file operations and the complete
program remain open.
