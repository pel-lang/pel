# Count a byte in a stream

With no argument, `count` prints the number of line feeds on standard input.
An optional decimal value from 0 to 255 selects a different byte. The
program reads up to 64 KiB at a time.

```sh
work=$(mktemp -d)
pel build examples/count --objects "$work/objects" -o "$work/count"
printf 'first\nsecond\nlast' | "$work/count"
printf 'a\000b\000\000' | "$work/count" 0
```

The first command with input prints `2`. The final line has no line feed.
The second prints `3` for the three zero bytes.

## Check the code that did the counting

`occurrences` is an ordinary loop. Ask Pel to describe its result for every
input slice and byte, then read the proposed declaration.

```sh
pel define examples/count occurrences --exact-result > "$work/count.peli"
cat "$work/count.peli"
```

The definition counts matches in the first `n` bytes. It starts at zero
and adds one exactly when the last byte of a nonempty prefix matches.
If that is the rule you want, use this declaration to check the proof
against the object and executable from the first build.

```sh
pel check examples/count occurrences --exact-result --out "$work/proof"
pel verify "$work/proof" "$work/count.peli" --object "$work/objects/pel.program.o" --program "$work/count" --python
```

This checks the full function, including the vector loops and any remaining
bytes. The caller, the stream reads, the running total across blocks and
the final output are open. To try the ordinary build, use a fresh directory
and add `--without-search` to both `pel build` and `pel check`. The same
declaration applies.
