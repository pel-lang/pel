# Turn byte values into decimal digits

The command reads raw bytes from standard input. It writes one ASCII
character for each value from 0 to 9 and skips the other bytes.

```sh
work=$(mktemp -d)
pel build examples/digits -o "$work/render"
printf '\002\010\012\004\000' | "$work/render"
```

The output is `2840`, with no trailing newline. The input is a stream of
numbers, so the byte for the character `2` (50) would be skipped.

## Check the two calls together

In [emit](main.pel), `digits` moves the selected bytes to the front of
the input buffer. The next call converts that prefix to ASCII in place.
The [conversion](ascii.peli) requires that each byte be at most 9.

```sh
pel check examples/digits digits --exact-result --out "$work/keep"
pel check examples/digits ascii --exact-result --out "$work/map"
pel check examples/digits/output.peli --program "$work/render" \
    --chain pel_local_emit digits ascii --from-proofs "$work/keep" "$work/map" \
    --out "$work/pair"
```

Compare the proposed declarations with the source, especially the
[bound on each input byte](ascii.peli). The combined proof uses the
first function's result to show that the length check succeeds and
that every byte passed to `ascii` is in range.
The [combined contract](output.peli) counts digits in the original
input. For each digit that count gives its position in the output.
The returned length is the total count. Bytes past it are unchanged.

## Check a received proof

Choose your own copy of the declaration and the executable. The two
component directories and the build objects are no longer needed.

```sh
pel verify "$work/pair" examples/digits/output.peli --program "$work/render" \
    --chain pel_local_emit digits ascii --python
```

The proof covers each call from entry to its first return, including
the instructions that pass the shorter slice between calls. Both
readers check the same proof against the three linked symbols.
The claim starts at the first call with the slice in x0 and x1 and
copies in the saved registers shown by the command. It ends when
`ascii` returns its result in x0. The caller's setup, the write and
the rest of the program remain open.
