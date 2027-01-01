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

## Check the transformation

In [emit](main.pel), `digits` moves the selected bytes to the front of
a slice. Then `ascii` adds 48 to each byte in that prefix. The compiler
can combine both loops and write each output byte once.

[The contract](output.peli) counts digits in the original input.
For each selected byte the count before it gives its output position.
The total count is the returned length. The rest of the buffer must
keep its original contents.

```sh
pel check examples/digits --contract examples/digits/output.peli \
    --program "$work/render" --chain digits ascii --from-entry --out "$work/pair"
```

Supply the source names to `check`. It prints the linked symbols to
review before replay. To ask Pel to propose a contract instead,
replace `--contract examples/digits/output.peli` with `--exact-result`.
Review the proposal in `contract.peli` in the proof directory.

## Check a received proof

Choose your own contract, executable and linked symbols. This build
makes one call from `pel_local_emit`.

```sh
pel verify "$work/pair" examples/digits/output.peli --program "$work/render" \
    --chain pel_local_emit pel_compose_6_digits_ascii --from-entry --python
```

The proof starts at the first instruction of `pel_local_emit`. Give it
a readable and writable buffer in x0, a byte count below 2⁶³ in x1 and
a 64-bit return address in x30. Protect the code from writes and provide
the reported writable space below the 16-byte aligned stack pointer,
separate from the slice. The proof covers the frame setup, the argument
copies and the call through its return in x0. Reaching the caller,
writing the result and restoring the caller's stack remain open.

## Keep both calls

Add `--keep-call digits` to both `build` and `check` and choose new output
paths. Use `--chain pel_local_emit digits ascii --from-entry` for replay.
The proof now uses the filter result to establish the length check and
the [input bound](ascii.peli) required by the second function.
