# A compact index for a mail trace

`mailidx` reads a binary log from a file or standard input. Each record
starts with a one-byte name length and a big-endian two-byte reply code,
followed by the command name. The output has one byte per record.

```sh
out=$(mktemp -d)
pel build examples/mailidx -o "$out/mailidx"
printf '\004\000\372MaIL' | "$out/mailidx" | od -An -tu1
```

This prints `65`. The low five bits identify the command, with zero for
an unknown name. The high bits hold the hundreds digit of replies from
200 through 599, or zero otherwise. Here `MaIL` is command 1 and the
reply is 250. A truncated final record leaves the preceding output
intact and produces an error.

## Check the four-byte commands

[The program](main.pel) tries names in order. [The declaration](classify.peli)
states the answer for every four-byte input, including unknown names.
It reads a little-endian word at the given position and clears bit 5 of
each byte. This accepts both cases of the ASCII letters in each name.

```sh
pel sites examples/mailidx/classify.peli --program "$out/mailidx" --expressions --out "$out/sites"
cat "$out/sites/0.json"
```

Review the proposed instruction range and register mapping. The lookup
names a read-only table in the executable. A null length means the
claim quantifies over all slice lengths that satisfy the contract.

```sh
pel check examples/mailidx/classify.peli --program "$out/mailidx" --site "$out/sites/0.json" --out "$out/proof"
pel verify "$out/proof" examples/mailidx/classify.peli --program "$out/mailidx" --site "$out/sites/0.json" --python
```

Both readers check the selected code, the table contents and their
relative placement. The proof covers the input read, case folding,
address calculation, lookup and result selection. Memory at the end
of the range equals memory at entry.

The claim starts at the selected instructions. It assumes the declared
inputs, the linked code and table in memory, and the recorded position
within a 4 KiB page. The code must be protected from writes. The table
must be readable and may have write permission. The caller's length check,
other command lengths, reply handling and I/O remain open.
