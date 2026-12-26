# Send changes between two B-trees

[`tree_diff OLD NEW`](../../core/examples/tree_diff.pel) writes one transaction
to standard output. Apply it with [`btree batch`](btree.md#commit-several-changes-together)
to a separate database that starts with **exactly the keys and values in OLD**.
The result has the keys and values in NEW.

Build the commands and the [byte comparator](cmp.md) from the repository root.

```sh
pel build core/examples/btree_tool.pel btree --out btree \
  --room state=8388608 --room area=33554432 --room room=134217728
pel build core/examples/tree_diff.pel tree_diff --out tree_diff \
  --room state=262144 --room area=2097152 --room room=1048576 --room out=32768
pel build core/examples/cmp.pel cmp --out cmp
```

## Update a clone

This example creates two copies of the same snapshot. It edits one and
sends the changes to the other. The final comparison uses dumps because
two databases with the same contents can have different page layouts.

```sh
(
  set -eu
  umask 077
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  ./btree "$d/old" put colour blue
  ./btree "$d/old" put size medium
  ./btree "$d/old" put stock 8
  ./btree "$d/old" dump > "$d/base"
  ./btree "$d/new" restore < "$d/base"
  ./btree "$d/clone" restore < "$d/base"

  ./btree "$d/new" put colour green
  ./btree "$d/new" del size
  ./btree "$d/new" put price 12
  ./tree_diff "$d/old" "$d/new" > "$d/updates"
  ./btree "$d/clone" batch < "$d/updates"
  ./btree "$d/clone" check
  ./btree "$d/clone" dump > "$d/result"
  ./btree "$d/new" dump > "$d/expected"
  ./cmp "$d/result" "$d/expected"
)
```

The transaction sets `colour` and `price`, deletes `size` and leaves `stock`
alone. Each changed key appears once in byte order. A new key or a changed
value gets a `SET`. A removed key gets a `DEL`. Equal snapshots produce
just `MULTI` and `EXEC`. Each command is a RESP2 array of bulk strings.
Keys and values can be empty or contain any byte.

## Failure and recovery

The transaction carries no base identifier or checksums. A different
starting database may keep extra keys or lack keys that the two inputs
share. Use a known clone or compare its dump with OLD before applying
changes. Keep the inputs stable and reserve the clone until the update
and comparison finish. Treat the transaction as sensitive data.

Both inputs are opened read-only and locked exclusively. Use two
distinct files. A second name for the same file also conflicts. Never
pipe into either input or redirect the output over an input. The shell
can truncate the file before the program starts.

On success `tree_diff` exits with status 0. It returns 2 for wrong arguments,
a failed file operation, an oversized record, damage found while reading
or a recovery that fell back to an earlier commit. A closed pipe can also
terminate the process by signal. Discard output from a failed run.

The writer sends `EXEC` only after it finishes both scans, writes the
changes and closes both inputs successfully. The receiver waits for
`EXEC` and EOF before committing. If you pipe directly into a separate
clone, check both statuses with Bash's `set -o pipefail`. Inspect the
clone after a failed sync or an interruption near commit. The example
saves the transaction first so a failed producer stops the script
before `batch` starts.

## Memory and limits

The program walks both trees in order, keeping one record from each.
It shares the [ordered cursor check](../../core/examples/btree_archive.pel)
with `dump`. Both reject repeated or decreasing keys and a mismatch between
the stored count and the scan. Use `btree FILE check` for a full check of
the pages and free lists.

Each input uses half of `state`, `area` and `room`. The key and value together
must fit in half of `room`, even for an unchanged or deleted entry. The
build above allows 512 KiB per record. Values larger than the 32 KiB
output buffer bypass it. A value sent by `SET` is limited to 512 MiB by the
RESP reader. Each complete command, including its framing, must fit in the
receiving `btree` command's `room`.

The [native test](../../core/tests/tree_diff.py) compares the entire output
with a model, applies it to a restored clone and checks that an incomplete
stream leaves the clone unchanged. The program has no machine-code proof.
