# Compare two directories by name

Use `dircmp` to check which names changed between two package directories.
It can flag case collisions before you copy files to a case-insensitive volume.

```sh
work=$(mktemp -d)
mkdir "$work/old" "$work/new"
touch "$work/old/ReadMe" "$work/old/help.txt"
touch "$work/new/README" "$work/new/100%.txt"
pel build examples/dircmp -o "$work/dircmp"
"$work/dircmp" --fold "$work/old" "$work/new"
```

The three columns are status, old spelling and new spelling. An empty name
means that side has no entry in the row.

| Status | Old spelling | New spelling |
| --- | --- | --- |
| added | | `100%25.txt` |
| removed | `help.txt` | |
| case | `ReadMe` | `README` |

## Usage

```text
dircmp [--all] [--fold] [--zero] [--] OLD NEW
```

By default the command lists `added` and `removed` names in byte order.
It includes hidden entries and skips `.` and `..`. Each directory is read
once. The command never opens children, follows child links or descends into
subdirectories. A file, a directory and a broken link with the same name
all compare equal. The two supplied paths use normal OS link resolution.

* `--all` includes `common` names.
* `--fold` compares and sorts after mapping ASCII A through Z to lowercase.
  A unique match with different spelling gives a `case` row. If either side
  has several names under one key, every name in that group gets a
  `conflict` row. Old names come first, then new names, each in original
  byte order. There is no Unicode normalization or locale-specific folding.
* `--zero` writes the three fields as raw bytes, with a NUL after each field.
* `--` ends option processing for paths starting with a dash.

The default output uses tabs between fields and a newline after each row.
A percent sign and any byte outside printable ASCII are written as `%HH`
with uppercase hexadecimal digits. Ordering uses the names before escaping.

A successful comparison exits 0 even when names differ. Errors exit 1.
A directory read error produces no rows. An output failure can leave a
partial report. Use stable directories because a concurrent edit can change
the names returned during a scan.

[The scanner](names.pel) copies borrowed names into a growing byte vector.
It keeps offsets so the vector can move. It makes a separate folded key
only when a spelling changes. After a stable sort, [the comparison](diff.pel)
walks one group at a time. Memory scales with the total name bytes and entry count.

## Check the escape decision

[The writer](output.pel) uses the same byte predicate when reserving space
and emitting the field. Read [the declaration](quote.peli) and inspect the
places where the optimized writer makes this decision.

```sh
claim=examples/dircmp/quote.peli
pel sites "$claim" --expressions --within pel_local_field \
    --program "$work/dircmp" --site-list "$work/sites.json"
cat "$work/sites.json"
pel check "$claim" --program "$work/dircmp" --site-list "$work/sites.json" \
    --out "$work/proof"
pel verify "$work/proof" "$claim" --program "$work/dircmp" \
    --site-list "$work/sites.json" --python
```

At each selected instruction range the input register must hold a value
from 0 to 255. The checked branch selects the escape case for bytes below
32, the percent sign (37) and bytes above 126. Reaching these instructions
with the correct byte, the surrounding loops, writes, directory reads,
comparison and full program remain open.
