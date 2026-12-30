# Inspect a ZIP32 directory

`zipstat FILE` reports entry counts and declared sizes without extracting
files. From the top of the checkout or extracted Pel archive, make a
small ZIP with Python 3 and run the default build.

```sh
work=$(mktemp -d)
python3 - "$work/notes.zip" <<'PY'
import sys
from zipfile import ZipFile

with ZipFile(sys.argv[1], "w", allowZip64=False) as archive:
    archive.writestr("notes/", b"")
    archive.writestr("notes/a.txt", b"one\n")
    archive.writestr("notes/b.txt", b"three\n")
PY
bin/pel build examples/zipstat --objects "$work/objects" -o "$work/zipstat"
"$work/zipstat" "$work/notes.zip"
```

The report has seven tab-separated rows. This archive has three stored
entries including one directory, no DEFLATE entries and ten bytes both
before and after compression. The largest entry is six bytes. An empty
archive gives seven zeroes. An unreadable or unsupported directory
produces a diagnostic on stderr and exit code 1.

## Check one entry in the executable

[The parser](directory.pel) calls `entry_end` for each entry. It uses the
same little-endian reader for the name, extra field and comment lengths
at offsets 28, 30 and 32. For a 46-byte header with the central directory
signature and a nonempty name, the end offset is the start plus 46 plus
all three lengths. Success returns `(end, 0)`. A short header, a start
past the slice or an entry extending beyond the slice gives `(0, 34)`.
After the header fits, a bad signature or zero name length gives
`(0, 22)` before the end offset is checked.

Compare the proposed result with the [recipient declaration](entry_end.peli).
Continue in the same shell to check the function and replay the proof
with both Go and Python against the object and executable built above.

```sh
bin/pel define examples/zipstat entry_end --exact-result
bin/pel check examples/zipstat entry_end --exact-result --out "$work/proof"
bin/pel verify "$work/proof" examples/zipstat/entry_end.peli \
    --object "$work/objects/pel.program.o" --program "$work/zipstat" --python
```

The proof covers the linked `entry_end` function. Its caller, the rest
of the format checks, file I/O, totals and complete program remain open.

## Format limits

Use a stable regular file smaller than 4 GiB. The last 22 bytes must be
a single-disk end record with matching counts and no archive comment.
The central directory must immediately precede it and contain exactly
the declared entries, at most 65,534 in 16 MiB. Each entry must specify
disk zero and a required ZIP version of at most 2.0. Only the stored and
DEFLATE methods are supported. UTF-8 is the only flag allowed. ZIP64 size
markers are rejected. Stored sizes must agree. Names ending in `/` count
as directories and must declare zero uncompressed bytes.

Names, extra fields and per-entry comments are otherwise opaque. The
command checks that the local offset leaves room for a minimum header,
the name and compressed bytes. It does not inspect local headers, detect
overlapping entries, validate paths, decompress data or check CRCs.
