# Pack and read numbered values

Each input file contributes one value. Values can contain any bytes, including
zero bytes and newlines. The archive stores their order and contents. File names
and permissions stay outside the archive.

Run from the repository root.

```sh
work=$(mktemp -d)
pel build examples/indexed_file -o "$work/indexed_file"
printf 'first\n' > "$work/a"
printf 'second\000value\n' > "$work/b"
"$work/indexed_file" pack "$work/data" "$work/a" "$work/b"
"$work/indexed_file" get "$work/data" 1 > "$work/result"
cmp "$work/b" "$work/result"
```

`pack ARCHIVE [FILE...]` creates a new archive with up to 65,536 values.
Repeated input paths produce separate values. With no inputs it creates an
empty archive. Use stable regular files. The packer opens one input at a time
and writes the payloads and index before filling in the header.

[`publish_new`](../../docs/programming.md#arguments-and-files) makes the
archive visible at its destination only after the writer finishes and the
file has been synced and closed. An existing path stays intact. Use a
trusted directory with hard link support. Cleanup can fail after publication
and leave both names in place. The directory itself is never synced.

`get ARCHIVE INDEX` takes a zero-based decimal index. Leading zeros are
allowed. It writes exactly the selected bytes to standard output. An empty
value succeeds with no output. An invalid index or malformed archive fails
with exit code 1 and no output.

## File layout

All integers are unsigned and little-endian. All offsets count bytes from the
start of the file. The archive must be shorter than 2^63 − 1 bytes so the
reader can probe one byte past the index.

| Offset | Contents |
| --- | --- |
| 0 | Four ASCII bytes `IDX1` |
| 4 | Number of values, 32 bits |
| 8 | Start of the index, 64 bits |
| 16 | Consecutive values, with no separators or padding |
| Start of index | One 64-bit exclusive end offset per value, in order |

The first value starts at byte 16. Each later value starts where its predecessor
ends. Equal consecutive offsets represent empty values. The last value ends
at the start of the index. An empty archive occupies just the 16-byte header.

[The reader](archive.pel) uses positioned reads to check the entire index and
the exact file length before [the command](main.pel) copies the requested
range in 64 KiB blocks. Lookup reads eight index bytes per value and skips
all other payloads. There is no checksum. Changes that preserve a valid
layout can go undetected. A concurrent change or I/O failure while copying
can leave partial output.

## Check the transfer limit

The reader and writer use [`block_end`](../../lib/io.pel) to choose the next
byte range. Given `start <= length`, it returns the end of the file or
`start + 65536`, whichever comes first.

```sh
pel check examples/indexed_file block_end
```

This checks the linked function against its contract. The index parser,
the callers, native I/O and the complete program still have open obligations.
See [how to review a claim and verify the proof](../../docs/programming.md#checking-a-linked-function).
