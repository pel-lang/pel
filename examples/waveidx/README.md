# Index the chunks in a WAV file

`waveidx FILE` lists top-level RIFF WAVE chunks in file order. It reads
the headers and skips the payloads, so memory use stays independent of
the audio length. Try it on a recording in your working directory.

```sh
work=$(mktemp -d)
pel build examples/waveidx --keep-call roles.role -o "$work/waveidx"
"$work/waveidx" recording.wav
```

Each tab-separated row gives the chunk header's byte offset from the
start of the file, the payload size in bytes, the four ID bytes in hex
and the [role](roles.pel). For example, `666d7420` is `fmt` followed by
a space. The comparison is case sensitive. Repeated IDs get separate
rows and unrecognized IDs keep their bytes with the role `unknown`.

Use a stable regular file. The 32-bit RIFF size must equal the file
length minus eight. An odd payload needs a pad byte, excluded from the
reported size. A file with no chunks produces no rows. A bad header or
incomplete chunk gives a diagnostic on stderr and exit code 1. Rows
already printed remain visible. The tool does not descend into lists,
check audio formats or support RF64.

## Check the tag classifier

The build keeps the call to `roles.role` so you can check the instructions
that run in `waveidx`. Ask Pel to describe the result of the function and
check that description against the executable.

```sh
pel check examples/waveidx --symbol roles.role --keep-call roles.role \
    --exact-result --program "$work/waveidx" --out "$work/proof"
```

Read the proposed declaration in `"$work/proof/contract.peli"`. For an
independent check, use a [separately written declaration](roles.peli)
and the symbol in the executable.

```sh
pel verify "$work/proof" examples/waveidx/roles.peli \
    --symbol pel_local_role --program "$work/waveidx" --python
```

The proof runs from function entry to return. It checks the length test,
the lookup and both return paths. An unknown four-byte tag and a slice of
any other length both yield zero. The proof requires a valid readable
slice, the stated code and table placement, and a return address outside
the function. It leaves file access, chunk boundaries and output open.
