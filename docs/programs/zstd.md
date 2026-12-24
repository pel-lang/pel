# Zstandard

[zstd_tool](../../core/examples/zstd_tool.pel) decompresses Zstandard files (RFC 8878). **The functions
that read Zstandard are proved memory safe. The command around them has no proof yet.** For the
machine code of `zstd_open`, `zstd_book`, `zstd_read`, `zstd_drop` and `zstd_decompress` this is
proved, for every input, damaged or not:

- They read and write only inside the slices that the caller gives them, and a stack of at most
  2,048 bytes.
- They end.
- The place in the input that `zstd_read` returns lies inside the input, and the end of the data
  that `zstd_drop` and, after `Ok`, `zstd_decompress` return lies inside `out`.

The proof also shows that no calculation of the source overflows, except where the source asks
for it. What the functions expect from the caller, beside slices that do not overlap:

- `state` has at least 8,704 words and `room` at least 131,200 bytes. For `zstd_read` and
  `zstd_decompress`, `out` and the input are shorter than 2^48 bytes.
- Nothing but these functions writes into `state`. `zstd_open` accepts any words. The others need
  the conditions `sound` and `light`, which `zstd_open` makes and all of them keep.
- `zstd_book` comes directly after `zstd_open`. `zstd_read` and `zstd_drop` get an `out` that is
  at least as long as `state[0]`.

**That the decompressed bytes are right is tested, not proved.** The contracts say nothing about
the bytes of `out`, and nothing about when input counts as damaged.

```sh
pel build core/examples/zstd_tool.pel unzstd --room area=536870912 --out unzstd
./unzstd data.zst > data
./unzstd -D dictionary < data.zst > data
```

Without a name it reads standard input, without a second name it writes to standard output.
`-f` replaces the output file. Windows up to 128 MiB are allowed, `--long=31` allows what the
room `area` can hold. The memory in use is about twice the window and a few MiB. The status is
1 for damaged input and 2 for a wrong option or a failed call.

[zstd_frame](../../core/examples/zstd_frame.pel) is the library:

```
zstd_open(state: &mut [u64], bound: usize) -> usize
zstd_decompress(state: &mut [u64], room: &mut [u8], out: &mut [u8], src: &[u8]) -> (Reply, usize)
```

- `state` has 8,704 words for the tables, `room` 131,200 bytes for the literals of a block.
  `zstd_open` prepares `state` once. After that it can be used for any number of calls.
- `src` holds complete frames, one after another, also skippable ones. `Ok` comes with the
  number of bytes in `out`. Every other reply comes with the place in `src` of the header or
  block that was refused, and `out` can hold anything.
- `More`: the input ends too early. `Full`: `out` is too short. `Header`, `Window`, `Block`,
  `Sum` and `Size` name what is damaged. `Book`: the frame needs another dictionary.
- `zstd_read(state, room, out, src)` reads input that arrives in pieces. `zstd_open` takes the
  largest window that is allowed, and `out` needs room for the dictionary, this window and
  128 KiB. The reply `More` asks for input, with the number of bytes in `state[1]`, and `Drain`
  for room: `zstd_drop(state, out)` keeps the window and removes the rest. `state[0]` is the end
  of the data in `out`.
- `zstd_book(state, out, dictionary)` after `zstd_open` loads a dictionary for `zstd_read`,
  a trained one or any bytes.

It is stricter than libzstd 1.6.0 in two points, both named by the RFC. The library accepts
Huffman streams that are not used up exactly (4.2.2) and codes of 12 bits (4.2.1, at most 11).
Libzstd 1.5.5 also accepts reserved bits that are set and sequences that leave bits over, which
1.6.0 refuses. With a library before 1.6.0 the test only counts such differences.

[zstd](../../core/examples/zstd.pel) decodes one block, [xxh64](../../core/examples/xxh64.pel) computes the checksum.
No condition says that the tables hold right numbers. A number from a table is cut to the size of
the table before it is used as a place, so a wrong one could only lead to wrong bytes. `light`
limits the bits and letters of one step with a Huffman table. A test evaluates `sound` and
`light` after each call, and also checks the tables themselves: each state stays in its table,
and all cells of a Huffman code agree.

The tests use eight stored frames, with every cut, short rooms, random pieces, changed bytes and
guard pages. If `zstd` is installed, they also compare random frames of all levels, changed
frames and changed dictionaries with its library, and the command with `zstd`.

Speed of decompression in GB/s of output on an M4 Pro, best of 40 runs on a machine with a load
of 79, one frame for each file at level 3. The C version is `ZSTD_decompressDCtx` of libzstd
1.6.0 from Homebrew.

| Data | MB | Ratio | Pel | C | Pel / C |
| --- | ---: | ---: | ---: | ---: | ---: |
| English text and manuals | 8.0 | 4.2 | 2.38 | 2.06 | 1.16 |
| Source code | 2.2 | 4.9 | 2.38 | 2.03 | 1.17 |
| JSON | 3.9 | 4.4 | 2.23 | 1.87 | 1.19 |
| Program | 5.4 | 2.7 | 1.74 | 1.62 | 1.07 |
| Program (`zsh`) | 1.4 | 2.1 | 1.59 | 1.53 | 1.04 |
| Table of integers | 4.0 | 3.7 | 1.76 | 1.93 | 0.91 |
| Pictures | 2.4 | 1.4 | 25 | 34 | 0.74 |
| `gzip` file | 0.4 | 1.0 | 61 | 71 | 0.86 |
| Random bytes | 4.0 | 1.0 | 57 | 78 | 0.73 |
| Zeros | 4.0 | 27972 | 62 | 167 | 0.37 |

All ten files together take C 1.08 times as long as Pel. The geometric mean of the last column
is only 0.88: it counts each file the same, while in the total the pictures, the `gzip` file, the
random bytes and the zeros hardly count, because both programs need almost no time for them.

Small frames have the speed below, as the geometric mean over the first six files. Most of their
time goes into building tables.

| Size of a frame | Pel / C |
| --- | ---: |
| 1,000 bytes | 0.91 |
| 4 KiB | 0.92 |
| 16 KiB | 1.00 |
| 64 KiB | 1.02 |
