# LZ4

[lz4_tool](../../core/examples/lz4_tool.pel) compresses and decompresses LZ4 files. **The
functions that read LZ4 are proved memory safe. The compression and the command
around them have no proof yet.** For the machine code of `lz4_block`, `lz4_open`,
`lz4_read`, `lz4_drop` and `xxh32` this is proved, for every input, damaged or not:

- They read and write only inside the slices that the caller gives them. They use
  no stack.
- They end.
- The places that `lz4_block`, `lz4_read` and `lz4_drop` return lie inside the
  input or the output.

The proof also shows that no calculation of the source overflows, except where the
source asks for it. The claim that a receiver reads does not mention this, because
it speaks only about the machine code.

What they expect from the caller, beside slices that do not overlap:

- `lz4_block`: `start` lies in `out`, `out` is shorter than 2^48 bytes and `src`
  shorter than 2^32.
- `lz4_open`: a state of 24 words and a dictionary of at most 64 KiB.
- `lz4_read` and `lz4_drop`: a state for which `fits` holds together with the
  length of `out`. `lz4_open` makes such a state for every `out` that has at least
  as many bytes as the number it returns. Both functions keep it for the same
  `out`. For `lz4_read`, `out` is shorter than 2^48 bytes.

**That the decompressed text is right is tested, not proved.** The contracts say
nothing about the bytes of `out`, and nothing about when input counts as damaged.
In the compression, `clear` is proved to empty a table. The contracts of
`lz4_pack` and `lz4_best` say what a correct result is. They are goals, not proven
statements.

```sh
pel build core/examples/lz4_tool.pel lz4 --room area=33554432 --out lz4
./lz4 data data.lz4
./lz4 -d data.lz4 > data
```

Without an output name it writes to standard output, and without an input name,
or with `-`, it reads standard input. A name that ends in `.lz4` is decompressed
unless `-z` is given. The status is 1 for damaged input and 2 for a wrong option
or a failed call. A failed run removes its output file. A new file is readable by
its owner only, and only `-f` replaces a file.

| Option | Meaning |
| --- | --- |
| `-d` `-z` | decompress, compress |
| `-f` | replace the output file |
| `-1` to `-12` | effort: `-1` (default) and `-2` are the fast mode, from `-3` on slower and smaller |
| `-D FILE` | use the last 64 KiB of a file as dictionary, in both directions |
| `-B4` to `-B7` | blocks of 64 KiB, 256 KiB, 1 MiB, 4 MiB (default) |
| `-BD` | linked blocks |
| `-BX` | a checksum for each block |
| `--no-frame-crc` | no checksum of the content |
| `--content-size` | store the size of the input file |

It reads everything that the `lz4` command writes: all block sizes, linked and
stored blocks, all checksums, several frames in a row, skippable frames and the
legacy format. It does not write the legacy format, and it does not check the
number of a dictionary. With a wrong dictionary the result is wrong or the input
counts as damaged. The checksum of the content finds this.

- [lz4](../../core/examples/lz4.pel) has `lz4_block(out, start, src)` for one block. It
  writes behind the first `start` bytes of `out`, and matches can reach back
  into them. `Ok` comes with the end of the result. The bytes behind it can
  hold anything. `Invalid` and `Full` come with the place in `src` of the
  sequence that is damaged or does not fit.
- `lz4_block` refuses an offset of zero, which the C library accepts. It accepts
  a match close to the end of a block, which the C library refuses.
- [lz4_frame](../../core/examples/lz4_frame.pel) reads frames from input that arrives in
  pieces. `lz4_read` stops when it needs more input or more room, and `lz4_drop`
  makes room but keeps the last 64 KiB for later matches.
- [lz4_pack](../../core/examples/lz4_pack.pel) compresses one block quickly, and
  [lz4_best](../../core/examples/lz4_best.pel) searches longer for a smaller result. Both
  take the block after `start` bytes of history and a table from the caller. The
  table can hold anything: it only affects the size and the time. If the output
  has room for the known bound, `n + n / 255 + 16` bytes, there is always a
  result.
- [lz4_write](../../core/examples/lz4_write.pel) writes the header, the blocks and the end
  of a frame.
- [xxhash](../../core/examples/xxhash.pel) computes the 32-bit xxHash.

The tests compare all of this with simple C versions on random and damaged data,
with guard pages around the slices. If `lz4` is installed, they also compare the
command with it over many sizes and options.

Speed of decompression in GB/s of output on an M4 Pro, best of 20 runs on a shared machine, with
blocks of 4 MiB from `LZ4_compress_default`. The C version is
`LZ4_decompress_safe` of liblz4 1.11.1 from Homebrew.

| Data | Ratio | Pel | C |
| --- | ---: | ---: | ---: |
| English text and manuals | 2.4 | 5.5 | 5.0 |
| Source code | 3.1 | 5.0 | 4.6 |
| JSON | 2.6 | 6.1 | 5.0 |
| Program | 1.9 | 5.3 | 5.4 |
| Table of integers | 1.6 | 4.8 | 4.0 |
| Pictures | 1.4 | 32 | 38 |
| Random bytes | 1.0 | 36 | 51 |

Compression in GB/s of input, on the same machine and data, best of 15 runs. C is
`LZ4_compress_default`. Both use a table of 16 KiB.

| Data | Ratio, Pel | Ratio, C | Pel | C |
| --- | ---: | ---: | ---: | ---: |
| English text and manuals | 2.52 | 2.42 | 0.69 | 0.76 |
| Source code | 3.08 | 3.07 | 0.81 | 0.79 |
| JSON | 2.67 | 2.58 | 1.09 | 0.99 |
| Program | 1.95 | 1.90 | 0.85 | 0.92 |
| Table of integers | 1.59 | 1.57 | 0.89 | 0.78 |
| Pictures | 1.36 | 1.36 | 8.3 | 9.2 |
| Random bytes | 1.00 | 1.00 | 34 | 49 |

The whole command on 30 MB of the same data, CPU time in seconds, best of 2 runs,
against `lz4` 1.11.1 with `-T1`:

| Level | Ratio, Pel | Ratio, C | Pel | C |
| --- | ---: | ---: | ---: | ---: |
| `-3` | 2.010 | 1.991 | 0.51 | 0.30 |
| `-6` | 2.025 | 2.028 | 0.73 | 0.45 |
| `-9` | 2.041 | 2.040 | 1.42 | 0.72 |
| `-12` | 2.043 | 2.047 | 2.07 | 1.55 |
