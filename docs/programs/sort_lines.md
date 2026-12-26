# Sort lines by byte value

[`sort_lines`](../../core/examples/sort_lines.pel) reads a regular file and
writes its lines in ascending order to standard output. Use `-u` to keep
one copy of each distinct line.

```sh
pel build core/examples/sort_lines.pel sort_lines --out sort_lines
printf 'pear\napple\npear\nfig' > fruit.txt
./sort_lines -u fruit.txt
```

```text
apple
fig
pear
```

The command takes `sort_lines [-u] [--] FILE`. Use `--` before a name
that begins with a dash. Choose a different file for redirected output.
The shell truncates the output file before running the program.

- Lines are compared lexicographically as unsigned bytes. The first
  different byte decides. A prefix sorts before a longer line.
- Only LF ends a line. CR, zero bytes and bytes outside UTF-8 are ordinary
  data. An empty line sorts first. Duplicate empty lines follow the same
  rule as other duplicates.
- Each output line ends in LF, even if the final input line had no LF.
  An empty file gives empty output. A final LF adds no extra line.

Use a file that stays unchanged during the read. The program seeks to
the end to find its size, then reads from offset zero with positional
reads. It checks for early EOF and extra data, but concurrent changes can
still escape detection. Pipes and devices are unsupported.

Status 0 means success, 2 means incorrect arguments and 1 means a file,
memory or output operation failed. Errors go to standard error. A write
failure can leave partial output. Closing a pipe can cause `SIGPIPE`.

## Memory and sorting

The program uses [`pages`](../reference.md#temporary-page-allocations) to request anonymous memory. One byte slice
holds the file. After counting the lines, the program requests two
slices of 64-bit offsets, one entry per line in each. For a file of
`B` bytes and `N` lines, the mappings request
`B + 16 * N` bytes before page rounding. They are released when their
functions return, including on error. No `--room` settings are needed.
The input and offsets must fit in memory.

An iterative merge sort alternates between the two offset slices, doubling
the run length after each pass. Line bytes stay in place. A comparison
examines at most the length of the line it takes from a run, plus one.
Each pass therefore takes linear work in the file size and line count.
There are at most `ceil(log2(N))` passes for a nonempty file. Long lines
are written directly in chunks.

The [native tests](../../core/tests/sort_lines.py) compare both modes with
Python on binary files, including long common prefixes, repeated lines,
sorted and reversed data. They also exercise allocation and I/O failures.
The sorter and the use of `pages` have no machine-code proof yet.
