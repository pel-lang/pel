# Compare two files

[cmp](../../core/examples/cmp.pel) reads two files in blocks of 32 KiB.
It prints nothing. The exit status is 0 for equal files, 1 for a difference
and 2 for a usage or I/O error.

```sh
pel build core/examples/cmp.pel --out cmp
./cmp first.bin second.bin
pel check core/examples/cmp.pel --out comparison
pel verify comparison core/examples/cmp.pel --program ./cmp
```

A short read can happen before the end of a stream. [read_block](../../core/lib/streams.pel)
keeps reading until its buffer is full, it sees EOF or a call fails.
The program schedules a close after each successful open. If the second
open fails, it still closes the first file.

The proof concerns the function in the executable and the I/O history
of its calls. On status 0 the bytes read form equal pairs of blocks,
including the final partial pair, and the program observed EOF. The
history records bytes in read order. It does not distinguish the files
or establish which path supplied each byte. The proof does not establish
the converse for status 1, that both descriptors reached EOF or that a
failed close released a descriptor.

[Native tests](../../core/tests/compare_files.py) compare files and pipes.
A [second test](../../core/tests/compare_files.c) supplies short reads,
interruptions and failures, and checks which descriptors the code closes.
