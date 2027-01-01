# Find peaks and pits in an elevation grid

Rank hills by how far you have to descend to reach higher ground, and
basins by how far you have to climb to reach lower ground. Try the
[sample grid](hills.hgt) from the top of the checkout or extracted archive.

```sh
pel run examples/relief -- 8 2 5 examples/relief/hills.hgt
```

This reads eight columns, keeps features with at least two units of
relief and prints the top five as tab-separated rows.

```text
kind	row	column	elevation	saddle	relief	root
pit	3	3	-9	14	23	1
peak	5	1	14	-9	23	1
pit	0	0	-7	3	10	0
peak	1	5	12	3	9	0
pit	0	7	-3	4	7	0
```

Rows and columns start at zero. From the peak at (1, 5), the best route
to a higher peak drops from 12 to 3 at the saddle, giving 9 units of
relief. Each connected region has one highest peak and one lowest pit.
For these two roots (`root` is 1), relief is the full elevation range of
the region. If heights tie, the first cell in row order wins. Cropping
the grid or introducing gaps can change the result.

## Input and options

```text
relief [--serial] [--four] COLUMNS MIN_RELIEF LIMIT GRID
```

Use a regular file of signed big-endian 16-bit samples in row order,
without a header. The value -32768 marks a missing cell. The program
infers the row count from the file length. An empty file or partial
row gives an error. Each dimension can be at most 8192, with at most
16777216 samples in total. Both sweeps keep their grids in memory.

* `MIN_RELIEF` ranges from 0 to 65534 in the units of the grid. Zero
  relief is reported only for roots of flat regions.
* `LIMIT` ranges from 1 to 1048576 across peaks and pits together.
  Results go from greatest to least relief. Ties favor the earlier cell
  in row order, then the peak at that cell.
* `--four` excludes diagonal steps. Missing cells cannot be crossed.
* `--serial` runs the two sweeps in sequence. By default the program
  requests two workers.

[Each sweep](sweep.pel) visits cells from highest to lowest, using negated
heights for pits. When two regions meet, the higher summit wins. Equal
heights favor the earlier cell. The other summit records the level where
they met. Each worker keeps its best candidates in a [bounded heap](best.pel).
After both return, the [writer](report.pel) merges the two ranked lists.

## Check the ranking key

Keep a call to `candidate_key` in the executable. Use the same option
to produce its proof, then check it against the [local declaration](candidate_key.peli),
the original program object and the executable with both proof readers.

```sh
work=$(mktemp -d)
pel build examples/relief --keep-call candidate_key --objects "$work/objects" -o "$work/relief"
"$work/relief" --serial 8 2 5 examples/relief/hills.hgt
pel check examples/relief candidate_key --keep-call candidate_key --out "$work/proof"
pel verify "$work/proof" examples/relief/candidate_key.peli \
    --object "$work/objects/pel.program.o" --program "$work/relief" --python
```

The key puts relief above 25 bits holding the reversed cell index.
A larger key wins. The checked entry assumes relief at most 65534 and
a cell index below 33554432, including the grid's one-cell border.
The proof covers the arithmetic at this entry. The caller's bounds,
sweeps, heap, worker execution, I/O and complete program remain open.
