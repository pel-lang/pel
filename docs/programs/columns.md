# Queries over columns

[column_run](../../core/examples/column_run.pel) runs a query over tables in memory: it filters,
computes, joins, groups and sorts. The query is a table of steps, not SQL. The steps
are checked once and then run on 1024 rows at a time. **Nothing here is proved yet, not
even that the code stays inside its slices.**

```
column_run(out: &mut [u64], work: &mut [u8], data: &[u8], plan: &[u64]) -> (Answer, usize)
```

- `plan` has six numbers for each step: what it does, where the result goes and four
  operands.
- `data` holds the values of all columns. A `COLUMN` step says where a column starts,
  its type and its number of rows. Types are signed and unsigned integers with 8, 16
  and 32 bits, signed integers with 64 bits, and text. Dates are numbers of days and
  decimals are scaled integers. A text column is a list of 32-bit offsets into bytes.
  A bit map can mark missing values.
- `work` holds everything that the query needs to remember. A `STORE` step sets the
  largest number of rows of a hash table or a sorted table.
- `out` gets one row after another. The first word of a row has a bit for each missing
  value, then follows one word for each value.
- A query is a list of passes. Each pass starts with `SCAN` for a table or `WALK` for
  a store. The steps after it work on 32 registers with one value for each row.

| Steps | Effect |
| --- | --- |
| `COLUMN` kind, start, bit map + 1, start of text, rows | names a column |
| `STORE` number, rows, cells, bits of the hash index and secret, sorted | names a store |
| `SCAN` rows; `WALK` store, in order | start a pass |
| `RANGE` column, outside, low, high | keeps rows between two bounds, or the others |
| `MATCH` column, comparison, start, length | compares a text column with a text in `data` |
| `LOAD`, `PACK`, `FIXED` | fill a register from a column, from texts of up to 7 bytes as sortable numbers, or with a constant |
| `MATH`, `COMPARE`, `AND`, `OR`, `NOT`, `MISSING` | compute a register |
| `WHERE` register, outside, low, high; `TAKE` | keeps rows; brings a register over to the rows that are left |
| `KEEP` store, registers, number, keys | adds rows to a store |
| `PROBE` store, registers, number, mode | joins with a store: all partners, rows with a partner, rows without one |
| `GROUP` store, registers, number; `SUM`, `COUNT`, `LEAST`, `MOST` | find the group of each row and add to its cells |
| `INTERN` register, store | gives equal texts the same number, for keys |
| `SORT` rows wanted, store, cells, order, number | sorts by up to 8 cells |
| `FETCH`, `TOTAL` | read a cell or a sum of a store |
| `EMIT` registers, number, limit | writes rows to `out` |

The exact fields are in [the test header](../../core/tests/column.h) and its
[test](../../core/tests/column.c).

The answer comes with a number:

- `Ok`: the number of rows in `out`.
- `Plan`: the query is not valid. The number is the step. `out` is unchanged.
- `Space`: `work` is too short. `out` is unchanged.
- `Full`: a store or `out` has no room for the next rows.
- `Overflow`: a result does not fit into 64 bits, or a text for `PACK` is too long.
- `Damaged`: a text offset points outside `data`.

Missing values follow SQL: a comparison with one is missing, a filter drops it, sums
skip it, joins never match it and groups treat all missing keys as equal. A sum is
exact in 128 bits. `TOTAL` reads either half, or the whole value if it fits into 64
bits. Rows with equal sort keys keep their order. Joins and groups give rows in the
order in which they were found.

Keys that were chosen to collide can make a hash table slow: 50,000 of them took two
seconds instead of half a millisecond. So a `STORE` step takes a secret number for its
hash: the lower 8 bits of its field are the bits of the index, the upper 56 the secret.
The caller draws it at random for each query when the data can come from someone
else, and the command always does. The results do not depend on it. With a secret number, 50,000
chosen keys take as long as random ones. Without one, that is with 0, the hash is fixed.
The command takes it from `random`, that is `getentropy` on macOS and `getrandom` on Linux,
the same source as for the seed of the cache server's hash table.

Elapsed time in milliseconds with one thread, best of 31 rounds, `column_run` and DuckDB in
turn, on an M4 Pro with 10 fast cores and macOS 26.5. The load was 4 to 7, this test included.
The tables lie in memory and have the shape of TPC-H (6.0 million rows of lineitem, 1.5 million
orders). DuckDB is version 1.5.2 with `SET threads = 1` and all other settings as delivered. The
C code is a loop written for this one query, compiled by Apple clang with `-O3`.

| Query | `column_run` | DuckDB | C `-O3` |
| --- | ---: | ---: | ---: |
| 1, without averages: 4 groups, 5 sums | 48 | 126 | 17.0 |
| 3: two joins, groups, first 10 | 14.0 | 30 | 23 |
| 6: three filters, sum of products | 4.0 | 13.1 | 8.5 |
| sum of one column | 2.1 | 2.6 | 0.91 |
| largest value | 2.4 | 4.5 | 0.76 |
| sum of products, checked for overflow | 5.4 | 5.3 | 2.4 |
| 50 groups, sum | 8.5 | 24 | 4.4 |
| one group for each order | 56 | 88 | 53 |
| join of lineitem and orders | 48 | 124 | 88 |
| sort orders by two columns | 28 | 63 | 125 |
| the first 10 of them | 1.2 | 1.7 |  |
| the first 10 if each row is better than the last | 7.4 | 1.1 |  |

DuckDB takes its memory during the query. `column_run` and the C code use memory that was
touched before. The C code sorts with `qsort`. The first query needs a plan with the
groups in two packed keys, and the third one joins in the order that the plan gives:
`column_run` has no optimizer.

## Several threads

[column_threads](../../core/examples/column_threads.pel) runs the same plans with up to `count`
[threads](../threads.md) and gives the same rows in the same order:

```
column_threads(out: &mut [u64], work: &mut [u8], data: &[u8], plan: &[u64], count: usize, threads: &mut Threads) -> (Answer, usize)
```

- A pass is divided into ranges of at least 65,536 rows if it ends in one `GROUP`, one `KEEP`
  or one `EMIT` without a limit. Passes with `INTERN`, and an `EMIT` after a `PROBE` that can
  give several rows, run in the caller.
- **Rows of a join table and groups are joined by the hash of the key.** Each part sorts what
  it found into one list for each thread. In a second [block](../threads.md) each thread takes its
  list from all parts and joins only its own keys. A third block puts groups back into the
  order in which one thread would have found them. Below 32,768 rows the caller joins alone.
- A part empties its index when its groups no longer fit into 1 MiB, and stops looking
  groups up when they rarely repeat. The second block joins the groups that then appear
  twice. There are more lists than threads if a list would not fit the cache.
- `SORT` takes a sample, finds the range of each row, and sorts the ranges side by side. Equal
  rows keep their order.
- **A `SORT` for the first `k` rows keeps only the best.** This holds for `column_run` too. If
  one pass fills the store and nothing else reads it, the pass drops rows that cannot be among the first
  `k`, in each part. Equal rows keep the order of the rows, so the answer does not depend on
  the number of threads. It is used for `k` up to 1,024, and up to 65,536 if `k` is at most a
  64th of the rows. Up to 1,024 it reads eight blocks of 1,024 rows first, spread over the
  table, to find a value that the first `k` rows must reach. So rows that get better and
  better cost no more than others.
- Threads need more memory: `work` must have free room behind the stores, for the registers
  and stores of all parts. With less room it takes fewer threads. The last 408 words of `out`
  are used during the run, and words behind the last row can change.
- If a query stops with an error, it can name another error than one thread would, because
  the parts read on where one thread had stopped.
- It is a function for programs, since it starts threads. **It has no proof.** The test
  compares it with `column_run` on random plans, with up to eleven parts and with small rooms.

Elapsed time in milliseconds, best of 31 rounds in turn, from the same run as the table above.
DuckDB 1.5.2 had the same number of threads (`SET threads`). It does more: general SQL, more
types, and tables larger than the memory.

| Query | Pel, 1 thread | 2 | 4 | 8 | DuckDB, 1 thread | 2 | 4 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 46 | 24 | 12.2 | 6.2 | 146 | 75 | 40 | 22 |
| 3 | 13.8 | 7.8 | 4.7 | 3.0 | 30 | 17.5 | 11.3 | 8.1 |
| 6 | 3.7 | 2.0 | 1.1 | 0.74 | 12.6 | 7.6 | 4.3 | 2.5 |
| 50 groups | 8.5 | 4.3 | 2.2 | 1.2 | 24 | 12.6 | 7.5 | 4.6 |
| 1.5 million groups, in the order of the key | 52 | 35 | 18.6 | 10.3 | 92 | 61 | 27 | 14.8 |
| 400,000 groups in random order | 60 | 64 | 36 | 19.3 | 77 | 62 | 43 | 25 |
| join of lineitem and orders | 47 | 32 | 16.9 | 11.1 | 123 | 65 | 33 | 21 |
| sort of 3.2 million rows by two numbers | 61 | 53 | 31 | 20 | 180 | 96 | 52 | 29 |
| first 10 of 1.5 million rows | 1.1 | 0.62 | 0.35 | 0.23 | 1.7 | 1.2 | 0.76 | 0.57 |
| the same, each row better than the last | 7.2 | 3.5 | 1.8 | 0.96 | 1.1 | 1.1 | 1.1 | 1.1 |

DuckDB is ahead in two places:

- **The first 10 if each row is better than the last.** `column_run` can drop no row then. DuckDB
  takes 1.1 ms with any number of threads, a seventh of the time of Pel with one.
- Groups in random order with two threads. Rows are first sent to the thread that joins or sorts
  them, which one thread need not do. So two threads gain little with many groups and with the
  sort, and here they are slower than one.

## The command

[column_tool](../../core/examples/column_tool.pel) loads CSV files and runs one query:

```sh
pel build core/examples/column_tool.pel column \
  --room cells=67108864 --room area=1073741824 --out column
./column sales.query 4
```

```
table sales sales.csv header
column day date
column shop text
column price decimal 2
store s0 1000 4 10 1
scan sales
range day 2026-01-01 2026-12-31
pack r0 shop
load r1 price
group s0 r0
sum 1 r1
count 3
sort s0 0 asc
sorted s0
fetch r0 0
total r1 1
fetch r2 3
emit r0,r1,r2
print letters decimal 2 int
```

This prints the sum of the prices and the number of rows for each shop.

- `table NAME FILE` takes `header` and a divider such as `|` as options. Then follows one
  `column` line for each column of the file: `i8` to `i64`, `u8` to `u32`, `decimal N`,
  `date`, `text` or `skip`. All tables come before the first step.
- An empty field is a missing value. `""` is an empty text.
- Every other line is a step. `rN` is a register and `sN` a store. Lists have commas and
  no spaces. A decimal number is written with all its digits, as in `0.05` or `24.00`.
- `store` takes rows, cells, bits of the index and 1 if it is sorted. A sum needs two cells.
- `is`, `differs`, `begins`, `below`, `upto`, `above` and `from` compare a text column with
  a text in single quotes. `eq` to `ge` compare registers. `where` and `range` take the
  lowest and the highest value to keep, `unless` and `outside` the others. `min` and `max`
  stand for the limits.
- `join`, `semi` and `anti` are the three modes of `PROBE`. `low` and `high` read the
  halves of a sum, which `print` joins as `wide N`. `known` counts values that are not
  missing. A `sort` ends with the order, such as `asc,desc-first`, where `-first` puts
  missing values first, and an optional number of rows. `group s0 -` has no key.
- `area` holds the text of a file, its columns and the memory of the query together.
  `cells` holds the result. A file must be smaller than `area` and cannot be a pipe.
- The second argument is the number of threads, 1 to 128. Without it there is one.
- Status 1 means a wrong line, a wrong value or a query that stopped, with the line. Status
  2 means that a file could not be read, the memory is too small or writing failed.

**What is proved:** `read_script` in the command reads the query and loads its tables. For
every text of a query and every content of the files, it stays inside its slices, never
overflows, and ends if the system calls do not fail with an interruption forever. That the
values and steps are right is only tested, against a Python model. `print_rows` in
[column_print](../../core/examples/column_print.pel) writes the result. It is safe in the same sense for
every number of rows and every value, right or wrong. Nothing is proved about running the
query.
