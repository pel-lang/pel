# Matrix product

[matrix](../../core/examples/matrix.pel) multiplies matrices of 32-bit integers. The result is
exact modulo 2^32. **Both functions are proved**: for every call with valid slices they return
the product, write nothing else and stay inside the slices.

```
matrix_multiply(out: &mut [u32], a: &[u32], b: &[u32], v: &[View]) -> Answer
```

- `v` holds one `View` for `out`, `a` and `b`, in this order: the rows, the columns
  and the stride, the distance from one row to the next in elements. To use a part of
  a larger matrix, pass the slice from its first element and the stride of the whole.
- `Shape` means that the shapes do not fit together, that a stride is smaller than
  the number of columns, or that `v` does not have three entries. `Space` means that
  a slice is too short. In both cases `out` is unchanged. Without rows or columns the
  answer is `Ok` at once.
- Element `k` of `out` stands in row `k / stride` and column `k % stride`. The contract says for each
  element either that it is the product at this place or that it keeps its value.
- The elements between the rows of `out` keep their values. `a` and `b` can overlap,
  `out` cannot overlap them.
- `matrix_plain` has the same contract and uses three plain loops. `matrix_multiply`
  copies `b` in narrow strips to the stack and computes 4 rows and 16 columns at once
  with [vectors](../reference.md#vectors). The caller grants 18,000 bytes of stack for
  strips of 240 rows; before it was 9,008 for strips of 56 rows.

The kernel keeps its 16 sums in an [array in registers](../reference.md#arrays-in-registers) and
needs one line of invariant for each of its two loops. The other help for the proof is ten short
lemmas about rows and columns, such as `t / s * s + t % s == t`, and the lines that apply them.

The test also compares both with a C version for all small shapes and for sizes around the
limits of the blocks, with guard pages around the slices.

Speed in billions of multiply-adds per second on an M4 Pro, one thread, best of three runs,
Apple clang 17.0.0. Proofs and builds kept 7 to 9 of the 14 cores busy, the load average was 33:

| Size | `matrix_multiply` | C, no vectors | C, `-O3` | C, NEON by hand |
| --- | ---: | ---: | ---: | ---: |
| 16 x 16 | 41 | 5.7 | 8.4 | 18 |
| 64 x 64 | 54 | 7.9 | 14 | 50 |
| 256 x 256 | 57 | 8.3 | 15 | 56 |
| 512 x 512 | 59 | 7.6 | 16 | 57 |

The columns for C without NEON show the faster of two versions, the same blocks and three plain
loops in the order row, inner, column. The version with NEON by hand is ours, there is no library
for integers to compare with. It takes blocks of 240 by 128 elements, `matrix_multiply` 240 by 512.

[matrix_threads](../../core/examples/matrix_threads.pel) gives each thread a range of rows
([threads](../threads.md)). Each part copies its own strips of `b`. The command prints the least
time of several runs and compares the result with that of one thread. **It has no proof.**

```sh
pel build core/examples/matrix_threads.pel matrix_time --out matrix_time --room room=1100000000
./matrix_time 4096 8 3
```

Billions of multiply-adds per second, elapsed time, best of the runs in 8 seconds. The
server has 64 cores (Neoverse V2) and had a load of 112 to 133 from other work, so these
are lower limits, above all with 8 threads. C is the version with NEON by hand (gcc), with the
same rows for each thread and `pthread_create`. Both tables with threads were measured with
strips of 56 rows:

| Size | Threads | Pel | C, NEON by hand |
| --- | ---: | ---: | ---: |
| 256 x 256 | 1 | 19.6 | 17.0 |
| | 4 | 58.1 | 44.4 |
| | 8 | 40.0 | 24.7 |
| 1024 x 1024 | 1 | 17.3 | 15.9 |
| | 4 | 51.7 | 40.2 |
| | 8 | 68.8 | 60.5 |
| 4096 x 4096 | 1 | 16.8 | 15.5 |
| | 2 | 33.5 | 30.4 |
| | 4 | 65.5 | 61.5 |
| | 8 | 97.1 | 87.5 |

The same number on an M4 Pro with 10 fast cores and a load of 5 to 12, at 512 x 512:

| Threads | Numbers | 1 | 2 | 4 | 8 |
| --- | --- | ---: | ---: | ---: | ---: |
| Pel | integers, 32 bits | 52 | 100 | 192 | 332 |
| C, NEON by hand | integers, 32 bits | 60 | 116 | 222 | 365 |
| OpenBLAS `sgemm` | floats, 32 bits | 746 | 754 | 767 | 776 |
| OpenBLAS `dgemm` | floats, 64 bits | 124 | 137 | 124 | 125 |

There is no library for integers to compare with. Floats are another task, and OpenBLAS uses the
matrix unit of the M4 for them. So the distance to it says little about this code, only that
the processor can do far more for a program that may use floats.
