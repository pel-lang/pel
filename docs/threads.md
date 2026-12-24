# Threads

`together` runs the parts of a block on several threads and waits for all of them.

```pel
fn sum_parts(a: &[u64], part: &mut [u64], threads: &mut Threads) -> u64
{
    together i in 0..part.len() {
        part[i] = sum(a[i * a.len() / part.len()..(i + 1) * a.len() / part.len()]);
    } stack 4096;
    return sum(part);
}
```

- A part is one call of a private function. It gives its result to one element, or the
  call stands alone and the part writes into its slices.
- **The compiler checks that the parts stay apart.** It refuses two parts that may write
  one element, and a part that may read what another one writes. For this it must see
  that the piece `x[low..high]` of a part ends before the piece of any later part begins,
  or after it. It uses `+`, `-`, `*`, division, the conditions of `choose` and the range
  of `i`, for instance for `x[i * n / 3..(i + 1) * n / 3]`. It refuses what it cannot see,
  so it also refuses some right programs. It assumes that no formula overflows or goes
  below zero.
- Values that depend on `i` can stand before the call. Here the last piece is shorter:

  ```pel
  together i in 0..n {
      let end = choose((i + 1) * size < x.len(), (i + 1) * size, x.len());
      fill(x[i * size..end], i);
  } stack 4096;
  ```

- These values and the arguments may read memory that no part writes. They may not call
  a function.
- **`apart` compares the pieces before the start**, for pieces whose bounds are not known to
  the compiler, such as counts from an earlier block:

  ```pel
  together i in 0..n apart {
      fill(x[at[i]..at[i + 1]], i);
  } stack 4096;
  ```

  The caller computes the pieces of all parts first. Each must end inside its slice and before
  the next begins, in the order of `i`. Empty pieces are allowed. If this holds, the threads
  start. If not, the parts run one after the other in the caller, and the result is that of a
  plain loop.
  - The bounds may only come from numbers and from memory that no part writes. The compiler
    refuses other blocks, and a part that writes a whole slice.
  - A bound beyond the slice is the same error as without threads.
  - The comparison does not see a rule that the caller broke: if a function gets two slices
    that lie on one another, parts can still meet there. The language forbids such a call.
- **Without `apart` the compiler adds the same comparison where a sum or product could
  overflow:** if a bound multiplies or divides something that depends on `i` by more than a
  small constant, as in `x[i * n..(i + 1) * n]`, or if a block names a written slice twice. A
  block such as `x[i] = f(i);` or `fill(x[8 * i..8 * i + 8]);` needs no comparison.
- A block whose comparison failed adds 1 to the word at byte 264 of the room, so you can see
  why a program does not get faster. The word at byte
  256 counts the blocks that could start threads.
- `threads: &mut Threads` is a room that only `together` uses. A program takes it as a
  parameter and hands it on. Each part but the last needs 128 KiB of it. The default of
  16 MiB is enough for 129 parts, `--room threads=BYTES` changes it.
- **If a thread cannot start, or the room is too small, the caller runs this part and all
  later ones itself.** The result is the same. The last part always runs in the caller.
- The block, the room and the names that the block uses may have at most 20 words.
- `stack 4096` bounds the stack of a part, at most 65,536 bytes. The compiler refuses a
  part that needs more. A page without access lies below each stack. The selected
  function needs a stack bound too, which includes 8 KiB for the thread library.
- Not possible yet: a part that makes system calls or takes vectors, and a block in a
  library function. Only a program that [program.py](../core/program.py) builds has the start
  code for threads.
- **A function with one block can be proved**, for example those in
  [sums_apart](../core/tests/sums_apart.pel) and [pieces](../core/tests/pieces.pel). The claim covers the exact bytes, all orders in
  which the threads can run, and writes that other threads see late:
  - At every step each thread reads and writes only the slices, the stack and the room, and
    never stops at an instruction that the processor does not know.
  - No two threads are ever about to use the same byte while one of them writes it.
  - When a thread uses a byte, it must already have seen every write of another thread to
    that byte, also one that is only announced.
  - The two rules above leave out two words of 8 bytes in each 128 KiB of the room, at bytes
    0 and 128. They start and end a part. Threads use them only through loads with acquire
    and stores with release.
  - If the function returns, its result and its slices are as the contract says, and
    no other byte has changed.
- **`ensures` states what each part leaves**, and the contract can use it. The function
  `sum_four` proves that its result is the sum:

  ```pel
  together i in 0..4
      ensures part[i] == total(a[i * a.len() / 4..(i + 1) * a.len() / 4], (i + 1) * a.len() / 4 - i * a.len() / 4)
  {
      part[i] = add(a[i * a.len() / 4..(i + 1) * a.len() / 4]);
  } stack 4096;
  ```

  Each part proves the clause from the `ensures` of its function. The clause speaks only about
  the element that its part gives, and cannot use `old` yet. Without the clause the function
  learns only that `part` may have changed.
- **The claim does not say these things:**
  - It does not say that the function returns. Each part is proved to end, but nothing
    is proved about a run of all threads together.
  - It trusts the start code of the threads, as listed below, and what the kernel reads
    when a thread waits or starts.
  - It does not say what a part leaves in a piece `x[a..b]`. The function learns only that
    `x` may have changed. `ensures` works for the element `x[i]` that a part gives.
- A proof needs: one block in the program, parts that give a `u64` to `x[i]` or nothing,
  at most one piece of each written slice, no system call, no recursion and no import of
  the function by its declaration. For everything else each command that would claim a
  proof stops with "no proof is available yet for together" and the reason.
- Conditions of the claim that only the caller can meet (`conforms_crew` in
  [seat](../core/proof/threads/seat.thy)): nobody writes to the code. All functions need this,
  here it holds for the other threads too. The room lies apart from the code and begins
  at a multiple of 16. No word in it that starts or ends a part holds a number that this
  call will use. The start code gives a new room of zeros.
- Assumed, not proven: `clone` and `futex` on Linux, `pthread_create` and `pthread_join`
  on macOS start a thread at most once and wait until it has ended. The start code gives
  the thread its stack, its number and its entry. It changes no register that a function
  keeps and uses at most 8 KiB of the caller's stack. The processor follows the order
  that the model allows for `ldapr` and `stlr`. It needs `ldapr` (Armv8.3).

[team](../core/examples/team.pel) adds numbers and multiplies matrices with as many threads as
you ask for, and compares the result with that of one thread:

```sh
pel build core/examples/team.pel team --out team
./team sum 1000000 4
./team product 1000 8
```

**Use it only for large work.** Every block starts new threads. The time to sum `u64`
numbers in microseconds, median of 1,001 runs (41 for 64 MiB), the same loop without
vectors in both languages. C uses `pthread_create`.

| Mac (M4 Pro) | 1 thread | 2 | 4 | 8 |
| --- | --- | --- | --- | --- |
| 4 KiB, Pel | under 1 | 21 | 43 | 46 |
| 4 KiB, C | under 1 | 21 | 43 | 46 |
| 64 KiB, Pel | 2 | 13 | 37 | 72 |
| 64 KiB, C | 2 | 13 | 38 | 70 |
| 1 MiB, Pel | 36 | 67 | 57 | 118 |
| 1 MiB, C | 36 | 61 | 54 | 116 |
| 64 MiB, Pel | 2,292 | 1,207 | 956 | 716 |
| 64 MiB, C | 2,285 | 1,202 | 899 | 701 |

| Linux (Graviton 4) | 1 thread | 2 | 4 | 8 |
| --- | --- | --- | --- | --- |
| 4 KiB, Pel | 0.3 | 45 | 2,000 | 2,936 |
| 4 KiB, C | 0.2 | 52 | 2,002 | 3,032 |
| 64 KiB, Pel | 4 | 928 | 51 | 106 |
| 64 KiB, C | 3 | 961 | 56 | 161 |
| 1 MiB, Pel | 65 | 54 | 64 | 109 |
| 1 MiB, C | 53 | 52 | 66 | 156 |
| 64 MiB, Pel | 4,411 | 2,348 | 1,192 | 748 |
| 64 MiB, C | 3,903 | 2,172 | 1,075 | 766 |

- Both machines were busy with other work, the Linux machine with 100 tasks on 64 cores.
- Four threads begin to win at about 4 MiB, 150 to 270 microseconds of work: 104 instead
  of 144 on the Mac, 118 instead of 274 on Linux. Below 100 microseconds one thread is
  better.
- At best a start and its end cost about 20 microseconds for one more thread, 20 to 45
  for three and 35 to 100 for seven. **On a busy machine a block can take 1 to 3
  milliseconds longer**, because a thread waits for a free core. C has the same wait.
- With one thread the loop of the Linux compiler (gcc) is 13 to 25 percent faster than
  the loop of Pel.
