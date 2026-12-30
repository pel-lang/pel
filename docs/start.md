# Start here

[Install Pel](install.md) on Apple silicon or ARM64 Linux. To write a program
with `fn main()`, see [Writing a program](programming.md). It covers modules,
dynamic storage, files and checking a linked function.

This page uses the entry convention for whole-program proofs. You will specify
what a function reads, writes and returns and check a proof of the machine
code with an independent verifier.

## A program that reads its input

This one adds the numbers that it reads, one on each line. Write this to `sum.pel`:

```pel
use files;
use numbers;
use system;

pub fn sum(args: &[u8], room: &mut [u8]) -> usize with io
    requires room.len() == 1048576
{
    let (n, error) = read_all(INPUT, room);
    if error != 0 || n == room.len() { return 1; }
    let mut total = 0;
    let mut at = 0;
    while at < n
        invariant at <= n + 1
    {
        let (size, value, fits) = read_number(room[at..n]);
        if size == 0 || fits == false || value > MOST - total { return 2; }
        total = total + value;
        at = at + size;
        if at < n && room[at] != b'\n' { return 2; }
        at = at + 1;
    }
    let end = put_number(room, 0, total);
    room[end] = b'\n';
    if write_all(OUTPUT, room[0..end + 1]) != 0 { return 1; }
    return 0;
}
```

```sh
pel build sum.pel
printf '12\n30\n' | ./sum
```

It prints `42`. `sum` is one executable file that needs nothing else.

- A program is a function with `-> usize with io`. The number that it returns is
  its exit status.
- `args` holds the arguments. Pel has no allocation: every further `&mut` slice
  is a buffer that the program gets at the start, with the size that `requires`
  asks for.
- `use files;` and `use numbers;` take functions from the library that comes with
  Pel, [core/lib](../core/lib). A file of that name beside your own comes first.
- Every index and every sum has to be right. Leave out the test
  `value > MOST - total`, and `pel check` refuses the addition, because the sum
  may not fit into 64 bits.

Now prove it:

```sh
pel check sum.pel
```

```text
sum: proved, 1356 bytes of machine code (2.8 s)
  sum(args: &[u8], room: &mut [u8]) -> usize
  For every call with valid slices, where room overlaps no other slice and with:
      room.len() == 1048576
  this holds:
    - it reads only args and room and writes only room
    - it makes only the system calls that its files declare, each with allowed arguments
    - it never hangs between two calls
  Not said:
    - the result: it may be any value, also data that the function has read (write 'ensures' to say which)
    - what room holds afterwards
    - what it prints or writes to files
    - that it ends whatever the system answers
```

This holds for every input, not for some tests: the program stays inside its
buffers whatever it reads. `Not said` names what is not proved, and here that
includes the sum itself. Read it each time.

## A function that says what it does

Write this to `largest.pel`:

```pel
pub fn largest(xs: &[u32]) -> usize
    requires 0 < xs.len()
    ensures result < xs.len(), forall j in 0..xs.len(): xs[j] <= xs[result]
{
    let mut best = 0;
    for i in 1..xs.len()
        invariant best < xs.len(), forall j in 0..i: xs[j] <= xs[best]
    {
        if xs[i] > xs[best] { best = i; }
    }
    return best;
}
```

- `requires` is what the caller promises.
- `ensures` is what the function promises. Here: the result is a place in `xs`,
  and nothing in `xs` is larger than the number there. A range such as
  `0..xs.len()` leaves out its end.
- `invariant` holds before the loop and after every step. It is how the proof
  gets through the loop: what is true for the first `i` numbers.

Prove it with the same command:

```sh
pel check largest.pel
```

```text
largest: proved, 48 bytes of machine code (1.6 s)
  largest(xs: &[u32]) -> usize
  For every call with valid slices and with:
      0 < xs.len()
  this holds:
    - it reads only xs and writes nothing
    - it always returns, and then:
        result < xs.len()
        forall j in 0..xs.len(): xs[j] <= xs[result]
  Not said: anything beyond these lines
```

Now the proof also says what the result means. It is only as good as the contract,
so read that first.

Turn `>` into `<` in the loop, and Pel says which line does not hold, and what
it knows there:

```text
largest: not proved
  line 7: cannot prove invariant (forall j in 0..(i + 1): xs[j] <= xs[i])
    known:
      ...
      xs[i] < xs[best]
```

A program beside this file can say `use largest;` and call the function. It then
knows what `ensures` promises, and has to keep what `requires` asks for.

## Handing it to somebody else

```sh
pel check sum.pel --out proof
pel verify proof sum.pel --program ./sum
```

The first command keeps the proof in a folder. The second is for the person who gets
your program. It checks the proof again, against the source or a contract that this
person chose, and looks for the proved code in the program. The few instructions
that start the program are not proved. The folder holds every step of the proof: about 90 to
180 MB for programs of this size.

Each check ends with a line like `run: no switches; compiler 1a2b3c4d; stored answers used for 1
searches and 22 proofs`. It is for reports of mistakes and for comparing times: which settings differ
from the usual ones, from which commit the compiler was built (`unknown` without git), and how much
Pel remembered from earlier checks.

A check stops at a place that needs too much memory and names it. The limit
for each process, with all its threads, is a quarter of the memory of the computer.
`PEL_MEMORY_GB=8 pel check sum.pel` sets another limit.

A long check says after 10, 30 and 60 seconds what it is doing, and then each minute. It
stops after an hour and says `not decided`: this is no judgement about the program.
`--seconds N` sets another limit, 0 none. With `--watch` there is none. A check uses every
core of the computer, also while it looks for a proof that does not exist;
`PEL_WORKERS=2` lets the search use two.

While it runs, a check keeps its proofs in a folder `pel-run-...` in the folder for temporary
files. The folder goes with the check. If the check was killed, the next start of `pel` removes it.

For a function without system calls, that person can keep a contract alone:

```sh
pel check largest.pel --write-contract largest.peli --out found
pel verify found largest.peli
```

The [contract file](reference.md#contract-files) says what a caller needs and nothing about
the code, so the same page accepts your next, faster version. With `--program FILE`,
`pel verify` also looks for the proved bytes. It tells you whether it could match them
to a named function and whether any bytes of that function remain outside the proof.

A contract can leave room for several implementations. To check what a
written Pel function does even where its contract is silent, follow the
[loop and function call examples](../core/README.md#checking-loops-against-the-source).
They use `--execution` to check the returned values and memory against
your local source.

In a program with `fn main()`, use
[`--exact-result`](programming.md#checking-the-result-of-the-body) to
check the return expressions of a small word function or the first
matching position in a search loop.
You can review these equations even if you wrote no postcondition.

You can also [prove a function compiled from C](c.md).

## Looking for gaps while you edit

For a quick answer about the body of a function, run

```sh
pel goals largest.pel largest --watch
```

Try changing `>` to `<` in the loop above. Look for the missing invariant
on line 7, the facts about `i` and `best` under `known`, and the hint to check
both branches of `xs[i] < xs[best]`. For a call, Pel can show both the
condition in the other file and the place that calls it.
You can also name a private function.

The search assumes the contracts of called functions and the lemmas you use.
Facts under `known` can depend on earlier obligations that are still open.
It checks no proof and makes no bundle. Even if it finds no gaps, run
`pel check largest.pel largest` to check the proof, including the helpers.

| Result | Meaning | Exit |
| --- | --- | --- |
| No gaps found | The quick search found no outstanding goal in this body. | 0 |
| Unproved | The search found no proof for this condition. A full check can still succeed. | 1 |
| Pending | The search reached a limit or left a goal for the full check. | 1 |
| Unavailable | The search could not produce a report for these inputs. | 2 |
| Timed out | The search ran out of time. Any early finding is provisional. | 124 |

Omit `--watch` for a single search. The default deadline is 10 seconds per
edit. `--seconds N` changes it and `--seconds 0` removes the deadline.
Each goal still has a fixed search budget. A pending line while the search
runs can change in the final report. With `--watch`, editing the file or an
import cancels the old search. Use `--json` for all outstanding goals and
the hashes of the source files, one report per line. Every report has
`"verified": false`, including those with `"status": "no_gaps_found"`.

While you watch, Pel keeps the compiler running and reuses unchanged
helpers and matching searches. The counts on standard error include
searches for hints. Changing a call, a declaration, or how expressions are
numbered can make Pel search again even when the goal looks the same.
Stopping the watcher discards its work. A later `pel check` still checks
the proof independently.

## When a proof does not work

1. Read the line and the list `known`. The missing fact is usually a condition
   that `requires` or `invariant` does not say yet.
2. Write `assert CONDITION;` before the line. Then you see which step fails.
3. If the line is in a private function or a lemma, work on that one alone: `pel check FILE NAME`.
   A caller knows about it only what its `ensures` says, so a proof can also fail because
   a helper promises too little. For a file that has only private functions,
   `pel check FILE` checks each one.
4. While you change a proof, keep `pel check FILE FUNCTION --watch` open in a second
   window. It checks again after every save. In a large project, add `--focus`
   to check just that function or lemma and the definitions it uses. You can keep
   working while an unrelated function has an unfinished body. Pel still needs
   to read the imports and find the end of each definition. It can reuse the index
   of unchanged imports and resolves names again on every edit. If the inputs
   differ when a check ends, Pel withholds the result and checks again. Restart the command
   after rebuilding the tools. Run `pel check FILE` to check the file's public functions.
5. `pel run FILE --checks` tests the same conditions while the program runs, and
   names the line that breaks. A wrong contract shows up fast this way.

Two things that a contract cannot say directly:

- **"There is a place with ..."** There is `forall` and no `exists`. Return the place and say what holds there:

  ```
  fn find_zero(s: &[u8]) -> (usize, bool)
      ensures result.1 == true ==> result.0 < s.len() && s[result.0] == 0,
          result.1 == false ==> forall i in 0..s.len(): s[i] != 0
  ```
- **`p == (q || r)`** Parentheses hold one comparison. Give the condition a name and compare that:

  ```
  spec fn either(a: usize, b: usize) -> bool { a == 0 || b == 0 }
  pub fn go(a: usize, b: usize) -> bool
      ensures result == either(a, b)
  ```

## Further

- [Tutorial](tutorial.md), half an hour, and its second half: [proving a table](table.md)
- [Pel for people who know Rust](rust.md), one page
- [Reference](reference.md): the language, the contracts, the system calls and the library
- [Calling Pel from C, Rust and other languages](library.md)
- [Larger programs](programs/README.md), from a JSON reader to a server for the Redis protocol
