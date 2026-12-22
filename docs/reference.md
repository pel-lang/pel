# Pel language reference

For a first program, follow the [tutorial](tutorial.md). The
[example index](../examples/README.md) groups projects by task.

## Entry point

Put a batch program in `main.pel`. The parameter names in this signature
also appear in the contract.

```pel
pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)
```

`input` holds the bytes read from standard input and must be shorter than
1 MiB. `out` is a separate 1 MiB buffer. Returning `r` selects the first `r`
bytes of `out` for standard output. The [execution model](executables.md)
describes the guarantees for each target.

## Commands

In the [source build](install.md#build-from-source), set
`target = "command"` in `pel.toml`. The Linux ARM64 entry point is
`pub fn main(out: &mut [u8], args: &[u8]) -> (r: usize)`.
Use `requires out.len() == 1048576, args.len() <= 1048576`.
There is no initial read from standard input.

`args` contains the argument strings in order, each including its final
zero byte. The examples skip `argv[0]` and start at argument 1. In a contract,
[`arg_at(args, i)` and `arg_len(args, i)`](../lib/args.peli) give the start
and length excluding the terminator. In executable code,
[`arg_next`](../lib/arg_next.pel) scans from a known start. Check its result
against `args.len()` before advancing past the terminator.

[Echoarg](../examples/echoarg/main.pel) writes the first user argument
and a newline. With no user argument it writes just the newline. Its
contract fixes the returned length `r` and the first `r` output bytes.
It also keeps the remaining workspace bytes unchanged.

The [file comparison command](../examples/filecmp/main.pel) checks for
two nonempty paths. It passes each path to [`fd_open`](../lib/fd_open.pel)
with the terminator, which counts toward the 4096-byte limit. See
[command results](executables.md#command-results) for the return encoding.

### Observing I/O

Declare observations after the postconditions. A command that only returns
a status can use `writes` with `ensures write.len() == 0`. These observations
cover calls made by the function and its callees. The entry code handles
any final output separately.

| Clause | Observation |
| --- | --- |
| `reads` | Bytes read from standard input (`read`) |
| `writes` and `writes stderr` | Bytes written to standard output (`write`) and standard error (`stderr`) |
| `opens file f as names` | Successful opens of `f`, including path bytes, flags, mode and directory descriptor |
| `reads file f as src` | Bytes returned by reads on `f` |
| `writes file g as dst` | Bytes accepted by writes on `g` |
| `stats file f as fid` | First 16 bytes returned by a successful [`fd_stat`](../lib/fd_stat.pel) |
| `truncates file g as cut` | Lengths passed to successful truncations |
| `closes file f as shuts` | Close attempts, with one element per failed close |

`src.count()` counts events. `src.len()` counts bytes. A successful
zero-byte [read](../lib/fd_read.pel) adds an event. A failed read adds
none. `a.before(b)` counts elements of `a` before the last event of `b`,
or zero if there was none. Both views must use the same event log.
Descriptors opened by the function have separate logs. A helper such as
[`fd_replace`](../examples/filecopy/fd_replace.pel) can compare events on
descriptors supplied by the caller.
[File comparison](../examples/filecmp/main.pel)
describes a final successful zero-byte read with `x.count() > 0` and
`x.before(x) == x.len()`. The observation omits the requested length.

For a single transfer, [`fd_read_once`](../lib/fd_read_once.pel) and
[`fd_write_once`](../lib/fd_write_once.pel) take a nonempty buffer of at
most 1 MiB. Both return the raw Linux result as a 64-bit `usize`.
A result at most `buf.len()` counts the bytes transferred, including
a possible short transfer. On failure the result is in the top 4095
values of `usize`. The proofs bound that range. The event log records
no transfer on failure and does not distinguish individual errors.
The read preserves every byte past the returned prefix.

Use [`fd_read`](../lib/fd_read.pel) or [`fd_write`](../lib/fd_write.pel)
when `buf.len() + 1` suffices as the error result. The
[write cursor](../lib/fd_flush.pel) advances only by
the number of bytes actually sent. For a pipe or socket whose peer
can disconnect, arrange for the caller to ignore `SIGPIPE` if the
program needs to handle the write error.

A local file name selects a descriptor and an opening ordinal. The log
for that selection ends at the first matching close. A missing ordinal
gives an empty log. Use the same name for related observations and
require a successful open when the session must exist. Two names can
select the same session unless the contract rules this out.

For a two-file comparison, require two distinct descriptors once the
second open succeeds. Give each session a name and count all successful
opens with `views opens as opened`. The equation
`opened.count() == na.count() + nb.count()` then rules out another
successful open outside the two named sessions. Apply the same check
to reads and close attempts if they matter to the contract.

[`views opens as names`](../lib/fd_open.pel) observes successful opens
across the whole function without allowing other descriptors.
[`opens any file as names`](../examples/bytecount/count_args.pel) also
allows opens on any descriptor. `shuts.count() == names.count()` matches
the number of close attempts to the number of successful opens in the
chosen views. `shuts.len() == 0` requires all those
[`fd_close`](../lib/fd_close.pel) calls to succeed.
Aggregate counts alone cannot identify which descriptor was closed.

`free r` and `free out[0..]` allow the result and workspace to vary within
the contract. All `ensures` clauses still apply on return.
`may not return` permits an unbounded I/O loop. Callers must allow that
possibility too.

### Checking intermediate transfers

An `ensures` clause applies when a call returns. Use `throughout` on
a function that `may not return` to constrain the bytes observed while
it runs. For example, the [relay](../examples/recordrelay/main.pel)
checks the replies to each peer separately.

```pel
    reads file 3 as first
    reads file 4 as second
    writes file 3 as x
    writes file 4 as y
    waits as waits_log
    throughout reply_prefix(first, x)
    throughout reply_prefix(second, y)
    may not return
```

The predicate must be a `spec fn` taking two `&[u8]` parameters and
returning `bool`. Each argument names a distinct read or write view on
a fixed descriptor. After each event in either view, the predicate
receives both byte sequences accumulated since entry. This includes
events in callees, successful zero-byte transfers and a short write
before the caller updates its cursor. No check is required before the
first matching event.

The guarantee covers finite prefixes, including in an unfinished call.
It gives no bound on progress. When a helper can perform several
matching transfers, give it a suitable prefix contract too. Its final
output alone may not establish the intermediate steps.

### Waiting for I/O

Use `waits as log` to observe Linux ARM64
[`ppoll`](https://man7.org/linux/man-pages/man2/poll.2.html) calls.
[`poll_once`](../lib/poll_once.pel) takes two disjoint mutable word
slices. The first holds one or more packed `pollfd` rows. The second
holds seconds and nanoseconds. `nonnull timeout` requires a nonzero
address for that slice. A null timeout would request an indefinite wait.
Pel checks this address condition at the call site.

Each call adds one event, including on error. The log has type
`&[u64]`. For `n` rows the event contains `6 + 2 * n` words, in order.

| Offset | Contents |
| --- | --- |
| 0, 1 | Raw return value and row count |
| 2, 3 | Requested seconds and nanoseconds |
| 4, 5 | Seconds and nanoseconds after the syscall |
| 6 through `5 + n` | Original rows |
| `6 + n` through `5 + 2 * n` | Returned rows |

[`poll_word(fd, op)`](../lib/poll_word.pel) packs a descriptor and
operation. Use 0 to disable a row, 1 for reading and 2 for writing.
[`poll_pair`](../lib/poll_pair.pel) takes two packed rows and a timeout.
It returns 0 for a timeout, 1 for the first row, 2 for the second, 3
for both, 4 for interruption and 5 for other errors. Any nonzero
`revents` selects a row, including hangup and error flags. For a
one-row call, [`poll_one`](../lib/poll_one.pel) decodes the raw result
and returned row. [`poll_fd`](../lib/poll_fd.pel) combines packing,
waiting and decoding. Check the result of the subsequent transfer too.
Readiness can change before the next syscall.

[`poll_cancel`](../lib/poll_cancel.pel) adds a third packed row to
`poll_pair`. A ready control row takes priority over the two data
rows and gives result 6, including on hangup. The other results use
the same encoding as `poll_pair`.

## Values and bindings

| Form | Meaning |
| --- | --- |
| `u8`, `u16`, `u32`, `u64` | Unsigned integers of the specified width |
| `i32` | A signed 32-bit integer |
| `i8`, `i16` | Narrow signed locals. Use `i32` at function boundaries. |
| `usize` | An unsigned machine word used for lengths and indices |
| `nat` | A natural number in a specification |
| `bool` | A truth value |
| `&[u8]`, `&mut [u8]` | A read-only or writable byte slice |
| `let n = input.len();` | Bind the number of elements in the slice |
| `let mut i: usize = 0;` | Bind a variable that can be reassigned |
| `out[i] = c;` | Write an element at a zero-based index |
| `return n;` | Return a value and establish the postconditions |

[Checked conversion](../examples/conversions/checked8.pel) bounds an `i32`
before assigning it to an `i8`. An explicit [`x as u8`](../examples/conversions/low8.pel)
cast selects the low eight bits. The ARM64 compiler in this release
cannot generate code for an `i64` local.

## Expressions

Operators below are grouped from highest to lowest precedence. Their
availability depends on the operand types and whether the expression is
executable or part of a specification.

| Operators | Use |
| --- | --- |
| `!`, unary `-` | Negation |
| `as` | Conversion |
| `*`, `/`, `%` | Multiplication, division, remainder |
| `+`, `-` | Addition, subtraction |
| `<<`, `>>` | Shifts |
| `&` | Bitwise AND |
| `^` | Bitwise XOR |
| `\|` | Bitwise OR |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | Comparison |
| `&&` | Logical AND |
| `\|\|` | Logical OR |
| `==>`, `<==>` | Implication and equivalence in specifications |

Write `48 <= c && c <= 57` for an inclusive interval. Comparisons cannot
be chained. Implication groups to the right.

In executable code, `usize` addition and subtraction wrap at 64 bits.
In an assertion or contract, addition on the corresponding natural
numbers has no upper bound. For example, the guard `x + 1 == 0` can
hold when `x` is the largest `usize`. In that branch, `assert x + 1 > x;`
still holds. To rule out overflow, require the sum to fit in a word.

## Functions and contracts

Write the contract between the function signature and the body. Each
`requires` clause states what the caller must establish. Each `ensures`
clause must hold at every return. Separate conditions with commas.
In `-> (r: usize)`, `r` names the result in the contract.

| Expression | Meaning |
| --- | --- |
| `r == input.len()` | The result length equals the input length. |
| `forall j in 0..r: out[j] == input[j]` | Each byte of the returned prefix matches the input. |
| `forall j in r..out.len(): out[j] == old(out)[j]` | The unused tail retains its value from function entry. |
| `a ==> b` | Whenever `a` holds, `b` must hold. |

Ranges exclude the upper endpoint. A `forall` over an empty range is true.
Specify the returned length and the contents of the output separately.
A length alone leaves the bytes unspecified.

In [mask](../examples/mask/main.pel), a `spec fn` names a predicate used in
the contract and the loop invariant.

```pel
spec fn digit(c: nat) -> bool {
    48 <= c && c <= 57
}
```

The contract uses two implications, one for digits and one for all other
bytes. The executable branch tests the byte directly.

A proof function can take a computed sequence wherever it expects a
shared slice of the same element type. In the [relay proof](../examples/recordrelay/result.peli),
`unfinished` takes a `&[u8]` as its first argument. The caller supplies
the `[u8]` returned by [`frame_initial`](../examples/recordio/initial.peli).

```pel
unfinished(frame_initial(), data, sent, tail);
```

The same rule applies to `[u64]` and `&[u64]`. A computed sequence
grants no access to memory. When calling a proof function from executable
code, pass a named slice or a range of one.

## Bounds and branches

A read of `input[i]` needs a proof that `i < input.len()`. In Pel 0.1.1,
`if input.len() > 0 && input[0] == 35` can leave the bounds check unproved
for empty input. Establish the bound in an outer branch.

```pel
if input.len() > 0 {
    if input[0] == 35 {
        out[0] = 35;
        return 1;
    }
}
```

The [full function](../examples/first/main.pel) returns zero for empty input
or a first byte other than `#`.

## Loops

Place `invariant` after the `while` condition and before the body. The
invariant must hold on entry and after each iteration, including one that
ends in `break;`. Use `invariant unless break` for a condition that need
only hold at entry and on iterations that continue. Use `invariant on break`
for a fact that holds when a `break;` leaves the loop. A return lowered to
a loop exit also has to establish that fact. Normal termination through
the loop condition gives no such guarantee. A `decreases` clause gives a
measure of progress. `break;` exits the innermost loop.

An assignment of a numeric literal to a local, such as `st = 1; break;`,
can contribute `st == 1` to the facts for that exit. Pel combines the
alternatives when it can retain a fact for every break. A later assignment
can invalidate a fact. Account separately for the loop condition becoming
false.

[Trim](../examples/trim/main.pel) first skips spaces and tabs, then copies
the remaining bytes. To establish that the unused tail is unchanged, the
copy loop needs to know that the scan preserved the whole output buffer.

```pel
while start < n
    invariant
        start <= n,
        forall j in 0..start: blank(input[j]),
        forall j in 0..out.len(): out[j] == old(out)[j],
    decreases n - start
{
    if input[start] == 32 || input[start] == 9 {
        start = start + 1;
    } else {
        break;
    }
}
```

Once copying begins, the invariant preserves only the tail starting at
`size`. Another clause describes the bytes already copied. Both loops use
the same `old(out)`, the buffer at function entry.

## Ownership and storage

| Form | Meaning |
| --- | --- |
| `own [u8]` | An owned byte buffer with a length and a capacity |
| `move b` | Transfer ownership. The old binding can no longer be used. |
| `&mut own b` | Lend the owner to a call that may update it. |
| `-> (c: own b)` | Return an owner tied to the storage passed as `b`. |
| `&mut arena [u8]` | Mutable access to a region supplied by the caller |

Index a buffer within `b.len()`. The remaining capacity is spare storage.
[Append](../examples/handoff/append8.pel) passes an owner to `append::<u8>`
and returns the new owner. [Push](../examples/vectors/push8.pel) moves an
owner out of a field, lends it to `vec_push::<u8>` and restores the field.
[Arena allocation](../examples/arenas/take.pel) handles success and failure
with `with … else`.

The [storage guide](storage.md) covers returned views, fallible ownership
transfers, cleanup and dynamic collections in the source build.

## Reusing proofs

A `.peli` file can hold a public contract or shared definitions. A caller
can use the contract of a `trust fn` as an assumption. Check `pel report`
to see which assumptions remain in the final build.

A `proof fn` establishes a lemma that other proofs can call. The
[list definitions](../examples/generic/lists.peli) use a type parameter `A`.
In the [proofs](../examples/generic/lists_lemmas.peli), `len_rev` uses
`len_append` to prove that reversal preserves length.

Inside a proof function, a call such as `measure(a.concat(b))` passes the
elements of `a` followed by those of `b`. Both slices must have the same
element type. You can also pass a range such as `a[lo..hi]`. These expressions
exist only in the proof and allocate no storage at runtime.

### Choosing proof inputs

A compiled public function can limit which shared definitions and lemmas
its body proof may use. List their names in a `using` clause.

```pel
pub fn frame_finished(s: &[u8]) -> (r: usize)
    requires frame_valid(s)
    ensures (r == 1) == frame_complete(s), r <= 1
    using (frame_valid, frame_complete)
{
    frame_valid(s);
    if s[0] == 0 {
        return 1;
    }
    return 0;
}
```

In [the relay](../examples/recordrelay/frame_finished.pel), the proof can
open `frame_valid` and `frame_complete`. It has no access to the body of
`frame_after`. Listing a lemma gives the proof its statement without
exposing the definitions used to prove it.

The list applies to shared `spec fn` and `proof fn` declarations in
`.peli` files. Types and the contracts of executable callees remain
available. Write `using ()` to keep every shared definition opaque and
import no shared lemmas. Omitting the clause leaves the shared proofs
and definitions available as usual. When several bodies are proved as
one after inlining, the combined proof may open only the inputs allowed
by every body.

Changing a hidden definition can leave the body proof reusable. Pel
still checks the providers and binds the proof to the current imports.
Changing a listed lemma's statement or an exposed definition requires
a new check, even when only a local assertion used it.

See [the relay scheduler](../examples/recordrelay/rounds.pel) for a
loop whose proof uses decoder laws across two independent streams.

## Building and diagnosing failures

Run these commands from the repository root with [Pel installed](install.md).

```sh
pel build examples/trim
printf ' \t Pel\n' | examples/trim/build/trim
pel report examples/trim
```

The output is `Pel` followed by a newline. The report lists targets,
theorems and assumptions. The [delivery guide](delivery.md) walks through
independent verification of the Linux binary for `hello`.

If a build fails, run `pel build examples/trim --json`. Look for the source
line and obligation in `failed_goals`. If the list is empty, read
`error.message`. A failure at loop entry can point to a fact lost in an
earlier loop.
