# The compiler and its proofs

This folder holds the Pel command, the direct machine-code producer, the automatic
prover and the receivers. [Programs with main](../docs/programming.md) use the
[typed compiler](../compiler/README.md) and can submit [linked functions](../docs/programming.md#checking-a-linked-function)
to the same proof machinery. See [Start here](../docs/start.md) for a whole-program
proof and [Programs](../docs/programs/README.md) for larger examples.

This page is about the proofs: how somebody who does not trust the author, the compiler or the source
checks that machine code keeps a contract.

- [What the recipient chooses](#what-the-recipient-chooses), [calling another function](#calling-another-function),
  [checking a definition](#checking-the-result-of-a-written-function),
  [borrowing a subrange](#borrowing-a-subrange)
- [Finding a delimiter](#finding-a-delimiter), [reading](#reading-binary-data) and
  [writing binary data](#writing-records), [block transfers](#block-transfers)
- [Repeated checks](#repeated-checks), [policies](#policies)
- [Checking a prefix](#checking-a-prefix), [deriving a scanner](#deriving-a-scanner),
  [folding a byte slice](#folding-a-byte-slice)
- [Trust boundary](#trust-boundary): what remains to be trusted

| Folder | Content |
| --- | --- |
| `src` | the compiler, in Rust |
| `proof` | theorems about the machine model that every proof uses |
| `system` | the contracts of the system calls |
| `lib`, `examples` | the library, and programs in Pel |
| `check` | the receiver in Go, and [proofs written by hand](check/README.md) |
| `tests`, `benchmarks` | |

`pel check` and `pel verify` cover the usual case. The commands on this page are the longer form with
all options. `--function` takes a private function too, to check it while you write it. With `--verbose` an
error also shows the step of the proof that failed. A [conditional link](check/README.md#choosing-an-implementation-at-run-time)
can select between two implementations while preserving the original contract.

```sh
sh core/build.sh
work=$(mktemp -d)
python3 -IB core/verify.py core/examples/find_from.pel --out "$work/search"
python3 -IB core/verify.py core/examples/find_from.pel --receive "$work/search" --python
```

The first command after setup compiles a [search](examples/find_from.pel),
constructs proofs and replays them with the Go checker. The second checks the source
in a fresh session and also runs the Python checker. Choose a new output
directory for each export. To check a different implementation, pass
`--image FILE` at either step. The file contains raw little-endian instructions.

For example, the verifier can follow AArch64 `ADDP` on two 128-bit vectors
with `.16b`, `.8h`, `.4s` or `.2d` lanes. It adds adjacent lanes of the first
input into the lower half and adjacent lanes of the second into the upper
half. Both inputs are read before the destination changes. Each sum wraps
at the lane width, so `addp v16.16b, v16.16b, v17.16b` maps the first two
bytes of `v16` to their sum modulo 256 in byte 0 and the last two bytes of
`v17` to their sum modulo 256 in byte 15. The 64-bit vector forms are
unsupported. See `test_vector_pairwise_add_writes_both_halves` in the
[verification tests](tests/verification.py) for a contract on every lane.

`fmov w8, s1` copies the low 32 bits of `v1` into `x8` and clears the upper
32 bits. A lane store such as `st1 {v3.d}[1], [x3], x2` writes the upper
eight bytes of `v3` at the original address in `x3`, then adds `x2` to
`x3`. Lane 0 selects the lower eight bytes. The verifier also accepts
the fixed increment `#8`. The proof producer currently requires a general
register for the address and a writable destination for the move.

## What the recipient chooses

Supply local source to reconstruct the [claim](../docs/reference.md#the-words-of-a-claim)
about the submitted bytes. For example, [take_named](tests/two_results.pel)
requires the returned size to fit in `out` and to be zero on error. A size
of zero on every successful read would also meet those conditions. To
[check the count](tests/read_claims.py), add
`io.got == old(io.got) + result.size` to `ensures`.

The [system call rules](../docs/reference.md#system-calls) check which
calls are allowed and the conditions on their arguments. The list alone
leaves the order and number of calls unspecified.

Where [contract files](../docs/reference.md#contract-files) apply, you can
supply a declaration alone. This [copy contract](examples/copy_bytes/interface.peli)
requires space for the source. It fixes the result, every byte copied
and every byte left over.

```sh
src=core/examples/copy_bytes
python3 -IB core/verify.py "$src.pel" --interface "$src/interface.peli" \
  --compact --out "$work/copy"
python3 -IB core/verify.py --interface "$src/interface.peli" \
  --receive "$work/copy" --python
```

The second command needs only a local declaration, the machine code and
the proof traces. Without local source, the recipient checks the contract
on the image. A weak contract can admit many implementations. Supply both
inputs to check both claims. Use `--image FILE` to require specific bytes.

The recipient builds the model and the selected contract locally. With
source it also reconstructs the reference and safety obligations. It ignores
the sender's source, scripts, model, manifest and receipts. A compact bundle
omits those files. Proof traces can still reveal implementation details.

## Checking the result of a written function

A bound such as `result <= 65536` permits both rounding up and rounding down.
To check which one the function implements, use its definition as an
additional condition. For example, save the following as `packets.pel`.

```pel
pub fn packets(items: usize, size: usize) -> usize
    requires items < 65536
    ensures result <= 65536
{
    if size == 0 || items == 0 { return 0; }
    let mut count = items / size;
    if items % size != 0 { count = count + 1; }
    return count;
}
```

```sh
pel define packets.pel packets
pel build --library packets.pel packets -o packets.o
pel check packets.pel packets --definition --object packets.o --out proof
pel verify proof packets.pel packets --definition --object packets.o --python
```

The first command prints a Pel declaration with a specification function
that follows the decisions in the body. For inputs meeting the preconditions,
the chosen path must be defined and its value must equal the machine result.
The original postconditions still apply. Short-circuit evaluation matters here.
When the size is zero the definition returns zero before the division.

Checking uses the instructions from ordinary compilation of the original body.
When given an object, Pel also requires that entire symbol to match. Use
`--write-contract packets.peli` to save the declaration. A recipient can
review that declaration or generate it from a local copy of the source.
Verification does not take a proposed definition from the bundle.
Add `--program app` to verify the named function in a linked executable.
The image must start at the symbol and cannot cross into the next one.
For a macOS executable, `program.bytes` counts the proved instructions and
`program.padding` reports any following alignment bytes outside the proof.
Pel recognizes short runs of NOPs. A run of zero words must end at the
next symbol in the same code section and occupy just the space needed to
align it to 16, 32 or 64 bytes within the section's declared alignment.
The entire object symbol must still match, as must the function size
declared by an ELF executable.

For ordinary bundles and portable packages, `pel verify BUNDLE FILE
--program app` without `--object` or `--definition` looks for one
occurrence of the image. If the named function exists, the image must
start there and fit inside that symbol. A longer function can have a
proved prefix. In JSON, `program.coverage` then says `prefix`,
`program.bytes` gives its proved length and `program.behind` counts the
unproved suffix before any reported alignment padding. The rest of the
program remains open.

For a macOS prefix, `program.placement` says `receiver` and the receipt's
`Linked` field identifies the executable. In a universal file the receipt
identifies its ARM64 part. In that case `program.at` counts from the start
of the entire file and `program.slice_at` from the start of the ARM64 part.

For an ELF prefix, `program.placement` says `local`. Pel compares the
prefix at the mapped symbol, while the receipt covers the image alone
because the readers require an exact ELF function size. A function
appearing in both ELF symbol tables must agree in section, address and
size.

If Pel cannot look up a name or the name is absent, it reports only
the byte occurrence with `program.coverage` set to `occurrence` and
`program.name` set to `null`. This makes no claim about a named entry.
For a compact bundle and a `.peli` declaration, use `--object` to require
the complete named function.

`pel define packets.pel --executable` prints a runnable model that returns
a flag and the result values. The model is for inspecting the interpretation. The
proof checks the submitted instructions against the selected declaration.
The reader relies on the local parser and the translation to that declaration
when starting from source. Two bodies with the same defined results can meet
the same declaration. No instruction order is prescribed.

A definition can also describe reads from borrowed slices. The
[command decoder](examples/command.pel) promises a result at most two.
Changing its last two cases to always return one would still meet that
bound. To check the decisions that distinguish the cases, run these commands
from the repository root.

```sh
pel define core/examples/command.pel
pel check core/examples/command.pel --definition --out command-proof
pel verify command-proof core/examples/command.pel --definition --python
```

In the decoder, `record.len() < 3` guards later reads of `record[2]`.
Each read must fit on every path that reaches it. A little-endian load
such as `data.read_u32_le(at)` needs four bytes starting at `at`.

A scalar result or argument can be `bool`, `u8`, `u16`, `u32`, `u64` or
`usize`. Inputs may also be slices of unsigned integers. Boolean predicates
keep their type through calls and branches. The executable model reports
a Boolean result as `bool` and an unsigned result as `usize`. It checks
that values fit at each narrowing assignment, argument and return.
For example, returning 256 from a function declared to return `u8`
makes that path undefined.

An entry can return two scalars or a record with up to two scalar fields.
For a pair, the declaration checks `result.0` and `result.1`. For a record
it names each field. The generated model reports them as `value` and
`value_1` in declaration order. A private helper can return more fields
within the model's result limit. Discarding a component at the call still
requires its computation to succeed. Record parameters can contain nested
records of these scalars.

A counted search can return the first matching index in a range or its
upper endpoint if no element matches. The definition checks the match
and rules out earlier matches. A read such as `let byte = s[i];` before
the test must fit at every index visited, including the matching index.
A read inside `i >= s.len() || s[i] == 7` runs only when `i < s.len()`.
Pel also checks any invariant the author supplied. This form needs scalar
or slice arguments and a single `usize` or `u64` result. See
[find](lib/bytes.pel).

A definition can use assignments, checked arithmetic,
branches, early returns, element access and little-endian reads from bytes.
Shared suffixes of branches become specification functions. For each call
to an earlier helper, the definition checks the preconditions on the
arguments supplied at that call.
For example, in `d == 0 || quotient(x, d) < limit`, a requirement `d != 0`
on `quotient` applies only when the comparison runs. The model follows the
written order of the conditions and checks each read it evaluates.

A helper's `requires` uses [contract arithmetic](../docs/reference.md#specification-functions).
For example, `x + 1 > x` holds even at the largest word. Executing
`return x + 1;` in the same helper still needs room for the addition.
The generated specification keeps the natural expressions. To generate
an executable model, Pel must bound the intermediate natural values in
a helper precondition to 128 bits, with word-sized operands for division
and remainder. It declines a definition when these bounds cannot be
established or the helper precondition contains a quantifier. These
bounds are computed from types and expressions before using any assumptions.

Helpers can borrow whole slices for reading or writing. A writable argument
must be distinct from every other slice in the same call. For example,
after `put(dst, i, value)`, a call to `get(dst, j)` sees the updated cell
when `i == j`. The definition follows the helper body through each return,
including calls whose results the caller discards. Each helper must also
establish its own result and the final contents of its writable slices.
Slice windows and calls whose paths exceed the definition limits remain open.

The declaration keeps the entry's contracts, constants and specification
functions. The source check also proves the helper contracts, assertions
and lemmas used in the body. A change confined to a proof can leave the
declaration unchanged. Run `pel check` with `--definition` again to check
the changed proof.

For each writable slice the definition also specifies every element on
return. A write that changes the right element but damages its neighbour
fails this check. The executable model takes a query index and reports
the final element of each writable slice at that index. Only in-bounds
queries matter. A loop, an unsupported memory operation or a system call
can leave the definition open. You can still build and run the program.

### Checking loops against the source

Save the following function as `count.pel`.

```pel
fn count(s: &[u8]) -> usize {
    let mut n = 0;
    for i in 0..s.len() {
        n = n.wrapping_add(s[i]);
    }
    return n;
}
```

```sh
pel build --library count.pel count -o count.o
pel check count.pel count --execution --object count.o --out sum
pel verify sum count.pel count --execution --object count.o --python
```

The result must be the sum of the bytes modulo 2⁶⁴. The body supplies that
requirement. No separate formula for partial sums is needed.

With `--execution`, the local front end translates a typed body into rules
for reaching each point in the function. One rule starts the execution.
Each further rule requires a reachable state, defined operations and the
corresponding branch condition. A return records the answer and final
memory. The proof must show that the machine code reaches a result allowed
by those rules on every admitted input. The written contract still applies.
A proof can still need invariants, for example to bound an index or show
that a loop ends.

Pel can infer fixed strides and bounds that depend on a loop's state.
In [uncrlf.pel](examples/uncrlf.pel), `out` never exceeds the read index
`i`. When a carriage return is pending, `out < i` leaves room to emit
an extra byte. The proof checks both facts at entry and on each path
back to the loop header. No invariant is needed in the source.

The bundle includes the selected source, the rules in `sum/reference.thy`,
the code and the new proof steps. Verification derives the rules again
from your source and uses the local machine model. This relies on the local
parser, type checker and translation to the execution rules. The derivation
of the rules from source text is outside the machine proof. The rules
observe the returned words and final memory. They require each evaluated
operation to be defined, even when its result is unused. Proof annotations
such as assertions do not execute. They can help prove a step but cannot
remove its conditions. The rules make no claim about timing or the trace
of intermediate memory accesses.

Sparse tests such as `if x == 15 { return 2; }` followed by more
constant comparisons can compile to a balanced tree or a chain of
conditional selects. The proof follows the original tests in source
order, including tests dropped because their result equals the default.
Reordering two disjoint cases can leave the image unchanged and still
require a new proof.

For some loops that fill a run of 64-bit words, the machine stores
pairs while a full group fits and finishes with individual stores.
The proof checks each group against repeated steps of the written
loop. It must establish the values across the whole interval and
preserve the bytes before and after it.

Use `--program FILE` to check the function's placement. The rest of the
executable stays open. This mode handles scalar and slice arguments and
results of one to eight register words. It can also bind read-only
tables stored in the function image. System effects,
recursive calls and some optimized control flows
remain open. If the proof fails, you can still build and run the code.

If a check suggests a longer proof search, add `--without haste` to
`pel check`. For example, the multiplication used to locate a record
in [`find_note`](examples/record_slots.pel) can need more search.

```sh
src=core/examples/record_slots.pel
pel check "$src" find_note --execution --without haste --out lookup
pel verify lookup "$src" find_note --execution --python
```

The extra search keeps the same code and proof obligations, including
when `--entry` selects a function in a program. With `--execution`,
`--events` or `--process`, `haste` is the only supported value of
`--without`. Verification uses the same inputs as usual.

#### Passing more than eight argument words

In [`put_log`](examples/rewrite.pel), a mutable slice takes two words
and the seven fields of `Log` take seven more. The last field,
`generation`, arrives on the stack. This check follows it through the
store at byte offset 176.

```sh
src=core/examples/rewrite.pel
pel build --library "$src" put_log -o log.o
pel check "$src" put_log --execution --object log.o --out record
pel verify record "$src" put_log --execution --object log.o --python
```

A public entry accepts up to 20 argument words. The first eight arrive in
registers. Additional words occupy consecutive eight-byte slots starting
at the incoming stack pointer. This path requires full-width scalar
arguments. The local translator derives the word order from the selected
source. The proof checks the actual instructions that load those words
from entry memory.

The external caller must supply a 16-byte-aligned stack pointer and
readable argument bytes within the address space. The `--execution` proof
also requires each writable slice to be separate from those bytes, even
when calling through the generated C header. This condition
covers exactly the incoming slots. Read-only slices can overlap those
slots. The rules for overlap between slices stay the same. A declared
scratch frame lies below the stack pointer.
The proof preserves the incoming argument bytes and the stack pointer
on return. It does not establish that an external caller meets these
conditions.

A private call uses Pel's internal register layout. The proof checks the
argument values at each such call, including the words carried in vector
registers. An inlined call uses the same source argument rule.

#### What a call means

[`packed_erase`](lib/packed.pel) checks the range to erase before it
calls `packed_move`. On the successful path, the returned length alone
would tell you very little about the bytes that survived the move.

```sh
src=core/lib/packed.pel
pel build --library "$src" packed_erase -o erase.o
pel check "$src" packed_erase --execution --object erase.o --out erase
pel verify erase "$src" packed_erase --execution --object erase.o --python
```

Each reached call must meet the helper's preconditions. The helper
starts with the actual arguments and memory at that point. Its
execution must produce the returned words and the memory the caller
sees next, and its postconditions must hold. This covers the calls
made by `packed_erase` under its own entry conditions. Other uses of
`packed_move` need their own proofs.

These rules also apply when the compiler inlines a call. For example,
the two inlined comparisons in [`first_window`](examples/tcp.pel) still
have separate source rules. A loop can use the expanded body of a
helper that the enclosing function also calls directly. Both kinds of
call have to prove the same helper relation. The compiler can prove
some straight-line and branching expansions. In
[`insert_note`](examples/record_slots.pel), several tests can end a
ticket check early. Each path to that shared return must justify the
same result before the caller can use it. More complex expansions can
require a proof the compiler cannot produce yet.

When a helper returns a borrowed slice, check a caller that uses it.
For example, `pel check core/examples/read_note.pel read_note --execution`
checks how `note_fields` splits a record into a key and a value. The
proof checks the start and end of each slice in elements of its declared
input. The caller uses those offsets in the range it passed to the
helper. Two returned ranges of the same input must be disjoint if either
allows writes. A helper that returns a slice cannot serve as the public
entry.

#### Checking several functions

Check several functions from the same source in one command, then replay
their proofs with both readers.

```sh
pel check core/lib/packed.pel packed_next packed_count --execution --out packed
pel verify packed core/lib/packed.pel packed_next packed_count --execution --python --json
```

Each function has its own bundle under `packed/symbols/NAME`. You can
verify one by passing that directory and its function name. In a group,
the Python reader keeps the five checked proofs of the local machine model.
It checks their digests on every reuse and discards the saved model if
a replay fails. It checks each function's execution rules, proof steps
and machine image separately. The receipt's `PythonModelHits` counts how
many of the five model proofs the Python reader reused for that function.

The same reuse applies to one function with `pel check --watch --python`
and `--execution`, `--events` or `--process`. Each edit still checks the
selected source, including imported functions, and the requested bytes.
The watcher takes a snapshot of the model theories, builds the proof
from those bytes and checks the files again before reporting success.
A changed model starts a fresh session. If the compiler, prover or
either reader changes, restore the original tool or restart the command.

#### Checking a function with a stack frame

The checksum in [dump.pel](examples/dump.pel) uses a 16-word lookup
table. To infer its [stack bound](../docs/reference.md#stack-frames),
run these commands from the repository root.

```sh
pel build --library core/examples/dump.pel dump_check --infer-stack -o dump.o
pel check core/examples/dump.pel dump_check --execution --infer-stack --object dump.o --out checksum
pel verify checksum core/examples/dump.pel dump_check --execution --infer-stack --stack-bytes 128 --object dump.o --python
```

Both readers use your local source. Neither needs the `.stack.pel` file
written by the library build. Each preserves an existing bound and leaves
a function that needs no frame unchanged. The optional `--stack-bytes N`
requires exactly N bytes for each selected function. A larger or smaller
bound fails that check.

Here the caller must supply 128 readable and writable bytes immediately
below a 16-byte aligned stack pointer, separate from every argument
slice. The function may change those bytes and must restore the stack
pointer. With `--json`, the receipt records `SelectedInput` for the original
selection, `Input` for the checked input, and `StackBytes` and
`StackOrigin` for the bound.

In `reference.thy`, `local_exit` places each array inside that space,
separate from the other arrays and the argument slices. Initial local
bytes are arbitrary. The local front end checks for a covering store
before a read, even when the value is discarded. For loops like the
checksum it adds conditions to the execution rules that track the
initialized prefix in bytes. Each extension needs a store without a gap.
Reading the last word requires the full 128 bytes. Filling only 15 words
fails the proof. Some safe patterns, including scattered writes across
loop iterations, may also be refused.

When a helper such as `dump_check` owns the array, you can use
`--execution --infer-stack` on its caller. Each reached call must prove
the helper's execution from the supplied arguments and memory. The
caller's next step uses all returned words and keeps every write to a
caller buffer, even when the caller discards the result. The source rules
hide only the helper's private bytes. The machine may leave those bytes
changed inside the checked stack bound.

A helper can pass a whole local array to another function for output.
This currently requires that neither function reads the array and that
the receiving function never passes it on. The call may return early or
write just part of the array. It gives the caller no guarantee that the
array has been initialized.

#### Checking system calls in order

In [relay.pel](tests/relay.pel), `run` calls `relay` to read once. On a
read error, `relay` skips the write. Otherwise it asks to write exactly
the prefix the read supplied. It returns the count and error from the
write. The caller returns 1 on either error and 0 on success, including
a successful short write.

```sh
pel build core/tests/relay.pel run --library -o run.o
pel check core/tests/relay.pel run --events --object run.o --out transfer
pel verify transfer core/tests/relay.pel run --events --object run.o --python
```

`--events` checks the order of calls, their system numbers and arguments,
each reply including memory, and the returned words and final memory.
The proof includes the source and machine code of private helpers. Even
when the caller discards a count or always returns zero, changing a call
can invalidate the proof. The recipient derives the rules again from
local source.

To check just `relay` at a named location in an executable, use

```sh
pel build core/tests/relay.pel run --isolate relay -o forward
pel check core/tests/relay.pel relay --events --entry run --program forward --out helper
pel verify helper core/tests/relay.pel relay --events --entry run --program forward --python
```

The [event rules](author/events.md) require at least one possible reply
and cover every reply allowed by the system declarations and target ABI.
The operating system's behavior remains an assumption. Both examples
leave the launcher and its use of the result open. This mode supports
ranked loops with register arguments and retained calls, without private
arrays, a stack frame or explicit ghost state.

[head_bytes.pel](examples/head_bytes.pel) uses nested loops to handle short reads
and writes. A loop must make progress for every permitted reply that leads
back to its header. See [proving a loop of partial transfers](author/events.md#proving-a-loop-of-partial-transfers)
for the commands and the zero-byte case.

#### From program entry to the exit request

The same example can run as a Linux ARM64 command. It copies the first
4,096 bytes of standard input or stops at end of file, whichever comes
first. It returns 1 on a read or write error, including a zero-length
reply to a nonempty write.

```sh
src=core/examples/head_bytes.pel
pel build "$src" run --system linux --room room=4096 -o head_bytes
pel check "$src" run --process --program head_bytes --out proof
pel verify proof "$src" run --process --program head_bytes --python
```

The executable starts with one zeroed byte slice. Both readers check
the [loader assumptions and entry code](author/events.md#linux-program-entry)
against the supplied file. The proof follows the calls through both
loops to the Linux `exit_group` request with the result of `run`.
Building and checking work on a different host. Running the file needs
Linux ARM64.

For an entry taking `args: &[u8]` followed by up to three writable
byte rooms, build with [`--system linux --fixed-start`](author/events.md#reading-the-initial-command-line).
The process proof covers the decoder from the initial stack through the
last argument's NUL and assumes readable consecutive argument strings.

#### Checking a stream

[uncrlf.pel](examples/uncrlf.pel) turns CRLF into LF, including pairs
split across reads. It can run as long as input arrives.

```sh
src=core/examples/uncrlf.pel
pel build "$src" uncrlf --system linux --room room=65536 -o uncrlf
pel check "$src" uncrlf --process --prefixes --program uncrlf --out stream
pel verify stream "$src" uncrlf --process --prefixes --program uncrlf --python
```

The [prefix proof](author/events.md#streams-with-no-fixed-end) covers the
entry and every finite sequence of calls. After each allowed reply
the code must reach the next source request or return. It leaves
termination open. The proof checks the machine code against the written
algorithm. A separate specification would be needed to establish the
line-ending conversion itself.

### Trying the definition on an input

Try an input before the proof is ready. These commands interpret the
guarded definition in memory. They never call the function's machine code.

```sh
pel define packets.pel packets --example items=7 size=3
pel define packets.pel packets --example items=65536 size=3
pel define packets.pel packets --sample 32
pel define core/examples/column_run.pel rows_of --example 'c=[0;408]' 'plan=[2]' first=0
```

The first call returns 3. The second is outside `requires`. The last call
satisfies the entry requirement on `c`, then tries to read element 2 of a
one-element plan. The report gives the source line and the failed check.

Supply each scalar field of a record by its source name. For example,
this checks a pool handle against a descriptor and returns `true`.

```sh
pel define core/lib/byte_pool.pel block_live --example \
  'm=[0,0,0,0,7,15,0,0,0,0,0,0,0,0,31]' b.pool=7 b.slot=10 b.stamp=31
```

Supply every parameter by name. Write `true` or `false` for a Boolean and
an unsigned decimal number in range for an integer. For a slice, write a
list such as `[1,2]` or a repetition such as `[0;408]`. Quote slices in the shell.
With no arguments after `--example`, Pel uses the function's
[`example` clause](../docs/reference.md#an-example-for-requires), filling
unspecified inputs with zero. The report lists up to eight changed cells.

`--sample N` tries up to N distinct inputs in a fixed order, stopping at
the first undefined path under the entry requirements. Choose 1 through
256. This search uses simple lower bounds, short slices and boundary
values. A successful example says nothing about other inputs.
Neither mode checks postconditions or issues a proof.

A quantified entry requirement, an unsupported expression or an
evaluation limit can make the result inconclusive. Contract numbers
are evaluated up to 128 bits. Input text is limited to 65,536 bytes.
Repeated read-only slices use constant space. Inspecting the final
contents of a writable slice supports up to 4,096 cells. Input trials
share a budget of 262,144 evaluation steps per request. The interpreter
supports 64 nested helper calls.

### Reviewing missing input bounds

When an ordinary definition leaves a read or arithmetic operation open, ask
Pel for extra `requires` clauses. The command leaves the files unchanged.

```sh
pel define core/examples/walk.pel walk_base --suggest-requires
```

Here Pel suggests two conditions. Every input needs `p + 24 <= m.len()` for
the four-byte read at `p + 20`. Only one branch reads `t[27]`, so the other
condition is `m.read_u32_le(p + 20) == 8 ==> 28 <= t.len()`. The command
also shows a concrete input satisfying the revised requirements.

Review which inputs the caller should be allowed to pass. A suggestion
can restrict earlier helpers and therefore affect their other callers.
Pel keeps existing conditions and examples. It can propose an `example`
clause if the checker needs help finding an input. A loop, an unexpressible
value or the bounded search can prevent a suggestion. These bounds can be
stronger than necessary and can still leave proof obligations open.

Pel compares the ordinary function bytes compiled before and after the
suggested edits. A stronger contract can change the code. If the bytes
change or Pel cannot compare them, build the edited function before
checking it. Recheck any edits you accept with
`pel check FILE NAME --definition --object FILE.o` and the corresponding
object. The suggestion itself provides no proof.

Add `--json` for editor use. Verify the SHA-256 of each original file against
its `sha256` field. Each edit gives the file, function, one-based line,
zero-based `byte_offset` and exact text to `insert`. Apply the edits in the
order shown, highest offset first per file. Pel reselects the edited function
in memory to check these offsets. `selected_sha256` and `revised_sha256`
identify the selected source before and after all edits. The `ordinary`
field gives the hashes of the two compiled function images. Its `same`
flag is `null` if a build failed. See `errors` for details.

### A private function in a running program

Select a concrete function by name in the file that defines it. This
also works when the file imports other modules or exports no functions.
For example, from the repository root, build the disk server with a
separate entry for the function that sizes the connection table.

```sh
src=core/lib/tcp_service.pel
pel build core/examples/disk_server.pel disk_server --isolate tcp_cells -o server
pel build --library "$src" tcp_cells -o cells.o
pel check "$src" tcp_cells --definition --object cells.o --out cells
pel verify cells "$src" tcp_cells --definition --object cells.o --program server --python
```

The object exposes a C entry. Other Pel modules still see the original
module interface. The last command checks the function under its entry
conditions at the named location in the executable. The caller must
establish those conditions. See [the transfer rule](author/transfer.md)
for checks on the call instruction and adapter.

To check several functions in the same executable, give the entry point
and the names used by the program. This also selects functions from imports.

```sh
src=core/examples/disk_server.pel
pel build "$src" disk_server --isolate tcp_cells --isolate scan_kind --isolate collection_kind -o server
pel check "$src" tcp_cells scan_kind collection_kind --entry disk_server --definition --program server --out proofs
pel verify proofs "$src" tcp_cells scan_kind collection_kind --entry disk_server --definition --program server --python
```

The last command derives each definition from your local source and
checks its proof against the named bytes in `server`. The rest of the
program stays open. The proof directory is published only if all the
requested functions pass.

To rebuild and check in one terminal, add `--watch --prove` to the
build command. Pel writes the executable before reporting results for
its isolated helpers. [Build and proof events](../docs/reference.md#build-and-check-while-editing)
can also be read as JSON.

For a separate checker, use `--watch --json` in place of `--out proofs`. The
checker reads changes to the source, its imports and the executable.
A changed definition or a changed instruction needs a new proof. A
function that moved can reuse its proof after the new placement is
checked. An older executable can still pass for unchanged functions.

## Calling another function

A caller uses a function's contract even when its implementation changes.
[Key equality](examples/equal/main.pel) calls `common`, uses the returned
prefix length and specifies the result directly.

```pel
fn equal(a: &[u8], b: &[u8]) -> bool
    ensures result == (a == b)
{
    if a.len() != b.len() {
        return false;
    }
    let n = common(a, b);
    return n == a.len();
}
```

The contract compares lengths and contents. A bound on the prefix length
alone would allow `common` to return zero for every input. The
[declaration](examples/common/interface.peli) also requires matching bytes
throughout the prefix and a mismatch if both slices continue.

### Building with a replaceable helper

`pel compose` accepts a standalone Pel caller, the declaration it imports
and a helper implementation. The [record reader](examples/read_value/main.pel)
checks the lengths in a header before it calls
[copy_bytes](examples/copy_bytes.pel). Its contract specifies both the
bytes it copies and the suffix it leaves untouched.

```sh
work=$(mktemp -d)
ex=core/examples
pel compose "$ex/read_value/main.pel" \
  --callee "$ex/copy_bytes/interface.peli" "$ex/copy_bytes.pel" -o "$work/read"
pel verify "$work/read/package" "$ex/read_value/interface.peli" --caller \
  --object "$work/read/component.o" --python
```

The first command checks the composition and writes a linkable AArch64
object, the proposed outer declaration in `contract.peli` and the complete
submission in `package`. The second command uses an independently chosen
declaration and checks the whole symbol. Add `--program FILE` to check
its placement in a linked executable. The claim covers this function
under the supplied declaration. The rest of the program remains open.

The caller branches to the helper, whose instructions immediately follow
the caller in the same symbol. The caller proof works for any implementation
of the selected declaration. After editing the helper, repeat the first
command with `--reuse "$work/read"` and a new output directory.
Keep the previous `caller` and `package` directories together. Reuse
requires byte-identical caller sources and helper declaration.
Pel regenerates the caller instructions and compares them with the
earlier build. It checks the saved proof files against their recorded
hashes, reuses the caller proofs and proves the new helper. It then
specializes those proofs to the new bytes and rechecks the submission.
Relink the object when changing the helper.

To reuse an existing helper with new callers, pass its separate submission
directory in place of its source. The recipient of that submission can
check it under the helper convention.

```sh
pel verify "$work/read/callee" "$ex/copy_bytes/interface.peli" --callee
pel compose "$ex/copy_if_fits/main.pel" "$ex/copy_value/main.pel" \
  --callee "$ex/copy_bytes/interface.peli" "$work/read/callee" -o "$work/value-call"
pel verify "$work/value-call/package" "$ex/copy_value/interface.peli" --caller
```

`--callee` requires preservation from register x16 and `--caller` from x18.
The readers also reject an instruction that moves the stack pointer or
uses x18. See the [submission format](check/README.md#replacing-a-callee)
for the independent tools. This workflow supports up to eight callers,
ordered from inner to outer, with one imported function per layer.
The [line scanner](examples/next_line/main.pel) uses the helper's result
before returning.

```sh
pel compose "$ex/next_line/main.pel" \
  --callee "$ex/find_from/interface.peli" "$ex/find_from.pel" -o "$work/line"
pel verify "$work/line/package" "$ex/next_line/interface.peli" --caller --python
```

To call the result from a [Pel program](../docs/programming.md), import
the module named by the stem of the declaration, here `interface`. The
program needs only the bound on the return value to select a prefix of
the input. Use that bound for linking and check the full line-scanning
contract against the linked function.

```sh
cat > "$work/interface.peli" <<'PEL'
fn next_line(input: &[u8], start: usize) -> usize
    ensures result <= input.len();
PEL
cat > "$work/main.pel" <<'PEL'
use io: read_all, write_all;
use interface: next_line;

fn main() -> error with io {
    let data = read_all(0)?;
    let n = next_line(data, 0);
    write_all(1, data[..n])?;
    return 0;
}
PEL
pel build "$work/main.pel" --link "$work/interface.peli" "$work/line/component.o" \
  -o "$work/first-line"
pel verify "$work/line/package" "$ex/next_line/interface.peli" --caller \
  --object "$work/line/component.o" --program "$work/first-line" --python
printf 'first\nsecond\n' | "$work/first-line"
```

With `--json`, inspect `accepted` and `receipt` for the selected function.
A composition also reports `caller_proofs_reused`, `callee_provided` and
`callee_image`. A linked check reports `program_status` as `open`.

### Checking each layer separately

[copy_if_fits](examples/copy_if_fits/main.pel) checks that the destination
is large enough before calling `copy_bytes`. A second caller,
[copy_value](examples/copy_value/main.pel), limits values to 255 bytes.
Both checks happen before the first write. On failure the entire destination
stays unchanged. On success the suffix beyond the copied bytes stays unchanged.

```sh
ex=core/examples
python3 -IB core/verify.py "$ex/copy_bytes.pel" \
  --interface "$ex/copy_bytes/interface.peli" \
  --caller "$ex/copy_if_fits/main.pel" --caller "$ex/copy_value/main.pel" \
  --compact --out "$work/value"
python3 -IB core/verify.py --interface "$ex/copy_bytes/interface.peli" \
  --caller "$ex/copy_if_fits/interface.peli" --caller "$ex/copy_value/interface.peli" \
  --receive "$work/value" --python
```

List callers from the innermost to the outermost. Each caller proof depends
on two declarations and the machine model. It applies to every image that
satisfies the imported contract. The linker instantiates that proof with
the chosen image and checks the concatenated instructions at each step.
Replacing the inner function under the same contract reuses the caller
proof and requires a new check of the linked image.

The optional source and build-time `--image` select the innermost function.
On receipt `--image` selects the complete image. The outer declarations
specify the observable result and memory effects of the linked function.
A source claim for the innermost function applies only to its own bytes.
Both checkers verify the closed statements and the final image. Use
`--linked` to compare the image with the executable symbol as well.

### Limits of separate proofs

Each caller can import one function. A function with a call can branch
and return early. A read-only loop can return a call directly on a match
or after the last iteration. Calls precede writes. Arguments can be
expressions, constants or slices. The caller must
establish each precondition on the values it passes, including the
bounds of a borrowed window and the range of a `u8` argument. A
read-only caller can pass shared slices more than once or in any order.
A caller with writable memory keeps each slice in its original argument
slots and can narrow it for a tail call.

A separate caller can pass a borrowed struct by name, select a nested
field or build a literal. Declare its types in the caller too. For example,
given `struct Pair { src: &[u8], dst: &mut [u8] }` and an imported
`copy(p: Pair)`, a caller with `q: Pair` can write `copy(q)`,
`copy(Pair { dst: q.dst, src: q.src })` or `copy(q.src, q.dst)`.
The grouped forms must match the imported declaration in field paths,
declaration order, element types and permissions. The same rules for
forwarding slices apply to each field.

A call bound with `let` can keep one argument word live across the call.
The function it reaches must be read-only and must not bind a call
itself. It can return a call directly, as `operand` does. [next_line](examples/next_line/main.pel)
passes a newline to [find_from](examples/find_from.pel) and adjusts the
result. [field_end](examples/field_end/main.pel) searches within one line
and returns an offset in the original input. [token_is](examples/token_is/main.pel)
compares a field with a key through two calls.

Chains allow up to eight callers. The receiver
checks that leaf functions preserve registers from x16 up. A caller that
only returns calls to such functions keeps the same guarantee inside a
chain. A composed entry may use x16 and x17 as scratch registers and must preserve x18
and above, including the link register and stack pointer. Any function
may change the vector registers v0 to v7 and v16 to v31, as the platform
calling convention allows. It must preserve v8 to v15.

## Checking a retained call in the executable

Use a trailing `+` on a retained function name to label the span from
its entry to the end of the last helper reached by a direct call. This
adds symbol information and leaves the program payload unchanged.
For example, `scan_position` calls `clear_scan` across another function.

```sh
src=core/examples/disk_server.pel
pel build "$src" disk_server --locate scan_position+ --locate clear_scan -o server
pel check "$src" scan_position --execution --entry disk_server --program server --out scan
pel verify scan "$src" scan_position --execution --entry disk_server --program server --python
pel check "$src" clear_scan --execution --entry disk_server --program server
```

The proof starts at the selected entry with the source arguments and
memory conditions. It uses each linked branch displacement to establish
the call target. Helpers can appear in a different order and other code
can lie between them. All intervening bytes belong to the image checked
on replay. The proof covers execution from the selected entry. It gives
no guarantee for other entry points, including a direct entry into an
intervening function, or for the surrounding program.

The second check starts at `clear_scan` in the same executable. Extended
labels can include other labeled entries and share a helper. If two
spans cross, use a trailing `+` on both names. A receipt with
`Layout` set to true uses a [proof for all fillings](check/README.md#code-between-functions)
of the same gaps. Both readers check the size of each gap and the exact
instructions of the caller and its helpers, including call offsets.
The receipt still names one concrete image and one executable. A saved
bundle keeps its original image. To submit a replacement span explicitly,
pass `--image FILE` to `pel verify` with the rebuilt program.

For a retained function, the compiler can allocate registers differently
than it would for a standalone object. If the standalone instructions
do not match, `pel check` tries the register allocation the compiler
uses for private helpers. The proof must still establish the same source
behavior from the ordinary argument registers. It covers the actual
instructions and the targets of all forward direct calls. This also
works for a shorter leaf function.

For example, check the argument parser as compiled inside the JSON tool.

```sh
src=core/examples/json_lines.pel
pel build "$src" json_lines --locate argument+ -o lines
pel check "$src" argument --execution --entry json_lines --program lines --out parser
pel verify parser "$src" argument --execution --entry json_lines --program lines --python
```

This extra placement attempt requires arguments that fit in the ordinary
argument registers. It cannot supply entry instructions to narrow scalar
values or load extra words from the stack. It also leaves helpers that
need extra stack space or separate constant tables open. With
`--object`, the ordinary object must still match.

### Checking all labeled helpers

Use `--locate-all` to keep the ordinary code and label eligible retained
helpers. Each span includes the code through the last helper it calls,
including any compiler-generated workers. A single check can then try
every labeled pure function in the source.

Labels use ASCII letters, digits and underscores, start with a letter
or underscore and have at most 255 characters. Automatic labeling skips
other names, including internal worker names. Linux reserves `_start`.
macOS reserves `main` and `_mh_execute_header`, plus `pthread_create`
and `pthread_join` when the program takes a thread room. Explicit
`--locate` requests for unsupported or reserved names fail. Helpers named
`spawn` or `finish` can be labeled even in threaded programs.

```sh
src=core/examples/json_lines.pel
pel build "$src" json_lines --locate-all -o lines
pel check "$src" --retained json_lines --program lines --out proofs --json
pel verify proofs "$src" --retained json_lines --program lines --python
```

The command returns a nonzero status if any selected function is open or
there are no eligible labels. A partially successful check still saves the
proved functions in `proofs/symbols`. Each bundle can be checked on its own.

```sh
pel verify proofs/symbols/escape "$src" escape --execution --entry json_lines --program lines
pel check "$src" --retained json_lines --program lines --watch --json
```

The JSON result names the selected functions and their source locations.
`unselected` lists the other declarations, including the entry, inlined
functions and functions with effects. Only the claims with a receipt
are checked. A helper may use a different calling convention in this
program and fail its separate entry check. The entry and the program
as a whole remain open even when all selected checks pass.
On Linux, [combine `--fixed-start` with `--locate-all`](author/events.md#checking-the-entry-and-helpers-in-one-file)
to label a command-line executable whose entry you can check separately
with `--process`.

To rebuild and check in one session, run

```sh
pel build "$src" json_lines --watch --prove --json -o lines
```

The build labels the retained helpers automatically. Use `--locate` to
narrow the selection. Each successful build installs the executable
immediately. Its background check emits a `retained` event with the
same revision, source snapshot and executable digest. A newer edit
can supersede a pending check. A failed build keeps the last executable
and produces no proof event for the failed revision.

With separate build and check commands, the check watcher reads the
source and the executable on each change. Rebuild
the labeled program after changing its code. When the selected source
is unchanged, the watcher can reuse a proof for the same image or for
a different filling of the same gaps. It checks the current span and
its placement in the executable on every request.

A repeated open condition appears with `diagnostic_reused` in JSON. For
a changed image, the compiler first checks that the selected source,
calling convention, offsets and instructions of the reachable functions
are the same. The bytes between those functions may change. Reusing a
diagnostic leaves the claim open and produces no receipt.

## Checking a page allocation in the executable

Use `--locate` to name a retained helper with its existing internal
calling convention. `--isolate` gives the function a separate entry with
the library calling convention. The page check uses the internal one.

```sh
src=core/examples/disk_server.pel
pel build "$src" disk_server --locate start_server -o server
pel check "$src" disk_server --pages start_server --program server --out frame
pel verify frame "$src" disk_server --pages start_server --program server --python --json
```

The check takes the exact linked symbol and derives the allocation counts
and stack layout from the local source. It covers empty requests, size
overflow, failed mappings and reverse-order cleanup. The environment
must obey the selected system interface. A failed release can leave a
mapping live.

Look at `wrapper` in the JSON result. With `conditional`, the proof follows
the wrapper from entry to return assuming the called body satisfies
[its frame contract](proof/wrapper.thy). The additional [capacity
claim](proof/capacity.thy) needs no such assumption. If any count in
`error_at` reaches its threshold, the wrapper returns an error. A paired
result then has value zero. The register numbers refer to the original
argument words at entry. The threshold is the first count that would
require at least 2^63 bytes.

With `blocks`, only the individual blocks and paired sites have been
checked. This applies beyond 12 incoming words or a 4,080-byte frame.
Both modes leave the called body, its callers and the enclosing program
open.

### Checking the called body

Add `--definition` when the helper takes up to eight unsigned word
arguments and returns a single `error`. For example, the following
helper allocates a slice and checks its length.

```sh
src=core/tests/paging.pel
pel build "$src" fresh --locate large -o example
pel check "$src" fresh --pages large --definition --program example --out proof
pel verify proof "$src" fresh --pages large --definition --program example --python --json
```

The recipient derives the body’s result and safety obligations from the
local source. A successful check covers the call and return inside the
wrapper, including the exact body instructions. Both `wrapper` and
`body_status` read `proved`. If the call takes place, the body returns
the specified status and leaves memory unchanged. Allocation failure
can skip the call. Release failure can still affect the final status.
The operating system must respect the [page model](proof/page_call.thy).
The caller and the rest of the program remain open.

A body may use an allocation’s length, which is its original element
count. Reading or writing the allocated data needs a further memory
proof. Calls, loops and arithmetic can also leave this check open.
An unsupported body fails the request. To check just the wrapper,
omit `--definition` from both commands and use a fresh proof directory.

## Borrowing a subrange

A call can borrow `data[lo..hi]` for the duration of the call. Both bounds
are evaluated before entry, with `lo <= hi <= data.len()`. An empty range
at the end is valid. The callee sees indices starting at zero.

[Comparing records](examples/same_key/main.pel) checks two variable-length
keys before passing them to `equal`. [Reading a value](examples/read_value/main.pel)
checks the whole record and copies the value into a separate buffer.
[Writing at an offset](examples/copy_at/main.pel) borrows a mutable window.
Its contract guarantees that the bytes on either side keep their old values.

## Finding a delimiter

`bytes.find(x)` returns the first index holding `x`, or `bytes.len()` if
there is no match. An empty slice returns zero. A value above 255 never
matches. The same expression works in a postcondition.

```pel
fn field_is(text: &[u8], key: &[u8], delimiter: usize) -> bool
    ensures result == (text[0..text.find(delimiter)] == key)
{
    return equal(text[0..text.find(delimiter)], key);
}
```

The [explicit loop](examples/field_is/loop.pel) returns from two places
and satisfies the [same contract](examples/field_is/interface.peli).
Both versions pass a borrowed field to [equal](examples/equal/main.pel).
The proof covers the entire field, including the case with no delimiter.

Use `bytes[lo..hi].find(x)` to search a range. The bounds must satisfy
`lo <= hi` and `hi <= bytes.len()`. The result counts from `lo`. A result of
`hi - lo` means no match. Omitting `hi` searches to the end.

Each search evaluates its bounds and needle once. You can use one search
to set the limit for another. For example, `line[..line.find(10)].find(9)`
looks for a tab before the first newline.
[Replacing a byte](examples/replace_first.pel) uses `old(bytes.find(from))`
to specify which position changed and a quantified clause to preserve
every other byte.

## Using bounds to select arithmetic instructions

Set `PEL_SCALE=1` when building and checking a function to try an
alternative on the AArch64 control graph. For example, save this as
`bins.pel`.

```pel
fn bins(dst: &mut [u8], src: &[u8]) -> usize
    requires src.len() <= dst.len()
    ensures result == src.len(),
        forall j in 0..result: dst[j] == src[j] % 10,
        forall j in result..dst.len(): dst[j] == old(dst[j])
{
    for i in 0..src.len() {
        dst[i] = src[i] % 10;
    }
    return src.len();
}
```

```sh
PEL_SCALE=1 pel build bins.pel bins --library -o bins.o
PEL_SCALE=1 pel check bins.pel bins --execution --object bins.o --out proof
pel verify proof bins.pel bins --execution --object bins.o --python
```

Here a byte fits in the range where the high half of a product gives
the exact quotient by ten. The loop loads the multiplier once before
its first test. Each iteration uses `UMULH` for the quotient and `MSUB`
for the remainder. The proof still checks every read, write and original
arithmetic operation, the returned length and the unchanged suffix.

The compiler can use entry conditions, branch guards and the widths
of reads. Every site computing a shared expression must satisfy the
bound. A product used once can be combined with an addition or
subtraction when the range check establishes that the result fits.
The machine proof uses [the quotient and product rules](proof/foreign.thy)
on the instructions in the selected image.

This experiment is off by default. It also leaves the separate tree
compiler alone. The control graph keeps the ordinary allocation if
the alternative grows a loop block or the stack frame. The whole
function may grow by at most one instruction per division removed.
To compare plans with the same compiler, inspect `body.txt` and
`facts.txt` from `pel-core compile` with and without `PEL_SCALE=1`.
Passing `--without range` before `compile` also disables this pass.

### Vector quotients and remainders

Set `PEL_LANE_SCALE=1` for a second, independent experiment. In the
example above, this setting processes 16 bytes at a time. Setting
`PEL_SCALE=1` as well gives the scalar tail its own optimized division.

```sh
PEL_LANE_SCALE=1 pel build bins.pel bins --library -o lanes.o
PEL_LANE_SCALE=1 pel check bins.pel bins --execution --object lanes.o --out lanes-proof
pel verify lanes-proof bins.pel bins --execution --object lanes.o --python
```

This pass looks for independent writes on every iteration. It can
combine arithmetic, masks and table lookups with division or remainder
by a positive constant. The vectorizer checks the slice accesses,
iteration order and lane widths. For instance, `(src[i] + 1) / 3` on
a byte slice needs 16-bit lanes for the sum. At 255 the correct result
is 85. Narrowing the sum to a byte before dividing would give zero.

For each divisor the compiler tries a multiplier rounded up or down.
The [lane proofs](proof/ratios.thy) establish exact division over the
whole unsigned lane. `UMULL` and `UMULL2` form double-width products.
A multiplier rounded down also needs a correction in that wider type.
The proof checks the correction, high halves, shift and any subtraction
for a remainder. The same source execution statement applies to both
paths, including the original arithmetic preconditions. Short inputs
and final partial blocks run the scalar loop without extra reads.

This experiment supports 8-, 16- and 32-bit lanes. It leaves variable
divisors, loop-carried sums and values needing 64-bit lanes to the
ordinary planner. Larger code and extra setup may cost more on short
inputs. The setting is off by default. Either `--without vectors` or
`--without range` also disables it.

## Reading binary data

The [proof header](examples/header.pel) specifies all ten bytes, including
the newline.

```pel
fn header(input: &[u8]) -> bool
    ensures result == input.starts_with(b"pel-hol-4\n")
{
    return input.starts_with(b"pel-hol-4\n");
}
```

`starts_with(bytes)` means `matches_at(0, bytes)`. A match requires the
whole literal to fit. An offset past the end returns false, even for
an empty literal. At the end only an empty literal matches.
[Finding a block](examples/find_block.pel) uses this predicate in a loop
and guarantees that no earlier position in the search range matched.

In every function, a condition, `return`, `let` or assignment can use these
tests, as in `if s.starts_with(b"--best") && n > 0`. They compile to a test of
the length and wide reads. A contract can use them only in a small function
without calls, tables or bit operations. In other contracts compare the bytes.

Two neighbouring reads or writes of eight bytes become one instruction. To copy 16
bytes, write two pairs side by side:

```
out.write_u64_le(o, src.read_u64_le(i));
out.write_u64_le(o + 8, src.read_u64_le(i + 8));
```

The bytes are the same as with two instructions, also when the parts overlap.

Several bytes can be tested at once with arithmetic on a wide read. If a word is
built from one read with constants, `&`, `|`, `^`, a shift by whole bytes and
`wrapping_add` without a carry between bytes, then comparing it with a constant
tells the prover the range of each byte. This proves that no byte is a quote:

```
let x = s.read_u64_le(i);
let y = (x & 9187201950435737471 ^ 2459565876494606882).wrapping_add(9187201950435737471);
if (y | x) & 9259542123273814144 == 9259542123273814144 {
    assert s[i] != 34 && s[i + 7] != 34;
}
```

The prover also splits `&` with a mask into its fields, if each run of one bits
has at least four. The [proof](proof/bytes.thy) covers any such word.

Use `b'x'` for one byte and `b"abc"` for a pattern. Both accept printable
ASCII, escaped quotes and backslashes, `\0`, `\n`, `\r`, `\t` and
`\xNN` for any byte. The reference compares one byte at a time. The
compiler can combine consecutive comparisons into unaligned loads of
two, four or eight bytes. The [proof](proof/reads.thy) relates each
load to the individual byte comparisons. Use `compile-scalar` to keep
them separate.

The compiler turns a loop that skips common bytes into 16-byte steps. It
recognizes a path that reads one byte, compares it with constants or with one
value that the loop does not change, and advances an index by one, when at
least a quarter of all byte values stay on that path. If the value can exceed
255, a test keeps the byte loop for that case. A loop that goes on after it meets such a
value also keeps its bytes, because it would become slower when the value is
frequent. The [JSON validator](examples/json.pel) and a
[line search](examples/line_end.pel) both use it. The loop invariants are
proved once for one byte. An [induction](proof/lanes.thy) carries them over
the bytes that one step skips. Scans in one function share at most four byte
constants. `compile-scalar` keeps the byte loops of a function without a loop
state.

Speed of these loops on an M4 Pro in GB/s, best of 400 runs on a shared
machine. The match is the last byte. The C code is compiled with `clang -O3`.

| Code | 8 bytes | 16 bytes | 32 bytes | 64 bytes | 1 KiB | 64 KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `line_end` in Pel | 2.3 | 10.4 | 13.9 | 19.1 | 29.2 | 30.7 |
| C, one byte at a time | 2.8 | 2.8 | 3.3 | 3.5 | 3.7 | 3.9 |
| C, `memchr` for each of the two bytes | 2.6 | 5.2 | 8.9 | 13.8 | 27.3 | 30.3 |
| C, NEON, 64 bytes at a time | 2.2 | 12.5 | 25.0 | 20.7 | 48.6 | 51.7 |
| `find_byte` in Pel | 2.6 | 10.4 | 15.6 | 20.7 | 29.4 | 30.8 |
| C, `memchr` | 3.9 | 7.8 | 13.9 | 22.6 | 53.7 | 60.8 |

A scan states its own invariant when the contract asks for it, so `find_byte`
needs none in its source. `s.find(x)` over a whole slice is such a scan too.
Other contracts with `find`, for example from an offset, keep the byte loop.

`read_u16_le(at)`, `read_u32_le(at)` and `read_u64_le(at)` read an
unsigned little-endian integer at a byte offset. The result fits in a
`usize`. No alignment is required. The caller must establish that all
bytes are present whenever the expression is evaluated.
[Reading a record](examples/record_size.pel) checks the four-byte length
field before reading it, then checks that the payload fits. It returns
the total number of bytes or zero for an incomplete record.

## Writing records

On a writable slice, `write_u16_le(at, value)`, `write_u32_le(at, value)`
and `write_u64_le(at, value)` store an unsigned integer in little-endian
order. The byte offset can be unaligned. The proof must establish that
the entire field fits and that the value fits in the field. A value of
65536 cannot be stored in two bytes.

`write(at, b"...")` stores a byte string. It stands for the widest writes
that cover the string from left to right, so a contract can describe the
result field by field. A constant can name up to eight bytes as one
little-endian integer, as in `const TAG: usize = b"DATA";`. The
same bytes stand for that number in an expression: `if word == b"DATA"`.

A read observes the writes that precede it, even when fields overlap.
[Updating a field](examples/patch_field.pel) changes the middle two bytes of
a four-byte word and returns the new word. [Exchanging a word](examples/exchange_word.pel)
returns its old value. Both contracts preserve every byte outside the update.

A loop can fill one or two disjoint ranges of a writable `[u64]` slice
with paired stores. Each iteration must write the next word in each range.
Each range can have its own value, supplied by a constant or an argument.
The contract or a preceding check must establish that the ranges are
ordered and fit in the slice.

The compiler can expand a short fixed loop or group eight iterations at a
time. For a run-time count, it checks that eight words remain before each
group and uses the original loop for the tail. An empty range writes
nothing. The proof checks the stores, loop invariants and final index.
A contract can describe the filled words and the unchanged words around
them without an explicit loop invariant.

[Initializing a frame](examples/lz4_frame.pel) fills a fixed range and
[opening a link](examples/net_link.pel) fills a slice of run-time length.
Both then set fields individually. Use `--without vectors` to keep the
original loop.

[Encoding a record](examples/try_encode.pel) checks that the payload fits
in a 32-bit length field and that the destination can hold the record.
The loop copies the payload, then the encoder writes its length into the
first four bytes. A zero return leaves the destination unchanged. An
empty payload produces a four-byte record.

The [same contract](examples/try_encode/interface.peli) also covers a
[caller](examples/try_encode/main.pel) that checks capacity and length
before invoking a [separate encoder](examples/encode_record.pel).
[Checking both implementations](check/README.md#one-contract-for-a-leaf-or-a-caller)
explains how to use one approved claim for the two versions.

```sh
ex=core/examples
python3 -IB core/verify.py "$ex/encode_record.pel" \
  --interface "$ex/encode_record/interface.peli" --caller "$ex/try_encode/main.pel" \
  --compact --out "$work/record"
python3 -IB core/verify.py --interface "$ex/encode_record/interface.peli" \
  --caller "$ex/try_encode/interface.peli" --receive "$work/record" --python
```

The [linked test](tests/writers.c) passes these records to the
[reader](examples/record_size.pel) and [prefix scanner](examples/records.pel).
It cuts the last record at every byte and checks where reading stops.

## Block transfers

[Copying a slice](examples/copy_bytes.pel) can use two 64-bit loads and
two stores per iteration. Each pair uses one AArch64 instruction.
The [transfer proof](proof/blocks.thy) connects those instructions to
sixteen successive byte updates. It checks access to every byte, preservation
of unread input, pointer arithmetic and the transition to the scalar loop.
The final iteration never reads past the end of either slice.

The compiler looks for a zero-based cursor, a single byte copied from a
separate input and a unit step on every continuing path. Each slice index
can add a constant byte offset up to 4095 to the cursor. The proof checks
both windows, including the offsets. The compiler can infer the step in a
`while` loop or a `for` loop. To compare both schedules under the same
reference, pass the scalar image to the verifier.

```sh
src=core/examples/copy_bytes.pel
target/release/pel-core compile-scalar "$src" "$work/scalar"
python3 -IB core/verify.py "$src" --image "$work/scalar/body.bin" --python
```

## Repeated checks

`sh core/build.sh` prepares Python bytecode in `__pycache__` for faster
startup. Python checks it against the source content on import. If the
bytecode is missing or stale, Python loads the current source. Rerun the
build script to refresh the bytecode after an edit.

A Python `Session` pins its compiler, proof workers and target model.
Each compilation step depends on its input bytes, including the imported
declaration for a call. The session can reuse the generated artifacts.
`CompilerHits` and `CompilerJobs` count that work. Each request still goes
to the independent receiver. Its `Hits` and `Files` count proofs with matching
content and dependencies. A new session starts with empty proof caches.

Pel keeps the five proofs of its machine model in `model/` beside the
prover in a checkout, or under the user cache in a distribution. The
directory key covers the prover and every model input. Before reuse, Pel
matches the input and dependency keys against `core/proof/model.json` in
the selected toolchain. It copies the proof and library files into a
private workspace and checks their digests there. A missing or different
pin, index or file triggers fresh proofs. Each receiver still replays the
proofs. The model definitions and pins belong to the trusted installation.

Use `PEL_MODEL=0` for a release check. Pel proves the model from its
sources and compares any available cache entry with the fresh result.
To review the pins from a source checkout, run
`python3 -ISB core/tests/model.py --cache-pins` after building the tools.
Compare its output with `core/proof/model.json`. Review changes to the
definitions separately before accepting new pins.

An ordinary build first looks for a previous choice of machine image
by the selected source and the requested `--without` options. On a possible
match it checks the tool and theory contents and relevant settings before
using the choice, then compares the compiled image with the recorded digest.
This local report gives no proof. Use `pel verify` to check the supplied code
against your own contract.

The search for a proof script is remembered on disk, goal by goal, in
`~/.cache/pel` or in the directory named by `PEL_CACHE`. `PEL_CACHE=0` turns
this off. Sessions and worktrees share the entries. A goal is found again by
its facts, its claim and the definitions it uses, whatever its place in the
file. A script that was found belongs to one version of the sources of the
search, so it stays when only the code generation or the layout of the proof
changes. Failed searches are remembered too, for one version of all proof
sources. `ReusedGoals` and `Goals` count this work, and `RenewedGoals` counts
how often a remembered script did not fit and the search began again.

The finished proofs of the theorems about the machine code are kept in the
same directory. A theorem is found again by its text, where the name of an
earlier theorem counts as what it states. Its entry lists the statements and
definitions that the proof read, and it only counts while they are the same.
`ReusedUnits` and `Units` count these theorems.

No entry is trusted. The prover still runs a remembered script. A remembered
proof goes into the candidate with all its steps, and the receiver replays
them with the rest. If the prover rejects a remembered script, the session
searches the goal again before it reports an error. If the receiver refuses a
candidate with remembered proofs, the session proves all of it again.

A large machine-code proof is divided into files. The first holds the
specifications and the contracts of the functions. Then follow files with one
or more functions. Each function is proved about its own instructions at any
address, and about the functions it calls it only assumes that they meet their
contracts, wherever they are. So these files do not depend on each other. A
function that gets longer changes no proof about another one, unless it also
changes which registers the other one has to keep. They are proved in separate
processes, three at a time. The last file, `candidate`, decodes the image,
puts every function at its address and joins these
theorems into the claim about its exact bytes. That claim and its checks are
the same with and without a division. The request and the receipt list the
other files under `Pieces`, and a bundle holds them as `piece00.holproof` and
so on. There are at most 48. Programs with system calls are divided in the same
way, and each system call has its own proof.

Each run that proves something ends with a line such as

```text
run: no switches; compiler 72197da1; stored answers used for 12 searches and 3 proofs
```

It names the switches of the compiler and the prover that are not at their usual value, the
commit that the tools were built from, with a `+` if the sources had changes, and whether
remembered scripts and proofs were allowed or used. The tools print the switches that they
read themselves, see `pel-core switches` and `pel-prover --switches`. A new switch of the
compiler needs a row in `core/src/switch.rs`. A setting that begins with `PEL_` and that
nothing reads stops the run with an error. A remembered script is only found again by a
compiler with the same switches. `python3 -IB core/switches.py` prints the line alone.

The proofs take up to about 2 GB. `PEL_CACHE_SIZE` sets another number of
gigabytes, from 1 to 1024. The scripts take up to a sixteenth of that. The
entries that nobody used for the longest time leave first.

If a run is larger than the cache, the next run finds little of it again. All
programs of the tests together need 6.6 GB, so `PEL_CACHE_SIZE=16` leaves room
for two compilers. Processor time for 537 of these programs on Linux:

| Second run | 2 GB | enough room |
| --- | --- | --- |
| nothing changed | 4503 s | 2495 s |
| the compiler gives values other registers | 4567 s | 2776 s |

The gain depends on the change. Each program with another image needs new
proofs for the parts that changed. A larger change to the code generator, which
gave 166 of 558 programs another image, cost 3920 s against 3064 s with nothing
changed. Of these 856 s, 495 went into new proofs and 354 into 14 searches that
find nothing. A failed search is remembered for one version of all proof
sources only, so these run again after each such change.

The 2495 s and the 3064 s are not the same measurement. The second one has 21
more programs, which need 414 s, and a later compiler, which needs 2650 s for
the same 537.

## Policies

The [append decision](examples/append.pel) controls recovery and short writes.
Its [caller](examples/append/host.c) needs to know that writes follow any
necessary repair and that acknowledgement follows a successful final sync.
The [policy](examples/append/policy.thy) specifies these properties across
calls. The [proof](examples/append/proof.thy) uses the checked instructions.

```sh
src=core/examples/append
python3 -IB core/verify.py "$src.pel" --policy "$src/policy.thy" \
  --proof "$src/proof.thy" --out "$work/append"
python3 -IB core/verify.py "$src.pel" --policy "$src/policy.thy" \
  --receive "$work/append"
```

Wrap the verified bytes in a relocatable object for the host linker.

```sh
target/release/pel-receive --object macos append \
  < "$work/append/body.bin" > "$work/append.o"
```

Use `linux` for ELF. After linking,
add `--linked EXECUTABLE append` to the receiving command to check the bytes
at that symbol in the unstripped executable. The receipt identifies the
executable, symbol and image. Run `python3 -IB core/tests/verification.py`
for the complete native example and rejection tests on AArch64.
The Go receiver checks every proof in these tests. The Python receiver checks
only a few small ones there; run it on a proof of your own with `--python`.

Run `python3 -IB core/tests/whole.py` on request. It proves the kernel of the checker,
six functions such as `trace_check`, each as one linked image. This takes minutes
and up to 3 GB of memory. Add `--python` to replay the proofs with the Python
receiver as well.

A policy over a slice must repeat that the slice is
[shorter than 2^63 bytes](../docs/reference.md#the-length-of-a-slice). The claim holds only for
such slices, so a policy without the condition has no proof.

## Checking a prefix

[Log recovery](examples/recover.pel) stops at the first incomplete or
malformed record. The caller can describe one valid record in Pel and ask for
a proof about the whole prefix.

```sh
src=core/examples/recover
python3 -IB core/verify.py "$src.pel" --prefix "$src/record.pel" --out "$work/log"
python3 -IB core/verify.py "$src.pel" --prefix "$src/record.pel" --receive "$work/log"
```

The [relation](examples/recover/record.pel) takes a slice and two offsets.
A step consumes a nonempty interval `[start, end)` inside the slice.
Sums are mathematical. Each alternative in the relation requires every
byte it uses to lie in that interval. This includes the full width of
a little-endian read and the whole pattern in a `matches_at` test,
even a negated test. A short record cannot establish a mismatch.
The reader accepts up to sixteen alternatives after expanding the
boolean expression.

The result must be reachable from zero by a sequence of valid steps. No
further valid step may start there. Memory must be unchanged. With multiple
possible steps this describes a maximal parse. To specify a unique answer,
make the next boundary unambiguous. The same rule checks
[frames](examples/frames/frame.pel) and [digits](examples/decimal/digit.pel).
The recipient selects the relation independently of the implementation.

## Deriving a scanner

A [journal](examples/journal/entry.pel) has two kinds of entries. A
`DATA` entry stores a four-byte length followed by that many bytes.
A `DONE` entry has no payload.

```pel
relation entry(log: &[u8], start: usize, end: usize) {
    log.matches_at(start, b"DATA") && end == start + 8 + log.read_u32_le(start + 4) ||
    log.matches_at(start, b"DONE") && end == start + 4
}
```

The compiler can derive a loop from this relation. The recipient can
also check a [handwritten loop](examples/journal.pel) against the same
relation. Try both in a fresh directory.

```sh
rule=core/examples/journal/entry.pel
target/release/pel-core scan "$rule" "$work/generated"
python3 -IB core/verify.py "$work/generated/scan.pel" --prefix "$rule" --out "$work/derived"
python3 -IB core/verify.py core/examples/journal.pel --prefix "$rule" --out "$work/manual"
```

The generated file is ordinary Pel. Each alternative needs an equation
for the end offset, expressed as the start plus constants and unsigned
fields at fixed offsets from the start. Tests can compare fields and
constants or match a byte string. The compiler checks the header before
reading fields and guards additions that could overflow. It can share
tests and try cheaper alternatives first. Overlapping alternatives
may lead to different maximal prefixes.

The proof checks every step and the reason for stopping. A relation can
still serve as the recipient's policy when automatic generation fails.
To select the policy independently, use `core/offer.py claim --prefix`
and the [submission format](check/format.md). The theorem concerns the
returned offset and memory. File repair and durability require separate
guarantees.

## Folding a byte slice

A fold specifies how a byte changes a value. The recipient can select a
[decimal index](examples/parse_index/numeral.pel) without choosing a loop
or a particular overflow check.

```pel
fold numeral(value: usize, byte: u8, next: usize)
    initial 0
    empty 9223372036854775808
    invalid 9223372036854775808
{
    b'0' <= byte && byte <= b'9' &&
    next == value * 10 + (byte - b'0') &&
    next <= 9223372036854775807
}
```

```sh
src=core/examples/parse_index
python3 -IB core/verify.py "$src.pel" --fold "$src/numeral.pel" --out "$work/index"
python3 -IB core/offer.py claim "$src/numeral.pel" "$work/numeral" --fold
python3 -IB core/offer.py pack "$work/index" "$work/package"
```

Use the [standalone checker](check/README.md) to verify the package
against the local claim. The [implementation](examples/parse_index.pel)
accepts leading zeros. The [big-endian reader](examples/read_be32.pel)
uses the [same rule with base 256](examples/read_be32/word.pel).

The [contract](proof/fold.thy) preserves memory. An empty slice returns
`empty`. For nonempty input, start at `initial` and follow the relation
once per byte. A complete path returns its final value, which must differ
from `invalid`. Returning `invalid` requires a reachable prefix whose next
byte allows no transition. A relation with several possible paths can
admit several answers.

### Results in a contract

A function can state its result as a fold over a slice of its input.
This reader parses the first field of a line.

```pel
fn field_index(line: &[u8], delimiter: usize) -> usize
    ensures numeral(line[0..line.find(delimiter)], result)
{
    return parse_index(line[0..line.find(delimiter)]);
}
```

Pass the fold with `--relation`. It becomes available to the source and
to every declaration, so its text lives in one file. The generated
interface includes only the fold it uses.

```sh
src=core/examples
rule="$src/parse_index/numeral.pel"
python3 -IB core/verify.py "$src/parse_index/main.pel" --relation "$rule" \
  --interface "$src/parse_index/interface.peli" \
  --caller "$src/field_index/main.pel" --out "$work/field"
python3 -IB core/offer.py claim "$src/field_index/interface.peli" \
  "$work/first" --caller --relation "$rule"
python3 -IB core/offer.py pack "$work/field" "$work/first-package"
```

The claim needs only the declaration and the fold. A caller with an
[explicit loop](examples/field_index/loop.pel) satisfies the same claim
with different machine code. [read_size](examples/read_size/main.pel)
applies the big-endian rule to four bytes at a checked offset.
[operand](examples/operand/main.pel) reads the number that starts at a
given offset in a proof line and ends at the next space.

The proof of a loop covers its entire input slice. The function takes
that one shared slice, has no precondition and returns `usize`. A caller
can have preconditions, narrow the slice, return the call directly or
bind it with `let` first, and pass its own result on to another caller.
A contract holds at most one fold result, next to any other
postconditions. The reference
evaluator checks the result too. It needs an equation for the next value
and rejects a relation without one.

A contract can also name the decoded value and state the result in terms
of it. [refers_back](examples/refers_back/main.pel) checks that an operand
in a proof line names an earlier step.

```pel
fn refers_back(line: &[u8], at: usize, step: usize) -> bool
    requires at <= line.len()
    ensures let n = numeral(line[at..at + line[at..].find(b' ')]),
        result == (n < step)
{
    let n = operand(line, at);
    return n < step;
}
```

The named value must come from a call. Its name is visible to every
clause that follows it. Any result type is allowed.

### Relations and limits

Relations use conjunctions of comparisons over natural numbers. A
subtraction requires a nonnegative difference. Products and sums in a
relation have no machine width. In the program each operation must fit.
The automatic producer currently follows one accumulator through a
forward loop. Independent submissions can use any implementation that
satisfies the contract.

## Trust boundary

The local parser and elaborator translate the chosen contract into logic.
When supplied with source they also select the typed reference and generate
safety obligations. Review the generated `reference.thy` and `demands.thy`
when evaluating that translation. The proof checks a witness for the input
conditions, the generated obligations and the public laws whenever the
function returns. Different source bodies can give the same claim. The
machine proof starts from the bytes. The [execution lemmas](proof/execution.thy)
relate execution inside the image to instruction fetch from memory,
including return, preserved registers and the memory frame. Loop proofs
establish progress and record the sequence of reachable states. They use
the same transition rules for fixed and variable strides. A failed proof
ends the request.

The machine model describes floating point for one state of the processor: all bits
of `FPCR` that change a result are 0. So `RMode` rounds to the nearest double and
ties to even, `FZ`, `FZ16` and `FIZ` keep small numbers, `DN` and `AH` leave the
usual results for a NaN, `NEP` clears the unused upper lanes, and no exception
traps. **The model checks this state.** `FPCR` is the register cell `r 32`, and every
instruction that calculates with doubles (`fadd`, `fmul`, `fsqrt`, `fcmp`, `scvtf` and
so on) stops unless it is 0, like a memory access without a right. So a program with
such an instruction has a proof only if its claim says that `r 32 = 0` at the entry.
All other claims are as before. In the model no instruction, system call or function
call changes this cell. That the kernel keeps `FPCR` during a system call is trusted.

The compiler described here emits no such instruction with a proof yet: `json_read`
finds the nearest double with integers only and does not need the condition.

A caller of such a function must set `FPCR` to 0 before the call. macOS and Linux
start a program with 0. Each thread has its own: on Linux a new thread takes over the
state of the thread that starts it, on macOS it starts with 0. The flags in `FPSR` may
change, and no claim says anything about them.

An instruction that names the register `x18` has no meaning in the model, because macOS can
change this register between any two instructions and the model has no such step. `fetch`
checks it before it decodes a word. So no proof can use the register, and the caller finds it
unchanged. The vector register `v18` is not concerned.

The result depends on the chosen definitions, the machine model and the
independent checker. Linked verification compares the function's bytes in
the file. The loader, calling convention, host code and OS remain assumptions.
The append policy assumes truthful progress and synchronization results for
one log. It establishes ordering, with no guarantee of eventual success or
power-loss durability.
