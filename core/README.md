# Executable references

A recipient chooses a contract. An author supplies AArch64 instructions
and a proof. The [submission guide](check/README.md) shows how to check
compiled and handwritten implementations of the same contract, write
proofs directly and replace a callee without recompiling its caller.
A [conditional link](check/README.md#choosing-an-implementation-at-run-time)
can select between two implementations while preserving the original contract.

The compiler below is one way to produce these proofs. It can also
verify that a particular source program is defined and that the
instructions implement its exact behavior.

This is an experimental compiler in the source tree. Build it from the
repository root with the [development tools](../docs/install.md#build-from-source).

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

## What the recipient chooses

Supply the source to check the exact behavior of the function. To check
only what a caller needs, supply a declaration. This [copy contract](examples/copy_bytes/interface.peli)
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

To search from an offset, write `bytes[at..].find(x)`. The offset must not
exceed the length. The result counts from `at`, so `bytes.len() - at`
means no match. `bytes[at..]` is short for `bytes[at..bytes.len()]`.
A contract can search any slice. A runtime search runs to the end.

At runtime, `find` evaluates the offset and the needle once and uses the
function's one forward loop. Bind its result to reuse the position. For a conditional
search, put the binding inside the branch that needs it.
[Replacing a byte](examples/replace_first.pel) uses `old(bytes.find(from))`
to specify which position changed and a quantified clause to preserve
every other byte.

## Reading binary data

The [proof header](examples/header.pel) specifies all ten bytes, including
the newline.

```pel
fn header(input: &[u8]) -> bool
    ensures result == input.starts_with(b"pel-hol-3\n")
{
    return input.starts_with(b"pel-hol-3\n");
}
```

`starts_with(bytes)` means `matches_at(0, bytes)`. A match requires the
whole literal to fit. An offset past the end returns false, even for
an empty literal. At the end only an empty literal matches.
[Finding a block](examples/find_block.pel) uses this predicate in a loop
and guarantees that no earlier position in the search range matched.

Use `b'x'` for one byte and `b"abc"` for a pattern. Both accept printable
ASCII, escaped quotes and backslashes, `\0`, `\n`, `\r`, `\t` and
`\xNN` for any byte. The reference compares one byte at a time. The
compiler can combine consecutive comparisons into unaligned loads of
two, four or eight bytes. The [proof](proof/reads.thy) relates each
load to the individual byte comparisons. Use `compile-scalar` to keep
them separate.

The compiler turns a loop that skips common bytes into 16-byte steps. It
recognizes a path that reads one byte, compares it with constants and
advances an index by one, when at least a quarter of all byte values stay on
that path. The [JSON validator](examples/json.pel) and a
[line search](examples/line_end.pel) both use it. The loop invariants are
proved once for one byte. An [induction](proof/lanes.thy) carries them over
the bytes that one step skips. Scans in one function share at most four byte
constants. A function with a stack bound keeps its byte loops, and
`compile-scalar` keeps those of a function without a loop state.

Speed of these loops on an M4 Pro in GB/s, best of 400 runs on a shared
machine. The match is the last byte. The C code is compiled with `clang -O3`.

| Code | 16 bytes | 64 bytes | 1 KiB | 64 KiB |
| --- | ---: | ---: | ---: | ---: |
| `line_end` in Pel | 12.5 | 19.1 | 17.2 | 20.5 |
| C, one byte at a time | 3.0 | 3.6 | 3.8 | 3.9 |
| C, `memchr` for each of the two bytes | 5.2 | 13.8 | 27.3 | 30.9 |
| C, NEON, 64 bytes at a time | 12.7 | 23.1 | 48.6 | 51.7 |
| `find_byte` in Pel | 2.7 | 2.8 | 3.7 | 3.9 |
| C, `memchr` | 7.8 | 22.6 | 53.7 | 60.8 |

`find_byte` stays a byte loop, because its byte is known only at run time.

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
little-endian integer, as in `const TAG: usize = b"DATA";`.

A read observes the writes that precede it, even when fields overlap.
[Updating a field](examples/patch_field.pel) changes the middle two bytes of
a four-byte word and returns the new word. [Exchanging a word](examples/exchange_word.pel)
returns its old value. Both contracts preserve every byte outside the update.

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

A Python `Session` pins its compiler, proof workers and target model.
Each compilation step depends on its input bytes, including the imported
declaration for a call. The session can reuse the generated artifacts.
`CompilerHits` and `CompilerJobs` count that work. Each request still goes
to the independent receiver. Its `Hits` and `Files` count proofs with matching
content and dependencies. A new session starts with empty proof caches.

The proofs of the five model files are kept in `model/` next to the prover, so
a new session does not prove them again. The key covers the prover and the
text of every model file. The receiver of each session still replays these
proofs from the start.

The reuse assumes that nobody else writes to the folder of the prover. The
files are checked against an index in the same folder. This finds damage, but
not a stored model with other definitions and a matching index. The receiver
does not find it either, because it only knows that the proofs are valid, not
which theory files they come from. For a run that decides a release, set
`PEL_MODEL=0`. The model is then proved from the theory files. The store is
only compared with the result, and any difference is an error.

The search for a proof script is remembered on disk, goal by goal, in
`~/.cache/pel` or in the directory named by `PEL_CACHE`. `PEL_CACHE=0` turns
this off. Sessions and worktrees share the entries. A goal is found again by
its facts, its claim and the definitions it uses, whatever its place in the
file. An entry belongs to one version of the compiler's proof sources. Failed
searches are remembered too. `ReusedGoals` and `Goals` count this work.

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

The scripts take up to about 128 MB and the proofs up to about 2 GB. The
entries that nobody used for the longest time leave first.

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

Run `python3 -IB core/tests/whole.py` on request. It proves two large programs,
`term_admit` and `trace_check`, each as one linked image. This takes minutes
and up to 3 GB of memory. Add `--python` to replay the proofs with the Python
receiver as well.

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

## Language

Each file defines one total function. Scalar arguments and results can be
`usize` or `u64` (64 bits), `u32`, `u16`, `u8`, `bool` or an enum. Each byte slice occupies two consecutive
words for its address and length. A scalar occupies one word. Arguments
use up to eight words in declaration order. The result is in x0. Enum
tags start at zero in declaration order. A `bool` has two values, `false`
and `true`, encoded as 0 and 1. Arithmetic requires a numeric type.

Shared slices may overlap. A mutable slice must be disjoint from every
other argument's bytes. Empty slices own no bytes. A call preserves all
memory outside its mutable slices. Within a mutable slice, specify any
contents the caller needs to preserve.

* [lookup](examples/lookup.pel) uses an input bound. The compiler can remove
  the fallback branch. The recipient checks the code under the chosen bound.
* [stage](examples/stage.pel) distinguishes entry memory, an intermediate
  snapshot and the final state. Snapshots and assertions have no runtime cost.
* [find_from](examples/find_from.pel) uses a half-open range. Its contract
  states that no earlier byte in the search interval matched.
* [common](examples/common.pel) compares two keys. Its result is the length
  of their longest common prefix, including when one key ends first.
* [replace](examples/replace.pel) uses `old(bytes[j])` inside a quantified
  contract. The index comes from the quantifier. The byte comes from the
  initial slice. The contract bounds the return value and specifies the
  final contents. A caller that needs the exact count can select the source.

Operands evaluate left to right. Boolean guards short-circuit. Multiplication
binds more tightly than addition and subtraction. All three operations
require a representable result. Discarding a computation
preserves its obligations. A single forward loop can read or write indexed
bytes, return early and update mutable locals. `break` leaves the loop
immediately. `continue` starts the next iteration. A `for` loop advances
by one. A `while cursor < bytes.len()` loop must advance the cursor on every back
edge. [Word counting](examples/words.pel) carries a counter and a mode.
The compiler infers bounds on these values and checks them at entry and
after each iteration. For unit strides, the compiler can derive an invariant
from a pointwise contract over the processed prefix or untouched suffix.
A function can return early before the loop. Several branches may reach
the same loop when its inputs agree. The proof checks each entry path
and uses the facts they share to verify the loop once. Paths entering
the loop must leave memory unchanged until the loop starts.

Each caller can import one function. A function with a call can branch
and return early. A read-only loop can return a call directly on a match
or after the last iteration. Calls precede writes. Arguments can be
expressions, constants or slices. The caller must
establish each precondition on the values it passes, including the
bounds of a borrowed window and the range of a `u8` argument. A
read-only caller can pass shared slices more than once or in any order.
A caller with writable memory keeps each slice in its original argument
slots and can narrow it for a tail call.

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

A read-only function without calls can also use any number of branches,
several loops and nested loops. The compiler builds a control graph for
it and proves each block once, so the proof grows with the code. Paths
that rejoin share the bounds that hold on all of them. A loop must bring
the two sides of its condition closer on every back edge. The recipient
checks the contract directly against the machine code. Folds and
searches in such functions are not supported yet.

## Operators

Numbers support `+ - * / % & | ^ << >>` with the precedence of Rust.
Addition, subtraction and multiplication require a representable result.
Division and remainder require a nonzero divisor. Shifts require a
distance below 64, and `<<` drops the bits above 64.
`a.wrapping_add(b)` and `a.wrapping_mul(b)` keep the low 64 bits of the
result. A contract can use the same operators. [space](examples/space.pel) classifies white space
with a bit mask. `//` starts a comment.

`x.leading_zeros()` and `x.trailing_zeros()` count zero bits from either end
and give 64 for zero. They work in code only.

## Slices of wider elements

A slice can hold `u8`, `u16`, `u32` or `u64` elements in little-endian
order.

```
fn get(t: &[u64], i: usize) -> usize
    requires i < t.len()
    ensures result == t[i]
```

`t.len()` counts elements, and the second register of the slice holds
that count. The caller must grant `t.len()` times the element size in
bytes. A write to a narrower element needs a value that fits. An access
by index uses one scaled load or store. The pointer needs no alignment.
Methods such as `read_u32_le` work on byte slices only.

## Structs

A `struct` groups numbers, `bool` values, enums and other structs under named
fields.

```
struct Range { lo: usize, hi: usize }
struct Token { span: Range, kind: u8 }

fn widen(t: Token, by: usize) -> Token
    requires t.span.hi + by <= 4096
    ensures result.span.hi == t.span.hi + by, result.kind == t.kind
{
    let mut u = t;
    u.span.hi = u.span.hi + by;
    return u;
}
```

A struct can be a local, a parameter or a result, also inside a tuple of
results. `Range { lo, hi: n }` builds a value, and `Token { kind: 1, ..t }`
takes the other fields from `t`. `==` and `!=` compare all fields. All of
this also works in contracts, invariants, lemmas and specification
functions, except that a specification function returns one scalar.

A struct has no runtime cost of its own. Each field is a separate word, so a
struct parameter uses one argument register for each field, and a result
returns one value for each field. This differs from passing a small C struct
by value.

A slice can hold structs whose fields are all numbers. `a[i].kind` reads one
field, `a[i].kind = 3` writes one, and `a[i]` stands for the whole struct.
`a.len()` counts structs. The layout is that of a C struct: fields in order,
each aligned to its size. A write leaves the padding unchanged.
[nodes](examples/nodes.pel) keeps equal nodes only once in a slice of
structs and proves that a new node differs from all earlier ones.

## Narrow integers

`u8`, `u16` and `u32` can be the type of a local, a parameter, a result or a
field. Use `u64` or `usize` for a full word.

```
let low = x as u8;
let mut sum: u16 = low;
sum = sum + by;
```

`x as u8` keeps the low bits, as in Rust. Every other step to a narrower type
needs a proof that the value fits: the first value of `sum`, each later
assignment, a field, an argument and a result. A narrow value widens without
a conversion, and arithmetic uses 64 bits, so `sum + by` alone cannot
overflow at 16 bits. The compiler keeps the range of a narrow variable as an
invariant of each loop that changes it.

## Calls inside expressions

A call can stand in any expression of the code: an operand, an index, an
argument, a field, a condition or a stored value.

```
if i < s.len() && small(get(s, i)) { return 1; }
s[slot(x)] = pick(s, x) + 1;
let far = pair(x).hi;
```

Evaluation goes from left to right, also in a store: first the index, then the
value. `&&` and `||` skip the right side as usual, and a call there can use
what the left side established. An operand that reads memory before a later
call writes keeps the old value. A call with several results still needs
`let (a, b) = f(x);`.

Two limits: the first comparison of a loop condition cannot contain a call,
and no call in a loop condition can write. Specifications cannot call
functions. When a call on the right of `&&` or `||` writes, the proof keeps
less about the outcome of the condition.

## Constant expressions

A constant can use the constants before it: `const NEXT: usize = BASE + 2 * 32;`
or `const MASK: usize = (1 << 12) - 1;`. Array lengths, table values and `stack`
bounds take the same expressions. The compiler refuses a result below zero or
above 64 bits, a division by zero and a shift by 64 or more.

## Constant tables

A constant can hold an array of `u8`, `u16`, `u32` or `u64`.

```
const HEX: [u8; 256] = [for c in 0..256: if hex(c) { 1 } else { 0 }];
const DAYS: [u16; 13] = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365];
const DIGITS: [u8; 16] = b"0123456789abcdef";
```

The value is a formula over the index, a list, `[value; count]` or a byte
string. The compiler evaluates it and refuses a value that does not fit.
`DAYS[month - 1]` and `DAYS.len()` work in code and in specifications. In
code, each index needs a proof that it is in range. A table cannot be
written. Code can pass a whole table to a function that takes a slice.

The table lies in the image after the code, so the claim about exact bytes
covers its values. The code finds it with `adr` and copies nothing. The claim
for such a function has one more assumption: the image is readable as data
(`readable_image` in [tables](proof/tables.thy)). Functions without a table
keep the old claim.

Each table takes two of the twelve words that can describe slices. A public
function with eight argument words can therefore use two tables. An interface
file cannot offer a function that uses a table yet. With a `stack` bound the
image needs one more instruction per table, and a table has at most 65535
entries.

## Specification functions

A `spec fn` describes a value for contracts and invariants. It has no
machine code. Its numbers are natural numbers without a width.

```
spec fn total(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
}
```

It can use slices, scalars, enums, `let`, `if` and other specification
functions defined before it. A recursive function starts with
`if n == 0` and calls itself with `n - 1`. Reading past a slice or
subtracting below zero gives an unspecified value.

A loop states what it keeps true with `invariant`. The compiler checks
each clause at entry and on every back edge. A clause can use `forall`
and `==>`. [checksum](examples/checksum.pel) sums a slice.
[quoted](examples/quoted.pel) follows a state machine with escapes. A
declaration carries the specification functions it uses, so a recipient
can accept another implementation of the same contract.

`assert` accepts the same clauses as an invariant. After an `if` or a
loop, it states what every path into that point must establish. A
`const` names a number.

A `lemma` proves a fact about specification functions. A body calls it
like a function, and it has no machine code.

```
lemma grows(s: &[u8], i: usize, n: usize)
    requires i <= n
    ensures total(s, i) <= total(s, n)
{
    induction n;
}
```

`induction n` proves the case `0` and the step from `n` to `n + 1`. A
lemma can call the lemmas before it, also over a range with
`forall j in a..b: name(...)`. Lemmas are left out of the selected
contract.

A lemma with an induction can also call itself. The induction argument of
such a call must be smaller. The other arguments are free, so one lemma can
follow both branches of a tree.

```
lemma stable(a: &[u32], t: usize, n: usize, m: usize)
    ensures t < n && n <= m ==> size(a, t, m) == size(a, t, n)
{
    induction n;
    stable(a, left(a, t), n - 1, m - 1);
    stable(a, right(a, t), n - 1, m - 1);
}
```

[json](examples/json.pel) checks a complete JSON text. The specification
is a state machine over bytes with a stack of open arrays and objects.
The result `Valid` or `Invalid` agrees with it. The function answers
`Deep` past 61 open levels. It does not check UTF-8. Two constant tables
classify hexadecimal digits and escaped characters.

A loop can write to a slice. Each write makes a new version of memory,
and a clause names the version at its place. `old(...)` reads the
version at entry, and `snapshot before = a;` keeps the current one. An
invariant states which bytes a loop has written and which it left alone.

```
while i < src.len()
    invariant i <= src.len(),
        forall j in 0..i: dst[j] == src[j],
        forall j in i..dst.len(): dst[j] == old(dst[j])
```

The compiler proves that a specification function gives the same value
for two views with equal bytes in the part it reads.
[strip](examples/strip.pel) uses this to relate a hash of its output to
its input. A lemma can compare two slices, and `forall v in 0..256:`
before a call applies it to each `v`. [sort](examples/sort.pel) proves
that the bytes are in order and that each value occurs as often as
before.

A file can define several functions. The last one is the selected
function, and it can call the functions before it.

```
fn skip(s: &[u8], from: usize) -> usize
    requires from <= s.len()
    ensures from <= result, result <= s.len()
```

A function can return several values. A contract names them `result.0`,
`result.1` and so on. A call binds all of them at once, and `_` skips one.

```
fn split(n: usize, d: usize) -> (usize, usize)
    requires d > 0
    ensures result.0 == n / d, result.1 == n % d
{
    return (n / d, n % d);
}

let (q, r) = split(n, 10);
```

A private function takes up to twelve argument words, where a slice counts
as two, and returns up to eight values. A `pub fn` returns at most
two, in `x0` and `x1`, like a C struct of two words. An interface file
cannot declare several results yet.

The compiler proves each function once. A call relies only on the
contract of the called function, and the caller proves what it
requires. An argument can be a part of a slice, such as `out[10..end]`.
After a call that writes, the bytes outside that part are unchanged.
One call can take several parts of a writable slice, as in
`fill(s[0..n], s[n..])`. The caller proves that a written part does not
overlap another part.
The functions share one image. Registers a function does not use keep
their values across a call. When the general registers run out, the
compiler keeps values in vector registers. A [stack bound](#stack-frames)
allows more live values, recursion and local arrays. [packet](examples/packet.pel) builds a message with two
helpers and proves its length, its checksum and its copy of the input.

A `requires` clause has the same form as an `ensures` clause. It can use
`forall`, `==>`, `&&`, `||`, `!` and specification functions. The
compiler finds an input that meets the preconditions of the selected
function and proves that it does. A precondition of the selected
function can name a recursive specification function if some input meets
it without a recursive step.

[tape](examples/tape.pel) parses a JSON text and writes the positions of
its tokens into a `u32` slice. The contract fixes each entry: a token
starts at entry `k`, and exactly `k` tokens start before it. The four
helpers read strings, literals, digits and numbers.

[document](examples/document.pel) reads a JSON text into a tape that a program
can use without reading the text again. `json_read(tape, out, text)` returns a
code and a number. The proof covers `json_read` with everything it calls: it
stays inside its slices, never overflows and always ends. **The proof does not
say yet that the tape represents the text.** That is tested against the
JSONTestSuite and against Python on random and changed documents.

Some helpers for the less common values prove more. `natural` and `digits`
return the exact integer. `escape` writes the UTF-8 form of the code point, and
`rune` accepts only well-formed characters. The main loop reads common values
without these helpers.

- `tape` holds two 64-bit words for each value, in document order. The first
  value starts at word 2. A key stands before its value. Word 0 is the length
  of the tape and word 1 the number of bytes used in `out`.
- The low byte of the first word is a tag. The bits above it are a size.

| Tag | Value | Size | Second word |
| --- | --- | --- | --- |
| `n` `t` `f` | null, true, false | 0 | 0 |
| `u` | integer from 0 to 2^64 - 1 | 0 | the integer |
| `i` | integer from -2^63 to -1 | 0 | two's complement |
| `d` | number with a fraction or an exponent | 0 | nearest IEEE double |
| `D` | integer outside both ranges | 0 | nearest IEEE double |
| `"` | string without escapes | bytes | offset in the text |
| `s` | string with escapes | bytes | offset of the decoded bytes in `out` |
| `[` `{` | array, object | elements, pairs | word after its last value |

- `Ok` comes with the length of the tape. `Invalid` comes with the place of the
  error. The text must be UTF-8, and an escaped surrogate needs its partner.
- `Range` means that a number is too large for a double. The parser never turns
  it into an infinity. A number too small for a double becomes the nearest one,
  which can be zero.
- `Full` means that the tape is too short. For a valid text of `n` bytes,
  `n + 200` words are enough. `out` needs `n` bytes. There is no limit on depth.

[double](examples/double.pel) rounds a decimal to the nearest double, ties to
even. It multiplies by a table of powers of five. If more than 19 digits leave
two candidates, it compares the exact numbers. The proof covers memory accesses
and overflow. The rounding is tested, not proved.

[lz4](examples/lz4.pel) decompresses one LZ4 block.
`lz4_block(out, start, src)` writes behind the first `start` bytes of `out`,
and matches can reach back into them. **It has no proof yet.** A test compares
it with a simple decoder on random and damaged blocks, with guard pages around
all slices.

- `Ok` comes with the end of the result in `out`. The bytes behind it can hold
  anything. The first `start` bytes stay as they are.
- `Invalid` and `Full` come with the place in `src` of the sequence that is
  damaged or does not fit into `out`.
- It refuses an offset of zero, which the C library accepts. It accepts a match
  close to the end of a block, which the C library refuses.

[probe](examples/probe.pel) and [insert](examples/insert.pel) work on an
open-addressing hash table. A `u64` slice holds the keys and values.
Both contracts share one table invariant: no empty slot lies between the
home slot of a key and the slot that holds it. `probe` returns the slot
of a key, or proves that no slot holds it. `insert` keeps the invariant
and every other entry. Neither function removes a key.

[find_key](examples/find_key.pel) finds a record by a key of any length. The
table holds record offsets, and the records lie in a byte slice. The
contract says that the returned record holds the key, or that no table
entry leads to a record with that key.

[store](examples/store.pel) is a key-value store with four public
functions. A `u64` slice holds the offsets of records, and a byte slice
holds the records one after another. Zeroed memory is an empty store.

- `store_set` appends a record and points the slot of the key to it. The
  new record holds the key and the value. Every other entry and record is
  unchanged, and no other slot holds the key.
- `store_get` returns the record of a key, or proves that there is none.
- `store_del` marks the slot of a key as removed. No slot holds the key
  afterwards. Searches pass over removed slots.
- `store_move` copies the live records into an empty store of any size.
  If it returns `true`, both stores hold the same keys and values. Use it
  to grow the table or to reclaim old records and removed slots.

The store copies and compares eight bytes at a time. Equal wide reads
give equal bytes, so the contracts still speak about single bytes.

A lemma keeps a large proof small. `store_set` changes memory several
times, and its lemmas compare only the states before and after.

[redis](examples/redis.pel) is a command server on top of the store. One
call to `redis_serve` reads one request from the front of a byte slice,
runs it and writes the reply. It returns the length of the reply and the
number of bytes it used.

- `GET`, `SET`, `DEL`, `EXISTS` and `PING` work in upper and lower case.
  Other commands get an error reply.
- The contract covers the request, the store and the reply together. The
  used bytes are exactly one request in the Redis format. A `GET` reply
  holds the value the store has for that key, or says that the store does
  not have the key. After `+OK` the store holds the new value. Every
  record of another key stays.
- `(0, 0)` means that the input holds no complete request. The store is
  unchanged. The contract does not say whether the rest is still missing
  or the input is malformed, and it does not promise that every valid
  request is accepted.
- `*0` gets an error reply. Redis ignores it.

[redis.c](examples/redis.c) is a small socket host for `redis_serve`. The
host itself is not verified. It has no expiry, no persistence and a fixed
memory size.

[server](examples/server.pel) is a cache server for ordinary Redis clients,
and [cache](examples/cache.pel) is its store. The functions that read a
request and write replies have proofs. They stay inside their buffers for any
request below 2^63 bytes. If the parser accepts a request that starts with `*`,
the used bytes are exactly one request in the Redis format, and the command and
its first argument are where the format puts them. Later arguments are proved
to lie inside the request. An integer or bulk reply reads back as the value it
was written for. The proofs do not promise that every valid request is
accepted, and they say nothing about the text of errors. The proven
`redis_serve` and `store_*` above stay as they are.

Four commands have proofs: `GET`, `STRLEN`, `DEL` and `EXISTS` (`get`,
`measure`, `drop_all`, `count_all`). They stay inside their buffers, keep the
invariant of the store below, and write one well-formed reply: an integer, a
bulk string, the nil reply, or one line without a line break inside. `get`
can also ask for more room. The proofs do not say that the reply holds the
stored value, or that the count is exact. They ask for keys and requests below
2^32 bytes. **The other commands and `cache_serve` have no proof yet**, so
nobody has proved that the callers meet these conditions. They are tested.

Four functions of the store have proofs, with every function they call:
`cache_open`, `cache_find`, `cache_drop` and `cache_clear`. They rely on an
invariant of the store:

- Records follow each other from the oldest to the newest position without
  overlap.
- The chain of a bucket goes from newer to older records and holds exactly the
  live records of that bucket.
- No two live records have the same key.
- The counts of keys, bytes and deadlines are exact.

An empty store has the invariant, and the other three functions keep it. After
`cache_drop` no live record has the key. Every other live record is still live,
with the same key, value and deadline, and no record is new. `cache_find`
returns the live record with the key. If there is none, or if its deadline has
passed, it returns `m.len()`, and an expired record is gone. The contracts do
not say what the log contains. **`cache_put`, eviction and the growth of the
table have no proof yet**, so nothing is proved about a whole request.
`core/tests/cache.c` checks the invariant between random commands.

- Strings: `GET`, `SET` with `NX`, `XX`, `GET`, `EX`, `PX`, `EXAT`, `PXAT` and
  `KEEPTTL`, `SETNX`, `SETEX`, `PSETEX`, `GETDEL`, `GETSET`, `MGET`, `MSET`,
  `INCR`, `DECR`, `INCRBY`, `DECRBY`, `APPEND`, `STRLEN`.
- Keys: `DEL`, `UNLINK`, `EXISTS`, `TOUCH`, `TYPE`, `EXPIRE`, `PEXPIRE`,
  `EXPIREAT`, `TTL`, `PTTL`, `PERSIST`, `DBSIZE`, `FLUSHDB`, `FLUSHALL`.
- Connections: `PING`, `ECHO`, `SELECT 0`, `QUIT`, and what `redis-cli` and
  `redis-benchmark` need from `CLIENT`, `CONFIG GET` and `COMMAND`. `HELLO` is
  refused, so clients stay on RESP2.

`cache_serve` answers one request. It returns the length of the reply and the
number of bytes it used.

- `(0, 0)` means wait. A header word says how many bytes the request needs at
  least, or how much room the reply needs. The store is unchanged.
- `(n, 0)` means send the reply and close: a protocol error or `QUIT`. Input
  that no further byte can make valid is an error at once.
- A request or a reply above the limit of the host gets an error.

The clock is a word in the store that the host sets, so the code itself reads
no clock. An expired key is absent at once. `cache_sweep` removes a bounded
number of expired records per call.

Records lie in a circular log. Each write first moves or drops some of the
oldest records, in proportion to its own size, so there is no separate
compaction pause. The index grows by one bucket per new key. When live data
reaches 7/8 of the memory, writes fail with the `OOM` error of Redis. With
`--evict` the server drops old keys that were not read recently instead. A key
and its value share one record of at most 1/64 of the memory.

Differences from Redis: inline commands accept quotes only around a whole
argument and no escapes, a bulk string must end in CRLF, and there is one
database.

[server.c](examples/server.c) is the socket host. It listens on the loopback
interface and has no authentication. [cache.c](tests/cache.c) compares the
store with a model under a simulated clock, and [cache.py](tests/cache.py)
compares every reply with a local `redis-server`.

### Surviving a crash

[log](examples/log.pel) and [restore](examples/restore.pel) keep the store on
disk. Pel code builds and checks every byte of the file. The host in
[durable.h](examples/durable.h) moves bytes, calls the system and reads the
length of a frame when it copies one to a new file.

The host relies on these assumptions about the file system, and on no others:

1. A write that is not synced yet can be lost in any part. After a crash each
   byte it covers holds the old or the new value, in any mixture and any order.
2. Bytes past the end of the last synced file can hold anything. The length can
   be any value between the lengths before and after the unsynced calls.
3. A successful sync makes the bytes and the length of the file durable. On
   macOS this is `fcntl(F_FULLFSYNC)`, because `fsync` there leaves the data in
   the cache of the drive. On Linux it is `fsync` for a new file and `fdatasync`
   for an append, which also makes the new length durable.
4. `rename` is atomic. After a crash the name leads to the old or the new file.
   A sync of the directory makes the new name durable.
5. Synced bytes do not change on their own, and the drive does not lie about a
   sync. After a failed sync nothing is known about the bytes it covered.
6. If only the process dies, the system still completes its writes or keeps
   them in memory for the next process.

The claim is: after a crash the recovered state equals the state after some
prefix of the commands, and the prefix contains every command whose reply
was sent. A command with several keys is in the prefix as a whole.

A log file has a 32 byte header and a sequence of frames. Integers are
little-endian 64-bit words.

| Part | Fields |
| --- | --- |
| header | `PELLOG1\n`, generation, length of the part that was synced before the file got its name, check |
| frame | length of the entries, sequence number, time in ms, entries, zeros up to a multiple of 8, check |
| entry | kind (1 byte), key length (4), value length (4), deadline (8), key, value |

An entry describes a change of the state, not a command: put, drop, new
deadline or clear. The functions of the cache write it when they make the
change, so a command cannot forget it. A key that expires or that `--evict`
drops gets an entry too, and so it does not come back after a restart. The check of a frame covers all its words and starts from the
check of the frame before it. The first one starts from the generation, so an old
frame that shows up in a reused block does not continue the log.

One frame holds the changes of all requests that the host read in one round. The
host writes it, syncs once and then sends the replies. If a write or a sync
fails, the process stops without a reply.

Recovery reads the header, takes the longest prefix of valid frames, applies
it and cuts the file there. Nothing expires while the log is applied, because
every removal has its own entry. The cache then goes on from the last recorded
time. It then writes the last frame
again and syncs the file and the directory before it answers any request. The
second write matters after a failed sync: the cache can hold a frame that the
disk does not have. A file whose prefix ends before the length in the header is
damaged, and the host refuses to start.

To shorten the log, a child process writes the live entries to a new file and
syncs it. The parent goes on with the old file, then copies the frames written in
the meantime, syncs the new file, renames it and syncs the directory. A crash
before the rename leaves the old file in place. A crash after it finds a
complete new file.

These functions have proofs about the machine code:

- `log_note` appends one entry and leaves the earlier ones alone.
- `log_seal` turns the waiting entries into a valid frame.
- `log_scan` returns the longest prefix of valid frames.
- `log_survives` states the link to the assumptions: if two files agree on the
  synced bytes, every frame that is valid in the first is valid in the second at
  the same place. With `log_scan`, recovery finds every synced frame.
- `log_open`, `log_head` and `log_last` write the header, read it and find
  the last frame.

`log_apply`, `log_replay` and `log_dump` have no proof yet, and neither has the
store below them. That the recovered table equals the state
of the prefix is tested, not proven. The host is C and is tested only.

The check is a 64-bit hash without a key. It is not a proof against every
corruption. A torn frame that happens to have the right check would be accepted.
For random damage the chance is about one in 2^64. Someone who can write
to the file can forge it.

[A test](tests/durable.c) runs the same host code on a simulated disk. It stops
a random run at every write, sync, rename and cut, builds the file from
arbitrary parts of the unsynced writes, recovers and compares every key, value
and deadline with the states before the crash. It also evicts keys, lets them
expire, turns the clock back, stops the process alone, fails syncs and crashes
again during recovery. It does not crash the two processes of a rewrite at
separate points.
[Another test](tests/durable.py) kills the real server under load. No test cuts
the power of a real machine.

```sh
server --port 6380 --log data/store.log --rewrite 64
```

`--rewrite` sets the size in MiB below which the log is never rewritten. Above
it, the host rewrites a log that has doubled.

The time of the cache never goes back while the server runs, even if the clock
of the machine does. After a restart it is at least the time of the last
recorded change. A clock that went back can therefore make a remaining time to
live longer, but a key that a client saw expire stays away.

[terms](examples/terms.pel) is the kernel of a proof checker for higher-order
logic. Types, terms, hypothesis lists, theorems and the evidence for each
step are nodes in one store. Equal nodes get the same number, so comparing
two terms compares two numbers. Old nodes never change.

- `term_admit` adds one node after checking it. For a theorem, the contract
  says that it follows from earlier theorems by one of 17 rules.
- `term_derive` abstracts a variable, replaces a bound index, checks the type
  of a bound index or substitutes several variables at once. It stores the
  result as evidence for `term_admit`.
- Both contracts keep the whole store well formed. A definition is a constant
  that contains its own body, so the kernel needs no name for it. The node of a
  new type also holds a number that the host chooses. The host must give each
  type name its own number: two names with one number and one theorem would be
  the same type.
- The answer `4294967295` means that the step was refused or a table was
  full. The contract does not promise that every valid step is accepted.

The table of nodes places a node near the nodes it was built from. A trace
mostly uses recent nodes, so most lookups stay in the cache. The hash only
affects speed: the contract does not depend on it.

The store keeps every theorem with its derivation, so it only grows. A
proof with 21 million steps needs about 3 GB.

The rules are stated in the source as specification functions. They are the
part to review: the proof shows that the machine code follows them, not that
the logic is consistent.

[checker](examples/checker/main.c) reads a proof trace and gives each step to
the kernel. It also expands arithmetic into kernel steps. The host is not
verified. It cannot make the kernel accept a wrong step, but it connects
names to nodes, so a wrong host could report a theorem under a wrong name.
[logic.trace](examples/checker/logic.trace) derives choice and infinity from
the kernel rules and comes first:

```sh
checker examples/checker/logic.trace base.holproof arm.holproof
```

[trace](examples/trace.pel) reads the text of a proof trace in one pass and
writes a table of numbers. Each line becomes its kind, its argument count and
its arguments. Names become numbers from a table that later files can share.

- A line has one space between words and ends with a newline. Words hold
  printable ASCII, numbers are below 4294967295, and each kind of line has a
  fixed argument pattern. The first line that breaks a rule is reported.
- This is stricter than `hol/check.py`, which ignores some surplus arguments
  and accepts other white space.
- If `trace_read` succeeds, the text starts with the header, ends with a
  newline and was read to its end. The table has one record per line, in
  order. Each record holds the kind of its line and the number of its
  arguments, and every number equals the digits in the text.
- A later call keeps the number and the letters of every earlier name.
- `trace_names` checks the names after `trace_read`. If it accepts, every name
  number in the table stands for the letters at its place in the text, no two
  numbers stand for the same letters, and the numbers of `bool`, `ind`, `fun`,
  `=` and `@` are the ones the checker uses.
- Neither function promises that every valid text is accepted.

[replay](examples/replay.pel) is the rest of the checker in Pel. `trace_check`
takes the table and does the work of `checker/main.c`: types, terms,
definitions, sealed and named theorems, every rule, evidence for
substitutions and the expansion of arithmetic. Its [host](examples/replay.c)
only maps files and memory and prints the counts.

- `trace_check` is proved as one linked image, together with every function it
  calls and its stack bound. The proof is split into pieces and needs up to
  2.9 GB of memory with one worker. The Go receiver checked it. No test repeats
  this whole proof yet.
- `test_checker_helpers_*` checks each function alone, in six parts, with stubs
  in place of the functions that change memory. A caller's proof uses only the
  contract of a stub, not its body. This is faster after an edit, but the code
  of a caller differs from the code in the image.
- `trace_check` says: if it accepts, it visited every record
  of the table, the store is well formed, and each reported number is a theorem
  node without hypotheses. In every file but the first its statement has no free
  variables.
- If it accepts, it also says what the statements mean. Every type and term
  line of the table has a node, and the node is what the line describes: the
  same variable, constant, application or abstraction over the nodes of the
  lines it refers to. A `theorem` or `lemma` line has one entry in the report,
  with its name and its theorem, and the conclusion of that theorem is the node
  of its term.
- A constant stands for one entry in a table of definitions. A `define` line
  says that the entry of its name is the node of its term. A `deftype` line
  says that its type comes from its name and its theorem and that its two
  constants belong to that type. A call never changes an earlier entry and only adds names that
  its file defines. The caller must start with zeroed memory.
- `told` in the source states this for one line. The code that builds the nodes
  is not trusted for it: a second pass compares every line with the store.
- The contract does not say that the names of two theorems differ, that a
  constant was defined before its first use, or what a `seal` line or a proof
  step does. The checker refuses the first two, without a proof.
- An audit of the contract found these open points. The program does what one
  expects in the first three, but the contract does not promise it:
  - `trace_check` does not promise to leave its inputs alone. The table, the
    names and the old nodes lie in memory that it may write.
  - The order of type parameters is not stated. The format sorts the parameters
    of a new type by name.
  - A result other than 0 and 1 is not excluded.
  - The relaxed mode of the first file is not tied to the first file. In this
    mode statements may have free variables and hidden names are visible. The
    host does not check that the first file is `logic.trace`: without it, your
    own file is read in this mode.
  - The contract does not say that the text is well formed. It does not compare
    the type of a constant with its definition, the number of arguments of a
    type with its declaration, or a defined type with an opaque one. It does not
    state that the body of a definition is closed, has no free variables and
    hides no type variable, or that `T`, `!` and the others have the standard
    definitions.
- The C host does not check that a file is smaller than 4 GiB. It maps the text,
  so the file must not change during the run.
- It does not promise to accept every valid trace. One known case is `INST` and
  `ABS` on a term about 400,000 levels deep, which needs more than the fixed
  work area.
- It uses less than 2048 bytes of stack for any input. Deep terms and long
  lists use a fixed area in the caller's memory. When that or a table is full,
  it refuses the step.
- A constant that only `logic.trace` defines is unknown in a later file until
  that file defines it in the same way. A later file cannot define a constant
  twice, end inside a block, or define only part of the standard logic.
- It accepts arithmetic beyond the depth limit of `hol/check.py`. It refuses
  unpaired arguments and some very large terms that `hol/check.py` accepts.

```sh
replay core/examples/checker/logic.trace base.holproof arm.holproof
```

A caller cannot import a contract with a specification function yet.

The body of a lemma can use `if` and `else` to call other lemmas in separate
cases. A private function can take up to 20 argument words. Slices must be
within the first 12.

General alias reasoning between dynamic offsets is outside this subset.
The compiler can reject valid programs outside its instruction, register
or proof limits.

## Stack frames

`stack N` after the result type lets the selected function and its helpers
use up to `N` bytes below the stack pointer. `N` is a multiple of 16.
Without this clause the image uses no stack.

The bound is part of the public contract. The caller must provide an aligned
stack pointer and `N` readable and writable bytes below it that do not
overlap any slice. The image may leave any values in those bytes. The contract
covers all other memory as before. A declaration states the same bound as its
implementation.

```
fn walk(t: &[u32], at: usize, left: usize) -> usize
    decreases left
{
    if at >= t.len() || left == 0 { return 0; }
    let a = walk(t, t[at] & 65535, left - 1);
    let b = walk(t, t[at] >> 16, left - 1);
    if a < b { return b + 1; }
    return a + 1;
}

fn height(t: &[u32]) -> usize
    stack 4096
{
    let n = walk(t, 0, 40);
    return n;
}
```

- A private function can call itself if it has a `decreases` clause. The
  measure is an expression over its parameters. The proof must show that it
  gets smaller in each call.
- The compiler adds up the frames along each chain of calls and rejects a
  bound that is too small. For a recursive function it multiplies the frame
  by the measure at the first call. If that measure is not a constant,
  the calling function needs its own `stack` clause, and the proof must show
  that the bound is large enough. Compilation alone checks neither this nor
  the measure.
- `let mut buf: [u8; 64];` at the start of a body reserves an array for the
  duration of the call. It can be read, written and passed like a mutable
  slice. Its initial contents are arbitrary. A loop that writes to an array
  forgets what other writable slices hold, as with any write, so its invariant
  must repeat the facts that are still needed. One frame holds at most 4080
  bytes. Parameters and arrays together use at most twelve words, two for
  each array.
- Two functions cannot call each other in turn.

[descent](examples/descent.pel) checks a JSON text by recursive descent. The
proof covers memory safety, termination and stack use. The contract does not
say which texts are valid. A native test compares its answers with
[json](examples/json.pel).

[cover](examples/cover.pel) walks a table of terms with two recursive
functions. Its contract gives the exact answer: every type variable of one
term occurs in another. It follows at most 200 levels.

## Several functions in one file

A file can hold several `pub fn`. They share constants, specification
functions, lemmas and private functions. Name the one to check:

```sh
python3 -IB core/verify.py core/examples/store.pel --function store_get
```

`pel-core select FILE NAME DIR` writes the chosen function with only the
declarations it uses. Line numbers stay the same unless the file uses
another one. The result is an
ordinary source file, so a recipient reads and checks the contract of
that function alone. One public function can call another.

`use store;` at the top of a file makes the declarations of `store.pel` in
the same directory available. `select` puts the used declarations in front
of the chosen function, so the result is still one file. A used file can use
other files, but not in a circle. `verify.py` finds them all. `select` takes
their paths in the order a reader meets them, each file before the files it
uses.

A name means the declaration of its own file first, then one of a file it uses
directly. So a private helper or constant never clashes with a name of another
file. If two used files have the name, the public function wins, and otherwise
the call is refused. In the combined text the compiler renames a hidden twin,
for example to `step_in_store`. The proof covers the combined text.

## System calls

A function that acts on the system says so with `with io`:

```pel
fn load(file: usize, room: &mut [u8]) -> (usize, usize) with io
```

A function without `with io` cannot call one that has it. So pure functions
stay pure, and a reader sees the difference in the signature.

`verify.py` proves such programs on Linux and on macOS. The proof covers the
bytes of the program, with the call instructions in them. It says, for every
sequence of answers that the contracts of the calls allow:

- The program makes only calls that the system file lists, with arguments that
  satisfy their `requires`.
- It always reaches its next call or its end. It never faults or runs forever
  between two calls.
- When it returns, its own `ensures` holds.

A `stack` bound works as for other functions: the program uses at most that many
bytes below its entry stack pointer.

It does not say that the program ends if the kernel answers forever, for
example with interruptions.

`verify.py` also proves that the contracts of the calls fit together: every
legal call has an answer without an error that satisfies all contracts that
match the call. So a contract that no answer satisfies is refused, and so are
two contracts for the same call that contradict each other. The proof tries
simple answers: small values, values named in the contract, unchanged or
zeroed slices. A contract that needs a cleverer answer is refused as well.

A system call is a function with a contract and no body:

```pel
system fn read(file: usize, buf: &mut [u8]) -> (usize, usize) with io
    ensures result.0 <= buf.len(), result.1 != 0 ==> result.0 == 0,
        forall j in result.0..buf.len(): buf[j] == old(buf[j])
    = linux 63(file, buf, buf.len());
```

The last line names the kernel, the call number and the words in order. A
slice name is its address, `buf.len()` its length. A call takes at most six
words. The contract is an assumption about the kernel, so review it.

Every call returns a value and an error number. The error is 0 when the call
worked, on Linux and on macOS. The value can be smaller than asked for. The
compiler refuses a program that names no variable for the error, never uses
it, or drops the result of an `io` function. The caller must handle short
reads, short writes and interrupted calls. [json_check](examples/json_check.pel)
shows such loops.

### The history of calls

The contract of an `io` function can name what was read and written. The system
file declares the names and says in the contract of each call how they change:

```pel
system io {
    input: [u8], got: usize, ended: usize,
    output: [u8], sent: usize,
    faults: usize,
}
```

- `io.input[0..io.got]` holds the bytes that `read` returned in this run, in
  order, from any descriptor. `io.ended` is 1 if the last `read` that had room
  and did not fail found the end.
- `io.output[0..io.sent]` holds the bytes that `write` moved to descriptor 1.
  After `write_at` or `send` to descriptor 1 nothing is known about `io.sent`.
- `io.faults` counts the calls that failed, except interrupted ones, and the
  calls of `write` that took no byte.

A number that the contract of a call does not name stays the same. The names
exist only in contracts, invariants, assertions and lemma calls. They cost
nothing at run time. `old(io.got)` is the value at the entry of the function.

A public function states where its history starts, for example
`requires io.got == 0`. The `requires` of a public function can say nothing else about the history: any
other condition would limit what the kernel may answer.

If a system call that the program uses names the history in its `requires`, the
history is always kept, and the program has to prove the condition.

```pel
fn read_all(file: usize, room: &mut [u8]) -> (usize, usize) with io
    ensures result.0 <= room.len(), io.got == old(io.got) + result.0,
        forall j in 0..result.0: room[j] == io.input[old(io.got) + j],
        result.1 == 0 && result.0 < room.len() ==> io.ended == 1
```

[json_check](examples/json_check.pel) has a complete contract of this kind:

- Status 0: the input was read to its end, all its bytes together are valid
  JSON, and `valid` with a line end was written to standard output.
- Status 1: the same with invalid JSON and `invalid`.
- Status 2: a call failed, or the input does not fit into the room, or it nests
  deeper than 61 levels. An input that fills the room exactly counts as too
  large.
- In all cases the output is a beginning of the right word for the input. It
  is empty unless the whole input was read.

Interrupted calls are repeated and are not failures. The contract does not say
which file was read: contracts cannot name the path of an open call yet.

### Loops, files and commands

`loop { ... }` repeats until `break` or `return`. It has no measure, so every
round must make a system call. The compiler refuses a round that can make none.
It fits calls that can be interrupted without end, and servers. A `while` loop
whose every round makes a system call needs no other progress either.

[system/linux.pel](system/linux.pel) and [system/macos.pel](system/macos.pel)
declare the same functions for both kernels. A program says `use system;`.
The builder supplies the right file and writes a command:

```sh
python3 -IB core/program.py core/examples/json_check.pel json_check --out json_check
./json_check data.json
```

`--system linux` or `--system macos` selects the kernel. The Linux result is a
static file without a C library. The macOS result links the system start code.
The function takes the command line as `&[u8]`, each argument followed by a
zero byte. Up to three `&mut` slices of numbers follow. They are separate
zeroed memory of 16 MiB each, or `--room NAME=BYTES`. The start code reserves
them with `mmap`, so unused pages cost nothing. The result is the exit status.

These points are assumed, not proven:

- The kernel follows the contracts in the system file. That they do not
  contradict each other is proven; that they describe the real kernel is not.
- A call changes only its result registers, the flags and the slices that its
  contract names as `&mut`.
- The call instruction itself behaves as `core/proof/effects.thy` states: the
  processor model has no such instruction. Linux returns the value or a negated
  error below 4096 in `x0` and keeps all other registers. macOS sets the carry
  flag for an error and can also change `x1`.
- A failed call leaves its slices unchanged. The contracts of `read` and
  `receive` say so.
- The kernel does not change the program code or any memory that the program
  cannot write.
- The claim counts calls down from any start number in register 1000 of the
  model and stops when it reaches zero. The processor has no such register, and
  no instruction of the model can name it. That the claim therefore covers every
  finite beginning of a run is an argument, not a theorem.
- The history uses registers 41 to 63 of the model in the same way. `io.input`
  and `io.output` are parts of the model memory that the program may neither
  read nor write. They hold their bytes from the start, and the kernel gives
  only answers that agree with them. The claim holds for all contents and all
  lengths. So it holds for the bytes that a real run moves, as long as they fit
  into the free addresses. This too is an argument, not a theorem.
- No signal handler, thread or shared mapping changes the memory.
- The kernel does not change a slice after the call that named it returned.
- The start code passes the arguments and rooms as described. It relies on the
  kernel to store the argument strings one after another.

A native test runs the command against the real kernel. It also replaces each
call by a simulated kernel with short transfers, interruptions and errors.

[notes](examples/notes.pel) is a second command. It keeps lines in a log file:

```sh
python3 -IB core/program.py core/examples/notes.pel notes --room stage=33554432 --out notes
printf 'first\nsecond\n' | ./notes notes.log
```

It prints the notes in the file, then appends each input line. It prints the
number of a note only after the note is synced. [disk](examples/disk.pel)
creates the file under another name, syncs it, renames it and syncs the
folder. After a crash it finds the last complete frame, writes it again, cuts
the rest and syncs. A lock keeps a second program out. On macOS the sync call
is `F_FULLFSYNC`.

A test stops this program at each write, sync, rename and cut, with power loss
or without, and with failed syncs. After every restart the confirmed notes are
there, unchanged and in order. The test found each protection it removed,
except the cut of a damaged tail. `test_notes_tail` covers that one: a torn note
can contain the bytes of a valid frame, and without the cut the next note can
make this frame valid. Then a note appears that nobody entered. The simulated
disk is a model, not a real one.

[serve](examples/serve.pel) is the cache server without a C host. It uses the
same `cache_serve`, the same log format and `poll`:

```sh
python3 -IB core/program.py core/examples/serve.pel serve --out serve \
  --room table=268435456 --room memory=1073741824 --room area=1073741824
./serve 6380 cache.log 64
```

The arguments are the port, the log file and the size in MiB at which the log
is rewritten. Without a file the server keeps data in memory only. It differs
from the C host in these points:

- It rewrites the log in place of serving, not in a child process. Clients
  wait during a rewrite.
- Each client has two buffers of 64 KiB. Two clients at a time can borrow
  buffers of an eighth of `area`. Others wait for them.
- It does not read a monotonic clock, only the real time. Time in the cache
  still never goes back.
- It has no option for eviction.

It gives the same replies as Redis in the comparison test and keeps every
confirmed command when it is killed. Power loss during a log rewrite is not
simulated for this program. `MSG_NOSIGNAL` needs a recent macOS.

## Trust boundary

The local parser and elaborator translate the chosen contract into logic.
When supplied with source they also select the typed reference and generate
safety obligations. Review the generated `reference.thy` and `demands.thy`
when evaluating that translation. The proof checks a witness for the input
conditions, the generated obligations, and the public laws on the same
final state as the exact computation. The machine proof starts from the
bytes. The [execution lemmas](proof/execution.thy) relate execution inside the image to
instruction fetch from memory, including return, preserved registers and
the memory frame. Loop proofs establish progress and record the sequence of
reachable states. They use the same transition rules for fixed and variable
strides.
A failed proof ends the request.

The result depends on the chosen definitions, the machine model and the
independent checker. Linked verification compares the function's bytes in
the file. The loader, calling convention, host code and OS remain assumptions.
The append policy assumes truthful progress and synchronization results for
one log. It establishes ordering, with no guarantee of eventual success or
power-loss durability.
