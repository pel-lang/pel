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
use up to twenty words in declaration order, or twelve `with io`. The result is in
x0. Enum
tags start at zero in declaration order. A `bool` has two values, `false`
and `true`, encoded as 0 and 1. Arithmetic requires a numeric type.

The C calling convention leaves the upper bits of a narrow argument
undefined. The entry code of a public function clears them: 32, 48 or 56
bits, one instruction for each narrow argument. The contract describes the
low bits, so every caller that follows the convention is covered. A `bool` or
an enum uses the low 8 bits. They must hold a valid value: this is a
precondition, as in C and Rust. A narrow result is extended with zeros to all
of x0, which is more than C asks for. An image from elsewhere must start with
the same entry code. A separately proved caller and a public function with
`io` take their numbers as `usize`.

C passes the first eight words in registers and the others on its stack. The entry
code loads them from there, one or two instructions for each word.

- From the ninth word on a number must be `usize` or `u64`. macOS and Linux place
  narrow numbers differently.
- A slice is two arguments, address and length, never one struct. The caller needs the
  prototype: without it C passes other values.
- **The claim has three more conditions:** the stack pointer is a multiple of 16, the
  words are bytes in the address space, and the function may read exactly these
  `8 * (words - 8)` bytes. The values are those in memory at the call.
- No proof yet if one of the first eight words is a narrow number. A separately proved
  caller cannot call such a function.

Shared slices may overlap. A mutable slice must be disjoint from every
other argument's bytes. Two ranges of one buffer in a call must not
overlap if one of them is written. The proof accepts either order. Between
two written ranges it must know which one lies first. Empty slices own no
bytes. A call preserves all memory outside its mutable slices. Within a
mutable slice, specify any contents the caller needs to preserve.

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

A name can be bound again. The new binding counts from the next statement to the
end of its block, and `let old = a;` and `let result = b;` are ordinary names
too. In a contract, an invariant and an assertion, `old(x)` still means the value
at entry. `requires` and `decreases` stand in either order. A loop condition can
start with any part. One part joined with `&&`, such as `i < n`, must show the
progress of the loop, and it is tested first.

```
while !found && i < s.len() { found = s[i] == x; i = i + 1; }
```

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
`a.wrapping_add(b)`, `a.wrapping_sub(b)` and `a.wrapping_mul(b)` keep the low
64 bits of the result. `a.add_high(b)` is the carry of `a + b`, 0 or 1, so a sum
of 128 bits is `low.wrapping_add(x)` and `high + low.add_high(x)`.
`!x` flips all 64 bits, also for a small type: `!x as u8` keeps eight of them.
`x.swap_bytes()` reverses the eight bytes. A contract can use the same operators,
[also for numbers above 2^64](#specification-functions).
[space](examples/space.pel) classifies white space with a bit mask. `//` starts
a comment.

`x.leading_zeros()` and `x.trailing_zeros()` count zero bits from either end
and give 64 for zero. They work in code only. If a proof knows that the count
is at least 8, 16 and so on, it knows that the low bytes of `x` are zero.

## Signed integers

`i64` is the signed number, and `i8`, `i16` and `i32` are its small types for
variables, slices and struct fields. Arithmetic uses 64 bits, as with unsigned
numbers, and a value for a small type must be proved to fit.

```
fn change(from: i32, to: i32) -> i64
    ensures result == to - from
{
    return to - from;
}
```

`a + b`, `a - b`, `a * b`, `-a`, `a / b` and `a % b` need a proof that the
result fits in `i64`, and `/` and `%` need a divisor that is not zero. They round
towards zero, as in Rust and C. `a >> k` rounds down. `wrapping_add`,
`wrapping_sub` and `wrapping_mul` drop the upper bits and need no proof. `<<`,
`&`, `|`, `^` and `!` work on the 64 bits.

`x as u64` and `n as i64` keep the bits, and `x as i32` keeps the low 32 bits
with their sign. `let n: u64 = x;` keeps the value and needs a proof that it
fits. An operation or comparison between a signed and an unsigned number is an
error, so convert one of them: `x >= 0 && x as usize < s.len()`. A literal such
as `5` works with both kinds. `const LOW: i64 = -500;` is a signed constant.

In a contract a sum, difference or multiple of signed values is an exact integer
without a limit, so `result == a + b` says that nothing wrapped. Such a sum can
only be compared. This differs from unsigned numbers, where `a - b` in a contract
is a difference of natural numbers and never below zero. A contract multiplies
signed values only by a constant.

The exact sum of a slice needs two specification functions, one for the positive
values and one for the sizes of the negative ones, because a specification
function returns a word. [signed](tests/signed.pel) has such a sum.

The proof sees a signed value as its 64-bit word. The claim compares words with
`up`, which adds 2^63 modulo 2^64 and so turns signed order into the order of
natural numbers. A constant beside `up` is already shifted this way. In C an
exported function takes and returns `int64_t` for every signed type, also for
`i32`, because C leaves the upper half of a register undefined for `int32_t`.

## Slices of wider elements

A slice can hold `u8`, `u16`, `u32`, `u64` or signed elements in
little-endian order.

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

## Layouts

A `layout` names the parts of a byte slice, such as a page of a file or the
header of a packet.

```
layout Page {
    check: u32, number: u32, stamp: u32,
    kind: u8, level: u8, count: u16,
    child: u64 at 24,
}

fn grow(area: &mut [u8], p: usize) -> usize
    requires p <= 65536, p + Page::SIZE <= area.len(), Page::at(area, p).count < 1000
    ensures Page::at(area, p).count == old(Page::at(area, p).count) + 1,
        Page::at(area, p).child == old(Page::at(area, p).child)
{
    let page = Page::at(area, p);
    page.count = page.count + 1;
    return 0;
}
```

The fields stand in order without gaps, in little-endian order, with the types
`u8`, `u16`, `u32` and `u64`. `at 24` leaves a gap before a field. A field that
starts before the end of the one above it is an error.

`Page::at(area, p)` is a view of `area` from `p` on, and `Page::at(area)` starts
at 0. A view is only a name. It is not a value, so it cannot be passed to a
function or stored. `let page = Page::at(area, p);` keeps the place: a later
change of `p` does not move it. `Page::SIZE` is the end of the last field and
`Page::count` the offset of a field.

`page.count` stands for `area.read_u16_le(p + 14)`, in code and in contracts,
and `page.count = n;` for the write. The compiler replaces it before anything
else, so a layout costs no instruction, and the statement that a receiver
checks contains the reads. The layout itself needs no trust. Each use has the
duty of its read, and a failed one is reported as
`Page.count needs p + 16 <= area.len()`. A duty like
`p + Page::SIZE <= area.len()` covers all fields.

A layout with a type names the cells of a wider slice, such as the state of a
program. Each field is one cell, and `[16]` is a block of 16. Places and offsets
count cells.

```
layout State: u64 { file, mode, pages, kept: [16], now, path: [32] at 64 }

fn next(t: &mut [u64]) -> usize
    requires t.len() >= State::SIZE, State::at(t).now < 1000
    ensures State::at(t).now == old(State::at(t).now) + 1
{
    let state = State::at(t);
    state.now = state.now + 1;
    return 0;
}
```

A block has no value. `t[State::path + i]` is one of its cells, and `path: [6]`
in a layout of bytes is six bytes. The bounds of a block are not checked, only
those of the slice.

`u16be`, `u32be` and `u64be` are fields with the high byte first, the order of
network protocols.

```
layout Segment { source: u16be, target: u16be, position: u32be }

fn answer(p: &mut [u8], at: usize, port: usize) -> usize
    requires at <= 1000, at + Segment::SIZE <= p.len(), port < 65536
    ensures Segment::at(p, at).target == port, result == old(Segment::at(p, at).position),
        Segment::at(p, at).position == result
{
    let head = Segment::at(p, at);
    head.target = port;
    return head.position;
}
```

Such a field is the little-endian read with its bytes swapped,
`p.read_u16_le(at + 2).swap_bytes() >> 48`. This takes two instructions more. A
write asks that the number fits, as other writes do. The proof knows that a
field has the number that was written. It does not relate the field to its single
bytes.

A field is read again at each use. Two views may share bytes, also of
different layouts, and the compiler does not warn about it. After a write
through one, the other shows the new number. To keep the old one, bind it with
`let` before the write.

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

## Vectors

A vector holds 16 bytes as lanes of the same size and lives in a register: `u8x16`,
`u16x8`, `u32x4` or `u64x2`.

```pel
let limit = u32x4::splat(most);
while n - i >= 4 {
    let keep = key.read_u32x4(i).lt(limit);
    total = total + (price.read_u32x4(i) & keep).sum();
    i = i + 4;
}
```

| Operation | Meaning |
| --- | --- |
| `u32x4::splat(x)` | `x` in every lane |
| `s.read_u32x4(i)`, `s.write_u32x4(i, v)` | 16 bytes from element `i` on, at any alignment; also on byte slices |
| `v[k]` | one lane as a number, `k` is a constant |
| `wrapping_add`, `wrapping_sub`, `wrapping_mul` | lane by lane, modulo the size of a lane |
| `&`, `\|`, `^`, `v << k`, `v >> k` | lane by lane, `k` is a constant |
| `min`, `max` | lane by lane |
| `eq`, `lt`, `le`, `gt`, `ge` | a mask: all bits of a lane are 1 where it is true, else 0 |
| `mask.select(a, b)` | bits of `a` where the mask is 1, else of `b` |
| `v.sum()`, `v.largest()` | the exact sum and the largest of all lanes, as a number |

The second operand can be a number, then every lane uses it. `u64x2` has no
`wrapping_mul`, `min`, `max`, `sum` and `largest`, because the processor has none. A
multiplication followed by an addition becomes one instruction.

- **Only sums of `u32x4` have a proof.** A function whose vectors are only read, added
  with `wrapping_add` and written, all `u32x4` and within one turn of a loop, is proved
  like the same loop on four elements. `compile` accepts every other use of vectors too,
  but every command that would claim a proof stops with "no proof is available yet for
  vectors", also if only a helper uses them. Without a proof nobody has checked that a
  read stays inside its slice.
- A specification cannot use vectors. State it about elements.
- Only an `inline fn` can take or return vectors. A struct can hold them.
- At most 24 vectors can be alive at once. The compiler reports an error instead of
  moving some to the stack.
- The processor must not be in streaming mode (`PSTATE.SM` is 0), as in every normal
  thread.

## Threads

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
  library function. Only a program that [program.py](program.py) builds has the start
  code for threads.
- **A function with one block can be proved**, for example those in
  [sums_apart](tests/sums_apart.pel) and [pieces](tests/pieces.pel). The claim covers the exact bytes, all orders in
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
  [seat](proof/threads/seat.thy)): nobody writes to the code. All functions need this,
  here it holds for the other threads too. The room lies apart from the code and begins
  at a multiple of 16. No word in it that starts or ends a part holds a number that this
  call will use. The start code gives a new room of zeros.
- Assumed, not proven: `clone` and `futex` on Linux, `pthread_create` and `pthread_join`
  on macOS start a thread at most once and wait until it has ended. The start code gives
  the thread its stack, its number and its entry. It changes no register that a function
  keeps and uses at most 8 KiB of the caller's stack. The processor follows the order
  that the model allows for `ldapr` and `stlr`. It needs `ldapr` (Armv8.3).

[team](examples/team.pel) adds numbers and multiplies matrices with as many threads as
you ask for, and compares the result with that of one thread:

```sh
python3 core/program.py core/examples/team.pel team --out team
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

Two limits: in a loop condition a part such as `i < n` stands before the first
call, and no call in it can write. Specifications cannot call
functions. When a call on the right of `&&` or `||` writes, the proof keeps
less about the outcome of the condition.

## Comparisons as values

A comparison, also joined with `&&`, `||` and `!`, is a value of type `bool`
in a `let`, an assignment, an argument, a field and a result with several
values.

```
let there = i < s.len() && s[i] == x;
let good = check(a < b, n);
return (n > 0, n);
```

The right side of `&&` and `||` runs only if it decides, so `s[i]` above is in
range. In a condition, comparisons in parentheses can be compared:
`if (a < b) == (b < c)`. A `bool` is not a number; `choose(a < b, 1, 0)` gives
one.

## A program without a proof

A program that is not proved yet can test its own rules while it runs:

```sh
python3 -IB core/program.py core/examples/regex_tool.pel lines --checks --out lines
```

Each index, range, sum, difference, product, division, shift, narrow value and
pair of slices in a call is tested before it is used. The first broken rule
ends the program with status 134 and names the line:

```
line 731: a sum overflows
line 290: the precondition in line 182 of digits.pel is false
line 48: the postcondition in line 41 is false
```

The conditions of `requires`, `ensures`, assertions and invariants are tested
too if they consist of numbers that the program has at hand. The build lists the
others: those with `forall`, a specification function or an element that is not read
before. It does not test that loops end.

This finds mistakes, it proves nothing. A program with these tests needs 1.3 to
3 times the processor time (the cache server 1.3 to 2.3, unpacking LZ4 3.1) and
is about 3 times as large. The command without `--checks` gives the same program
as before.

A program without a proof can keep the tests in daily use where a wrong read or
write would be worse than a stop. A failed test ends the whole program, so a
server closes all its connections and needs something that starts it again.

In a C program, `pel-core compile-checked SOURCE FOLDER` writes `body.bin`, and
[checks.c](checks.c) prints the message.

The test suite runs programs without a proof twice, with these tests and
without. `@unproved` in [verification.py](tests/verification.py) does it.

## Constant expressions

A constant can use the constants before it: `const NEXT: usize = BASE + 2 * 32;`
or `const MASK: usize = (1 << 12) - 1;`. Array lengths, table values and `stack`
bounds take the same expressions. The compiler refuses a result below zero or
above 64 bits, a division by zero and a shift by 64 or more.

A constant has the type of any scalar: `const TOP: u8 = 255;`,
`const FAST: bool = true;`, `const FIRST: Side = Side::Left;`. The value must fit
the type.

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

A byte string can also be the argument for a shared slice of bytes:
`write_all(ERRORS, b"cannot read\n")`. The compiler puts all such texts of a
file into one hidden table and passes a part of it.

The table lies in the image after the code, so the claim about exact bytes
covers its values. The code finds it with `adr` and copies nothing. The claim
for such a function has one more assumption: the image is readable as data
(`readable_image` in [tables](proof/tables.thy)). Functions without a table
keep the old claim.

A function forms the address of a table itself, where it reads it. So a table takes
no argument word, no room in a call and no register over a call, and a program can use
as many as it needs, as long as the whole image stays below 1 MB. An interface file
cannot offer a function that uses a table yet.

## Specification functions

A `spec fn` describes a value for contracts and invariants. It has no
machine code. Its numbers are natural numbers without a width, in every
contract, invariant and lemma. There are three groups of operators:

| Operator | Takes | Example for `x` = 2^64 + 5 |
| --- | --- | --- |
| `+ - * / % >>` and comparisons | the number as it is; `x >> n` is `x / 2^n` | `x >> 1` is 2^63 + 2 |
| `x << n` | both numbers as they are, for every `n`; it is `x * 2^n % 2^64` | `x << 1` is 10 |
| every other operator, method and conversion | the low 64 bits, then the same as in code | `x as u64` and `x.wrapping_add(0)` are 5 |

A signed value is always a word. In a contract `x - y` counts as 0 if `y` is
larger, and so do `x / 0` and `x % 0`. The prover does not use these three
values, so a claim about them needs a condition such as `y <= x`. Code is
different: there each of them is refused.

```
spec fn total(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
}
```

It can use slices, scalars, enums, `let`, `if` and other specification
functions defined before it. A recursive function starts with
`if n == 0` and calls itself with `n - 1`. Reading past a slice or
subtracting below zero gives an unspecified value.

The body of a `bool` is a condition with `&&`, `||`, `!`, `==>` and
`if a { b } else { c }`. Clauses take the same. All of them can stand in
parentheses.

A loop states what it keeps true with `invariant`. The compiler checks
each clause at entry and on every back edge. A clause can use `forall`
and `==>`. [checksum](examples/checksum.pel) sums a slice.
[quoted](examples/quoted.pel) follows a state machine with escapes. A
declaration carries the specification functions it uses, so a recipient
can accept another implementation of the same contract.

In a `for` loop, `ensures` states what one turn leaves:

```
for i in 0..n
    ensures out[i] == f(a[i])
{
    out[i] = g(a[i]);
}
```

After the loop `forall j in 0..n: out[j] == f(a[j])` is known. The clause stands for the
invariant `forall j in 0..i: out[j] == f(a[j])`, so a later turn must not change what an
earlier one left. It takes no `forall`, and the loop cannot leave with `break`. A block of
[threads](#threads) takes the same clause, so the text stays when a loop becomes a block.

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

`induction n` proves the case `0` and the step from `n` to `n + 1`. With
several `ensures` clauses, each step may use all clauses for the smaller
`n`. An element of a `&[u8]` is at most 255 in a lemma too. A
lemma can call the lemmas before it, also over a range with
`forall j in a..b: name(...)`. Lemmas are left out of the selected
contract.

A lemma that no function uses, directly or through other lemmas, is not
proved. `verify.py` names such lemmas in a note, because a false one would
otherwise stay unseen. With `--lemmas` it also proves all lemmas of the file.
A lemma that is used by other functions than the chosen one is proved with
those, and gets no note.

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
`Deep` when a 62nd level opens, also if the text is not valid. It does not
check UTF-8 and accepts an escaped surrogate without its partner, as the
grammar of RFC 8259 does. A byte order mark is an error. Two constant tables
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
for two views with equal bytes in the part it reads. A read that depends on
a test, such as `if q >= 3 { s[q - 3] } else { 0 }`, must stay inside the
slice only where the test holds.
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

A private function takes up to twenty argument words, where a slice counts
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
compiler keeps values in vector registers, first those that a loop only
reads, last the variables that change in each round. Constants and values
bound before a loop are computed once before it, unless a register is
missing there or the loop calls a function. A [stack bound](#stack-frames)
allows more live values, recursion and local arrays. With such a bound the
compiler uses the stack before the vector registers, because the way there and
back takes 2.75 cycles on an M4 Pro, and 10 through a vector register. If the
bound is too small for that, the vector registers come first. They also come first
for a value that only waits while other functions run. [packet](examples/packet.pel) builds a message with two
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
stays inside its slices, never overflows and always ends. If the code is `Ok`,
the text is valid JSON and the tape represents it: `represents(tape, out, text,
number)`, as [value](examples/value.pel) defines it. If it is `Invalid`, the text is
not valid JSON. If it is `Full`, the text is not valid or the tape is shorter than
the text plus 200 words. If it is `Range`, the number at that place is too large for
a double. In short: **if `json_read` says `Ok`, the tape holds the value of the
text, and if it does not, the reason that it gives is right.** What this does not
cover is listed below. All of it is tested as well, against the JSONTestSuite and
against Python on random and changed documents.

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
| `"` | string that stands in the text as it is | bytes | offset in the text |
| `s` | string copied to `out` | bytes | offset of the decoded bytes in `out` |
| `[` `{` | array, object | elements, pairs | word after its last value |

- A string with escapes always has the tag `s`. A string without them can have it
  too, for example `"é"`.
- `Ok` comes with the length of the tape. `Invalid` comes with the place of the
  error. The text must be UTF-8, and an escaped surrogate needs its partner.
  This is stricter than the grammar of RFC 8259, which allows a lone surrogate.
  A byte order mark is an error.
- `Range` means that a number is too large for a double. The parser never turns
  it into an infinity. It stops there, so the rest of the text may be invalid.
  A number too small for a double becomes the nearest one, which can be zero.
- `-0` is the integer 0 and loses its sign. `-0.0` is a double and keeps it.
- `Full` means that the tape is too short. For a valid text of `n` bytes,
  `n + 200` words are enough. With that size, `Full` means that the text is not
  valid. `out` needs `n` bytes. There is no limit on depth.

[get](examples/get.pel) is a program that uses the tape:
`json_get FILE KEY KEY ...` prints the value that stands under these keys.

```
python3 -IB core/program.py core/examples/get.pel json_get --out json_get \
    --room tape=134221824 --room out=16777216 --room room=16777216
printf '%s' '{"user":{"name":"Zo\u00eb","age":41}}' > user.json
./json_get user.json user name      # Zoë
./json_get user.json user age       # 41
./json_get user.json user mail      # nothing, status 1
```

These sizes are enough for a file below 16 MiB: `tape` needs eight bytes for each
byte of the file and 1,600 more.

It reads the file, calls `json_read` and follows the keys with `find` from
[find](examples/find.pel). Its contract speaks only about the bytes that were read,
the arguments and the output, and has no condition on the tape. **If
`json_get` ends with status 0, the output is the value under the keys.** That the
bytes come from the named file is not part of the contract. The start code and the
program file that `program.py` puts around `json_get` are tested, not proved.

| Status | What the contract says |
| --- | --- |
| 0 | the text is valid, and the output is the value under the keys and a line end |
| 1 | the text is valid, and there is no value under the keys. An array has no keys |
| 2 | the value is an array, an object, a number with a fraction or an exponent, or an integer beyond 64 bits |
| 3 | the text is not valid JSON |
| 4 | a system call failed, the file is missing or too long, or no file is named |
| 5 | the text has a number that is too large for a double |

- **What it does not do:** it prints no list, no object, no number with a fraction or
  an exponent and no integer beyond 64 bits. It cannot reach an element of a list.
- Without keys the value is the whole text: `7` gives `7`, `{}` gives status 2.
- With status 4 the output can be cut off, if a write failed. A text that is too
  long gives no output.
- A string is printed decoded, without quotes, also if it has escapes. The output
  can hold a line end or a zero byte if the string does. Integers are printed in
  decimal, `-0` as `0`.
- **Of two equal keys the last one counts**: `{"a":1,"a":2}` gives 2 for `a`. RFC
  8259 leaves this open. JavaScript, Python and Go do the same, yyjson and
  simdjson take the first one.
- Keys are compared decoded and byte by byte, so `{"\u0061":1}` has the key `a`,
  but the two ways to write `é` in Unicode differ. Each key is an argument of its
  own, so a key can hold a dot.
- `find(tape, out, text, entry, key)` returns `Value` and the entry of the value,
  `Missing`, or `NoObject` if there is no object at `entry`. The caller has to keep
  `represents`: tape, `out` and text are as `json_read` left them. The code does
  not check this. With another tape there is no memory safety either.
- `find` always looks at all keys of the object and jumps over the values. In
  twitter.json one call takes 20 to 30 ns for a tweet with 24 keys, where
  `json_read` takes about 2,000 ns for the tweet (Apple M4 Pro). Ten fields are ten
  such walks.
- [members](examples/members.pel) holds the words of the contract, `member`, `spells`
  and `bearer`, and the lemmas about the walk from key to key.

[value](examples/value.pel) states what the text and the tape mean, without any
code of the parser.

- `state` follows RFC 8259 byte by byte, with the open arrays and objects and
  the position inside a string or number. It also checks UTF-8 and pairs of
  escaped surrogates. `valid` says that the whole text is one JSON value.
- `starts` marks the first byte of each value and key. `count` numbers them, so
  the entry of a value on the tape follows from its place in the text.
- `decimal`, `letter` and `members` describe integers, decoded strings and the
  number of elements. Keys that occur twice are both kept, in order.
- `same` compares one value of the text with its entry on the tape. A tape
  represents a text if this holds for every value.
- `same_double` says that a double is the nearest one to the exact decimal, ties
  to even. It uses integers only. `huge` says that a number exceeds the range.

The contract of `json_read`, with `(reply, place)` as its result:

```
reply == Ok ==> place <= tape.len() && represents(tape, out, s, place)
reply == Invalid ==> valid(s) == false
reply == Range ==> too_large(s, place)
reply == Full ==> too_short(tape, s)
```

A receiver of the program reads it in this form. `r 0` and `r 1` are the address and
length of `tape`, `r 2` and `r 3` of `out`, `r 4` and `r 5` of the text. `h` is the
memory before the call and `after` the memory after it.

```
(answer = 0) ==> spec_represents after (r 0) (r 1) after (r 2) (r 3) h (r 4) (r 5) answer1 = 1
(answer = 1) ==> spec_valid h (r 4) (r 5) = 0
(answer = 2) ==> spec_too_large h (r 4) (r 5) answer1 = 1
(answer = 3) ==> spec_too_short after (r 0) (r 1) h (r 4) (r 5) = 1
```

The claim holds no function names. It is about the whole machine code of
`json_read` with everything it calls, not about a smaller entry function.

Each answer occurs. `test_json_answers` runs these four cases and evaluates the
contract on the result:

| Text | Tape | Answer | Place | Meaning |
| --- | --- | --- | --- | --- |
| `[1, 2.5]` | `text.len() + 200` | `Ok` | 8 | the tape holds the array, 1 and 2.5 |
| `[1,]` | `text.len() + 200` | `Invalid` | 3 | not a JSON text |
| `[1e400]` | `text.len() + 200` | `Range` | 1 | the number at byte 1 is too large |
| `[1, 2.5]` | `text.len() + 20` | `Full` | 0 | the tape is too short |

`represents` says that the text is valid and that every value is on the tape, with
the nearest double for each number that is not stored as an integer. The limits of
the contract:

- The caller has to keep the conditions: `out` is at least as long as the text, the
  three slices do not overlap, and lengths are below 2^48. The machine code does not
  check them.
- The claim is about the bytes of the machine code in the model of the processor. It
  assumes what [the trust boundary](#trust-boundary) lists: that the model is right,
  and the loader, the host code and the operating system.
- For the tag `D` the tape holds the nearest double, so digits of the integer can be
  lost. The tag says so.
- `1e-400` gives `Ok` and the double 0.0, which is the nearest one.
- The reader rounds with integers only, so the rounding mode of the processor (`FPCR`)
  does not matter to it. It does matter to a program that then calculates with the
  doubles.
- `Range` names a number whose nearest double would be infinite. The rest of the
  text need not be valid.
- `Full` never comes for a valid text if the tape has `s.len() + 200` words.
- The place that comes with `Invalid` is only a hint.
- `-0` is the integer 0, so its sign is lost. `-0.0` is a double and keeps it.
- A string without escapes may also have the tag `s`, as the present reader does
  for `"é"`. `"` may point to equal bytes elsewhere in the text.

An agent that did not write the contract compared `valid` with a grammar from the
RFCs on 34 million texts and tried 60,000 altered tapes.

The proof has these parts:

- [nesting](examples/nesting.pel): lemmas about the invariant `standing`, which
  connects the tape with the text read so far. Each event keeps it: a value
  without elements, a comma, an opening and a closing bracket, white space. At
  the end of the text it gives `represented`.
- [events](examples/events.pel): one lemma for each path of the reader's loop,
  with the closing bracket that the reader expects.
- [integer](examples/integer.pel): lemmas about reading up to eight digits at
  once.
- [reader](examples/reader.pel): the states of the main loop. `loose` holds after
  a value and between tokens, `tight` where the reader waits for a value or a
  name, `named` before a colon.
- [spelling](examples/spelling.pel): `decode`, which reads strings with escapes
  and characters beyond ASCII. The entry and the bytes in `out` satisfy
  `same_string`. If it refuses a string, the text is not `valid`.
- [dotted](examples/dotted.pel): the exact value and exponent of a number, from
  the digits that the reader has seen.
- [reading](examples/reading.pel) and [rounds](examples/rounds.pel): from a rounded
  fraction to `same_double`, or to `huge` if the double would be infinite.
- [refusals](examples/refusals.pel): one lemma for each kind of refusal. The text is
  not `valid` after a wrong character in the place of a value, a name, a colon or
  a comma, a wrong closing bracket, a number without a digit where one must
  come, an unknown word, or an end inside a container. The other lemmas say
  that a valid text needs two bytes for each value, so `Full` means `too_short`.

`core/tests/meaning.py` evaluates these definitions on the results of the
compiled parser and compares them with Python. It also changes single bits of
correct tapes and checks that `same` notices each change of the value.

[double](examples/double.pel) rounds a decimal to the nearest double, ties to
even. It multiplies by a table of powers of five. If more than 19 digits leave
two candidates, it compares the exact numbers.

- **Proved:** `scaled` takes a 64-bit number and a power of ten and returns the
  nearest double, ties to even. `rounded_to` in
  [halfway](examples/halfway.pel) states this with the same `before` and
  `behind` as `same_double`.
- **Proved:** `precise` reads digits of any length, with a point and an
  exponent, and returns the nearest double of their exact value.
  [limbs](examples/limbs.pel) has the long numbers, [scan](examples/scan.pel)
  the meaning of the text, and [exact](examples/exact.pel) shows that the first
  770 digits and one more for the rest decide the comparison.
- `json_read` calls `rounding` for a number with at most 19 digits and a power of ten
  in the table, and `precise` or `scaled` for the others.

[reading](examples/reading.pel) leads from the results of these functions to the
words of the contract of `json_read`: `nearest_double` or `huge`.

[powers](examples/powers.pel) has the table and its proof. The kernel checks all
651 rows: each row follows from its neighbour by a factor of five, and a second
table bounds the error. Two fractions beside each power show that no 64-bit
number brings the product so close to an integer that the error could matter.
[nearest](examples/nearest.pel) turns this into the rounding and treats the ties.
The method is that of Eisel and Lemire (Number Parsing at a Gigabyte per Second,
2021). That it needs no second attempt is the result of Mushtak and Lemire (Fast
Number Parsing Without Fallback, 2023).

[lz4_tool](examples/lz4_tool.pel) compresses and decompresses LZ4 files. **The
functions that read LZ4 are proved memory safe. The compression and the command
around them have no proof yet.** For the machine code of `lz4_block`, `lz4_open`,
`lz4_read`, `lz4_drop` and `xxh32` this is proved, for every input, damaged or not:

- They read and write only inside the slices that the caller gives them. They use
  no stack.
- They end.
- The places that `lz4_block`, `lz4_read` and `lz4_drop` return lie inside the
  input or the output.

The proof also shows that no calculation of the source overflows, except where the
source asks for it. The claim that a receiver reads does not mention this, because
it speaks only about the machine code.

What they expect from the caller, beside slices that do not overlap:

- `lz4_block`: `start` lies in `out`, `out` is shorter than 2^48 bytes and `src`
  shorter than 2^32.
- `lz4_open`: a state of 24 words and a dictionary of at most 64 KiB.
- `lz4_read` and `lz4_drop`: a state for which `fits` holds together with the
  length of `out`. `lz4_open` makes such a state for every `out` that has at least
  as many bytes as the number it returns. Both functions keep it for the same
  `out`. For `lz4_read`, `out` is shorter than 2^48 bytes.

**That the decompressed text is right is tested, not proved.** The contracts say
nothing about the bytes of `out`, and nothing about when input counts as damaged.
In the compression, `clear` is proved to empty a table. The contracts of
`lz4_pack` and `lz4_best` say what a correct result is. They are goals, not proven
statements.

```sh
python3 -IB core/program.py core/examples/lz4_tool.pel lz4 --room area=33554432 --out lz4
./lz4 data data.lz4
./lz4 -d data.lz4 > data
```

Without an output name it writes to standard output, and without an input name,
or with `-`, it reads standard input. A name that ends in `.lz4` is decompressed
unless `-z` is given. The status is 1 for damaged input and 2 for a wrong option
or a failed call. A failed run removes its output file. A new file is readable by
its owner only, and only `-f` replaces a file.

| Option | Meaning |
| --- | --- |
| `-d` `-z` | decompress, compress |
| `-f` | replace the output file |
| `-1` to `-12` | effort: `-1` (default) and `-2` are the fast mode, from `-3` on slower and smaller |
| `-D FILE` | use the last 64 KiB of a file as dictionary, in both directions |
| `-B4` to `-B7` | blocks of 64 KiB, 256 KiB, 1 MiB, 4 MiB (default) |
| `-BD` | linked blocks |
| `-BX` | a checksum for each block |
| `--no-frame-crc` | no checksum of the content |
| `--content-size` | store the size of the input file |

It reads everything that the `lz4` command writes: all block sizes, linked and
stored blocks, all checksums, several frames in a row, skippable frames and the
legacy format. It does not write the legacy format, and it does not check the
number of a dictionary. With a wrong dictionary the result is wrong or the input
counts as damaged. The checksum of the content finds this.

- [lz4](examples/lz4.pel) has `lz4_block(out, start, src)` for one block. It
  writes behind the first `start` bytes of `out`, and matches can reach back
  into them. `Ok` comes with the end of the result. The bytes behind it can
  hold anything. `Invalid` and `Full` come with the place in `src` of the
  sequence that is damaged or does not fit.
- `lz4_block` refuses an offset of zero, which the C library accepts. It accepts
  a match close to the end of a block, which the C library refuses.
- [lz4_frame](examples/lz4_frame.pel) reads frames from input that arrives in
  pieces. `lz4_read` stops when it needs more input or more room, and `lz4_drop`
  makes room but keeps the last 64 KiB for later matches.
- [lz4_pack](examples/lz4_pack.pel) compresses one block quickly, and
  [lz4_best](examples/lz4_best.pel) searches longer for a smaller result. Both
  take the block after `start` bytes of history and a table from the caller. The
  table can hold anything: it only affects the size and the time. If the output
  has room for the known bound, `n + n / 255 + 16` bytes, there is always a
  result.
- [lz4_write](examples/lz4_write.pel) writes the header, the blocks and the end
  of a frame.
- [xxhash](examples/xxhash.pel) computes the 32-bit xxHash.

The tests compare all of this with simple C versions on random and damaged data,
with guard pages around the slices. If `lz4` is installed, they also compare the
command with it over many sizes and options.

Speed of decompression in GB/s of output on an M4 Pro, best of 20 runs on a shared machine, with
blocks of 4 MiB from `LZ4_compress_default`. The C version is
`LZ4_decompress_safe` of liblz4 1.11.1 from Homebrew.

| Data | Ratio | Pel | C |
| --- | ---: | ---: | ---: |
| English text and manuals | 2.4 | 5.5 | 5.0 |
| Source code | 3.1 | 5.0 | 4.6 |
| JSON | 2.6 | 6.1 | 5.0 |
| Program | 1.9 | 5.3 | 5.4 |
| Table of integers | 1.6 | 4.8 | 4.0 |
| Pictures | 1.4 | 32 | 38 |
| Random bytes | 1.0 | 36 | 51 |

Compression in GB/s of input, on the same machine and data, best of 15 runs. C is
`LZ4_compress_default`. Both use a table of 16 KiB.

| Data | Ratio, Pel | Ratio, C | Pel | C |
| --- | ---: | ---: | ---: | ---: |
| English text and manuals | 2.52 | 2.42 | 0.69 | 0.76 |
| Source code | 3.08 | 3.07 | 0.81 | 0.79 |
| JSON | 2.67 | 2.58 | 1.09 | 0.99 |
| Program | 1.95 | 1.90 | 0.85 | 0.92 |
| Table of integers | 1.59 | 1.57 | 0.89 | 0.78 |
| Pictures | 1.36 | 1.36 | 8.3 | 9.2 |
| Random bytes | 1.00 | 1.00 | 34 | 49 |

The whole command on 30 MB of the same data, CPU time in seconds, best of 2 runs,
against `lz4` 1.11.1 with `-T1`:

| Level | Ratio, Pel | Ratio, C | Pel | C |
| --- | ---: | ---: | ---: | ---: |
| `-3` | 2.010 | 1.991 | 0.51 | 0.30 |
| `-6` | 2.025 | 2.028 | 0.73 | 0.45 |
| `-9` | 2.041 | 2.040 | 1.42 | 0.72 |
| `-12` | 2.043 | 2.047 | 2.07 | 1.55 |

[regex](examples/regex.pel) searches bytes with a regular expression in time linear in
the text. **It has no proof yet.** The conditions that a compiled program and the tables
of the search must keep are written as the specification functions `program` and `cache`.

```
regex_parse(prog: &mut [u32], work: &mut [u32], pattern: &[u8], flags: usize) -> (Reply, usize)
regex_open(prog: &[u32], work: &mut [u32]) -> usize
regex_find(work: &mut [u32], text: &[u8], from: usize) -> (usize, usize)
regex_groups(prog: &[u32], work: &mut [u32], text: &[u8], slots: &mut [u64]) -> usize
```

- `regex_parse` writes a program into `prog`. The number is its length, or the place of
  the error in the pattern. A repetition copies its operand, so `prog` limits the size
  and with it the time of a search. `Full` means that a slice is too short.
- [regex_open](examples/regex_fast.pel) prepares `work` for a program and copies it there.
  It returns 0, or the number of words that `work` needs at least. More words make a
  search with many states faster, up to about a million.
- `regex_find` gives the start and the end of the first match at or after `from`. Of
  several matches at the same place it takes the one that Perl would take. The start is
  2^64 - 1 if there is no match, and then the second number is 1 if `work` was not opened.
  `regex_first` only gives a place between the two, which takes less time.
- `regex_find` builds a deterministic automaton while it reads the text and forgets it
  when `work` is full. If that happens too often, it follows all threads instead, as
  [regex_search](examples/regex_threads.pel) always does. It skips to places where a
  match can begin, or to lines that contain a literal part of the pattern.
- `regex_groups` takes the bounds of a match in the first two slots and writes the bounds
  of all groups. It needs a `work` of its own.
- The syntax has literals, `.`, classes such as `[^a-f\d]` and `[[:alpha:]]`,
  `\d \w \s \b` and their opposites, `^ $ \A \z`, groups with and without a number,
  alternatives, `* + ? {m} {m,} {m,n}` with a lazy form, and `(?i)`, `(?m)`, `(?s)`. The
  same are bits 0, 1 and 2 of `flags`. With bit 4 no part of a match can be a line end.
- It works on bytes. A character beyond ASCII counts as one item outside a class and is
  refused inside. Names of groups are read and ignored.
- `Unsupported` stands for references, look-around, and class forms that other
  engines read in different ways, such as `[a&&b]` and `[a[b]]`.

[lines](examples/regex_tool.pel) prints the lines that match, like `grep -E`:

```sh
python3 -IB core/program.py core/examples/regex_tool.pel lines --out lines
./lines -n 'error|warning' log.txt
```

`-i` ignores case, `-c` counts lines, `-n` adds line numbers and `-v` selects the other
lines. With several files each line starts with the name of its file. The status is 0 if a
line was found, 1 if none was and 2 after an error. A line can have up to 16 MiB, or the
size given with `--room room=BYTES`.

The results are the same as those of the Rust crate `regex` 1.13.2 with `unicode(false)`
on random patterns, with all groups, and as those of PCRE2 10.49 where the two mean the
same.

Speed in GB/s when all matches in 50 MB of manuals and Rust source are found, on an M4 Pro
that was busy with other work, CPU time, best of 4 runs. PCRE2 uses its compiler. Without
a literal part all patterns run at the speed of the automaton.

| Pattern | Matches | Pel | Rust `regex` 1.13.2 | PCRE2 10.49 |
| --- | ---: | ---: | ---: | ---: |
| `implementation` | 1,754 | 19 | 27 | 25 |
| `Sherlock Holmes` | 0 | 21 | 46 | 42 |
| `(?i)environment` | 3,011 | 17 | 11 | 10 |
| `[a-z]+ing` | 132,466 | 2.1 | 0.67 | 0.62 |
| `\w+@\w+\.\w+` | 1,341 | 18 | 3.2 | 0.66 |
| `\d{4}-\d{2}-\d{2}` | 1,314 | 3.9 | 3.7 | 16 |
| `[a-z]+` | 6,573,205 | 0.16 | 0.16 | 0.38 |
| `[0-9a-f]{8,}` | 9,561 | 0.73 | 0.64 | 0.50 |
| `error\|warning\|fatal` | 12,948 | 3.8 | 10 | 1.3 |
| eight words such as `read\|write` | 35,642 | 1.8 | 7.8 | 0.49 |
| `"[^"\n]*"` | 203,937 | 0.71 | 2.8 | 6.4 |
| `(?:[a-z]+ ){8}zz9` | 0 | 23 | 48 | 0.37 |
| `(?m)^\s*#\s*include` | 17 | 0.77 | 37 | 2.6 |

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
number of bytes it used. A reply of length 0 with used bytes means that the
input began with a negative count such as `*-1`. These bytes are skipped as in
Redis, and nothing changed.

- `GET`, `SET`, `DEL`, `EXISTS` and `PING` work in upper and lower case.
  Other commands get an error reply.
- The contract covers the request, the store and the reply together. The
  used bytes are exactly one request in the Redis format. As in the text of
  the protocol, a length may have leading zeros there; `redis-server` refuses
  them. A `GET` reply
  holds the value the store has for that key, or says that the store does
  not have the key. After `+OK` the store holds the new value. Every
  record of another key stays.
- `(0, 0)` means that the input holds no complete request. The store is
  unchanged. The contract does not say whether the rest is still missing
  or the input is malformed, and it does not promise that every valid
  request is accepted.
- The limits of Redis are not part of the contract. A length has at most nine
  digits, so a string can be longer than the 512 MB that Redis allows.
- `*0` gets an error reply. Redis ignores it.

[redis.c](examples/redis.c) is a small socket host for `redis_serve`. The
host itself is not verified. It has no expiry, no persistence and a fixed
memory size.

[server](examples/server.pel) is a cache server for ordinary Redis clients,
and [cache](examples/cache.pel) is its store. The functions that read a
request and write replies have proofs. They stay inside their buffers for any
request below 2^63 bytes. If the parser accepts a request that starts with `*`,
the used bytes are exactly one request in the Redis format (the contract, but
not `redis-server`, allows leading zeros in a length), and the command and
its first argument are where the format puts them. Later arguments are proved
to lie inside the request. An integer or bulk reply reads back as the value it
was written for. The proofs do not promise that every valid request is
accepted, and they say nothing about the text of errors or about the limits of
Redis on lengths. The proven `redis_serve` and `store_*` above stay as they are.

`cache_serve` has a proof for the outside of every request: it stays inside its
buffers, keeps the invariant of the store below, and writes one well-formed
reply or none. A reply is an integer of 64 bits with a sign, a bulk string, the
nil reply, one line without a line break inside, or an array of bulk strings and
nil replies. The contract follows the text of the protocol and does not exclude
leading zeros, which some clients refuse; the server never writes them. It
never uses more bytes than the request has, and it refuses a request of 2^32
bytes or more. The proof covers the parser and every command that `cache_serve`
answers, and nothing in it is assumed. It does not say what the other commands
do: a count, a sum or a deadline could be wrong and the proofs would still hold.

`GET` returns exactly the stored value. These clauses hold for a request that
`asks` accepts: an array of the right length whose lengths have no leading
zeros and are at most 512 MB, with the name of the command in upper or lower
case.

- If `SET key value` gets a reply that starts with `+`, a live record without
  a deadline holds exactly these bytes under this key.
- If the store holds a live string under the key, a reply to `GET key` is
  exactly this value. The value plus 32 bytes must fit into the largest
  allowed reply.
- Every reply to `GET key` that is not nil comes from a live record of this
  key: it is the value, or an error line. If there is no such record, the reply
  is nil.
- The used bytes are the whole request. A result of `(0, 0)` is no reply: the
  buffer for the reply was too small, and `t[ROOM]` says how much is needed.

`store_then_ask` in [set_get.pel](tests/set_get.pel) turns this into one claim
about two requests, and that claim is what the image exports. It starts from an
empty store and sends the two requests in `s`, below 1 MiB together:

> If `s` holds `SET key value` and then `GET` of the same key, the first reply
> starts with `+`, and there is a second reply, then the second reply is the
> value in the first request, byte for byte.

A recipient builds the statement from the declaration, not from the source. `h`
is the memory before the call and `rest` the memory after it, `r 4` and `r 5` are
place and length of `s`, `r 6` and `r 7` of the replies, and `answer` and
`answer1` are the lengths of the two replies:

```
spec_both h (r 4) (r 5) = 1 ==> ~(answer = 0) ==> rest (r 6) = 43 ==>
~(answer1 = 0) ==>
spec_echoes rest (r 6 + 1024) (DIFF (r 7) 1024) answer1 h (r 4) (r 5) = 1
```

A second part says that the replies come:

> From an empty store with at least `64 * record` bytes of memory, `SET key value`
> is answered with `+OK`, and `GET` of the same key with the value, byte for byte.

`record` is the bytes of key and value plus 32, rounded up to a multiple of 8. The
second reply also needs room: the buffer for both replies has at least 2048 bytes,
and at least the value plus 1056.

For `SET user:1 hello` and `GET user:1` the record has 48 bytes. So `64 * 48`, or
3072, bytes of memory and 2048 bytes for the replies are enough, and there both
replies come. For this pair the limits are exact: with 3071 bytes of memory the `SET` is
refused, and with 2047 bytes for the replies the second one does not come. For
other pairs the replies may come outside the conditions, too. The memory may have
at most 2^61 - 4 bytes.

`serve_all` in the same file is a claim about any number of requests. It opens an
empty store and calls `cache_serve` once for each request in `s`, below 1 MiB
together. Each request is a `GET` with one key or a `SET` with a key and a value, in
the usual form of an array whose lengths have no leading zeros. The last one is a
`GET`.

> If all requests were served, the last reply is the value of the last `SET` with
> the same key before it, byte for byte, or the nil reply if there is none.
>
> All requests are served if `s` has at most 1/128 of the memory, the reply buffer
> has at least 1024 bytes more than `s`, and the memory has at most 2^60 bytes.

An example: 8 KiB of requests are all served with 1 MiB of memory and 9 KiB for the
replies. Each earlier `GET` is covered, too, because the claim also holds for the text
that ends with it.

The claim has no condition on the keys and values. So it covers a `SET` over an old
value of another length, a key that comes back after many others, keys that share a
place in the index, and an index that grows. Its first part also holds when old
records are moved to make room.

What it leaves out:

- Every reply goes to the start of the buffer, so only the last one is there at the
  end. `serve_all` stops at the first request without a reply and at the first error.
- It says nothing if any other command stands in the text, such as `DEL` or `EXPIRE`,
  not even about the requests before it.
- All requests stand complete in one buffer. A real client sends them in pieces over
  a connection, and requests of other clients come between them. The next claims are
  about that.
- The clock stands still, and nothing is evicted, because the store is opened with
  `noeviction`.
- The length in front of a value could have leading zeros, here and in the claim about
  two requests. The server never writes them.

Three more functions in the file say what stays true about a key from one call to the
next, for any store that is in order (`sound`). They take a key and a value and use
three statements about them:

- `gone`: the store has nothing under the key.
- `only`: if it has something under the key, it is the value.
- `has`: it has exactly the value, until a given time.

`empty` opens a store. The key handed to it is `gone` there, whatever its bytes are.
`next_call` is one call of `cache_serve`:

> The store is in order after every request, whatever its bytes are.
>
> `SET key value` answered with `+OK` makes `has` and `only` true. Refused, it keeps
> `gone` and `only`, and `has` with the policy `noeviction`.
>
> A `GET`, and a `SET` of another key, keep `gone` and `only`, also when keys are evicted,
> and `has` with the policy `noeviction`.
>
> A `GET` gives the value or the nil reply if `only` holds, the value if `has` holds,
> and the nil reply if the key is `gone`.

The second and the third can fail for one reason each: a value longer than the largest
allowed reply gives an error, and with too little room in the reply buffer there is no
reply. `later` moves the clock: `gone` and `only` stay, and `has` stays until its time
and then becomes `gone`.

`next_call` and `later` require a store in order. That holds after `empty` and after each
of these calls, as long as nobody else writes into the two slices of the store. So the
claims can be put together over any number of calls. With a policy that evicts, the server
can forget a key, but it does not answer with a value other than the last one.

Only a part of this is exported. A recipient without the source can check the claims of
`empty` and `call_about`. The second is small: `call_about` serves any number of requests
from an empty store, of any kind, and the store is in order after them and the last reply
has a valid form. `next_call` and `later` are functions inside the image of
`call_about`. The kernel checks their contracts in the same proof, but the exported
theorem does not repeat them, because an exported function can have only four slices. To
rely on the large claim, read the two contracts in the source and check the proof of the
image.

What they leave out:

- They say nothing about a key after any other command than these two, only that the
  store stays in order.
- `has` with an end needs a command that sets one, such as `SETEX`. None has such a claim
  yet.
- They are about `cache_serve` alone. The server also calls `cache_sweep` between requests
  to remove expired records, and that has no such claim yet.
- If a `SET` is refused for lack of memory, keys that the policy removed before stay lost.
  Redis does the same.

The image contains `cache_serve` with every command it runs, and no function
body is replaced. `set_then_get` is the general step inside the proof: it starts
from any store with the invariant below, and the value plus 32 bytes must fit
into the largest allowed reply.

What the claim does not say:

- Outside the sizes above it does not promise that a reply comes, only what the
  second one is if both come. A record above 1/64 of the memory is refused. With
  1 MiB that is about 16 KB.
- Both claims start from an empty store and know only `GET` and `SET key value`.
- It says nothing about the other commands. Their contracts keep the store and
  the form of the replies. `SETEX` could store a wrong deadline and all proofs
  would still hold.
- The server calls `cache_serve` through `serve_more` and `session_serve`. These
  have no proof, and they also hold the commands on hashes, lists, sets, sorted
  sets and streams. The socket host, `MULTI`, the inline form of a request, the
  log and a restart are outside, too.
- The functions need more registers than there are, so the image has a stack
  bound of 4096 bytes. The server uses its own image with a bound of 12288.

A record has a type in the second byte of its state. Strings have type 0.
`typed` reads it, and `cache_store` writes a record with another type, without
a proof. The string commands answer `WRONGTYPE` for such a record.

`cache_open`, `cache_find`, `cache_drop` and `cache_clear` have proofs, with
every function they call. They rely on an invariant of the store:

- Records follow each other from the oldest to the newest position without
  overlap.
- The chain of a bucket goes from newer to older records and holds exactly the
  live records of that bucket.
- No two live records have the same key.
- The counts of keys, bytes and deadlines are exact.

An empty store has the invariant, and the other three functions keep it. After
`cache_drop` no live record has the key. Every other live record is still live,
with the same key, value and deadline, and no record is new. The result is
false if the key was missing or its deadline had passed. `cache_find` returns
the place of the live record with the key. If there is none, or if its deadline
has passed, it returns `m.len()`, and an expired record is gone.

The functions that free space, `step`, `clean` and `evict`, also keep the
invariant. Each live record afterwards has a live record before with the same
key, value and deadline.

`cache_put` keeps the invariant. If the result is true, a live record has the
key, and every such record has exactly the given value and deadline and is a
string. In both cases each other live record was live before with the same key,
value and deadline. The contract does not yet say which records are gone. The
result is true if `ample` holds: the record is at most 1/64 of the capacity, live
records stay below 7/8 of it, and there is so much space behind the last record
that nothing has to be moved. The result is false if the record is larger than
1/64 of the capacity, if live records would pass 7/8 of it, or if one call
cannot free enough space. The code removes the old record of the key only after
these checks.

Before each command `cache_serve` calls `cache_grow`, which splits buckets while
there are more keys than buckets. It keeps the invariant. Every live record
stays live at the same place with the same key, value, deadline and type, and no
record appears. If the table cannot grow, chains get longer and nothing else
changes. `cache_expire` and `cache_room` keep the invariant, and their contracts
say no more. **`cache_store` and `cache_sweep` have no proof yet**, and no
contract says what the log contains.
`core/tests/cache.c` checks the invariant between random commands.

- Strings: `GET`, `SET` with `NX`, `XX`, `IFEQ`, `IFNE`, `IFDEQ`, `IFDNE`, `GET`,
  `EX`, `PX`,
  `EXAT`, `PXAT` and `KEEPTTL`, `SETNX`, `SETEX`, `PSETEX`, `GETDEL`, `GETSET`,
  `GETEX`, `DELEX`, `MGET`, `MSET`, `MSETNX`, `MSETEX`, `INCR`, `DECR`,
  `INCRBY`, `DECRBY`, `INCRBYFLOAT`, `APPEND`, `STRLEN`, `GETRANGE`, `SUBSTR`,
  `SETRANGE`, `LCS`, `DIGEST`.
- Bits: `SETBIT`, `GETBIT`, `BITCOUNT`, `BITPOS`, `BITOP` with `AND`, `OR`, `XOR`,
  `NOT`, `DIFF`, `DIFF1`, `ANDOR` and `ONE`, `BITFIELD`, `BITFIELD_RO`.
- Counting distinct elements: `PFADD`, `PFCOUNT`, `PFMERGE` and `PFDEBUG`. The
  stored bytes are those of Redis, sparse form included, and so is every count.
- Keys: `DEL`, `UNLINK`, `EXISTS`, `TOUCH`, `TYPE`, `EXPIRE`, `PEXPIRE`,
  `EXPIREAT`, `PEXPIREAT`, `EXPIRETIME`, `PEXPIRETIME`, `TTL`, `PTTL`, `PERSIST`,
  `RENAME`, `RENAMENX`, `COPY`, `SCAN` with `MATCH`, `COUNT` and `TYPE`, `KEYS`,
  `RANDOMKEY`, `OBJECT`, `DBSIZE`, `FLUSHDB`, `FLUSHALL`, `SORT`, `SORT_RO`, and
  `DEBUG` with `SET-ACTIVE-EXPIRE` and `OBJECT`, which is always allowed, and
  `MEMORY USAGE`, which counts the record of the key and its blocks in the pool.
- Positions: `GEOADD`, `GEOPOS`, `GEOHASH`, `GEODIST`, `GEOSEARCH`,
  `GEOSEARCHSTORE`, `GEORADIUS`, `GEORADIUSBYMEMBER` and their `_RO` forms.
  **Neither these commands nor the ones that count distinct elements have a proof.**
- Moving values: `DUMP` and `RESTORE`, in both directions with Redis 8.6.0.
- Transactions: `MULTI`, `EXEC`, `DISCARD`, `WATCH`, `UNWATCH`.
- Connections: `PING`, `ECHO`, `SELECT 0`, `QUIT`, and what `redis-cli` and
  `redis-benchmark` need from `CLIENT`, `CONFIG GET` and `COMMAND`. `COMMAND` has
  `COUNT`, `GETKEYS`, `LIST` without `ACLCAT`, and `INFO` with the flags and key
  positions of each command. `INFO` leaves the ACL categories, tips and
  subcommands empty. `DOCS` answers an empty list. `server.c` refuses `HELLO`,
  so its clients stay on RESP2. `serve.pel` accepts it.

`cache_serve` answers one request. It returns the length of the reply and the
number of bytes it used.

- `(0, 0)` means wait. A header word says how many bytes the request needs at
  least, or how much room the reply needs. The store is unchanged.
- `(n, 0)` means send the reply and close: a protocol error or `QUIT`. Input
  that no further byte can make valid is an error at the latest at the end of
  its line or string. Redis reports many of these errors later.
- A request or a reply above the limit of the host gets an error.

The commands lie in layers. `cache_serve` in [server](examples/server.pel) knows
the first group of commands. `serve_more` in [commands](examples/commands.pel)
calls it first and looks up every name it does not know in
[strings](examples/strings.pel) and [keys](examples/keys.pel).
`session_serve` in [session](examples/session.pel) adds the transactions. It is
the entry point of `server.c`. **The last four files have no proof.**

`SCAN` walks the buckets of the index. The index only grows by splitting a
bucket into itself and a later one, so a scan ends and returns every key that
stays in the store meanwhile. A key can come twice if the index grows.

The host keeps the queued requests of each client and three numbers. For `EXEC`
it runs the whole queue before it serves anybody else, and all changes go to the
log in one frame. `WATCH` relies on a count of writes. Every command that changes
the store stamps the hash groups of its keys with the number of the write, one of
65536 for each key. `WATCH` also puts the key itself into a table of 4096 places,
and a write stamps it there. `EXEC` stops if the key was written after its `WATCH`,
or if it was there and is gone. So a value that was changed and changed back counts
as changed. If a key has more than 104 bytes, or if later watched keys have taken
its place, only the stamp of the group is left. Then a write to another key of the
group stops an `EXEC` that Redis would run. A write to the key itself always does.
`tests/watch.py` runs an example of every command that writes, watches each of
its words and compares with Redis.
`tests/entered.py` compares the data before and after each command. If the data
changed and the log did not grow, it reports the command. After each sequence a
second server loads the log and must show the same data.

`SADD`, `SREM` and `SPOP` write their log entry before they change the set. `SADD`
works in three steps. It takes all the memory that it can need: wider buckets, a
block for each long member, the record of a new key. If that fails, it gives the
memory back and answers `OOM`. Then it writes the entry. Then it changes the set and
asks for no memory that it cannot do without. A command that changes nothing writes
no entry. `SPOP` with a count goes in rounds of at most 64 members, each with its
own entry.

The commands that change hashes work in the same three steps. A small hash is changed
in a copy, and the copy replaces it after the entry. In a large hash `HSET` first adds up
how much each bucket grows and makes the buckets wide enough. The entry of a command
with deadlines names the fields that it changes and the absolute time.

`SMOVE`, `SINTERSTORE`, `SUNIONSTORE` and `SDIFFSTORE` still write their entry after the
change. If they are refused, they change nothing. `RESTORE` of a container writes several
entries instead of one.

This order is tested, not proved: `tests/aside.py` refuses each request for memory once
and compares with a second store that follows the log.

The clock is a word in the store that the host sets, so the code itself reads
no clock. An expired key is absent at once. `cache_sweep` removes a bounded
number of expired records per call.

Records lie in a circular log. Each write first moves or drops some of the
oldest records, in proportion to its own size, so there is no separate
compaction pause. The index grows by one bucket per new key. When live data
reaches 7/8 of the memory, writes fail with the `OOM` error of Redis. With
`--evict` the server drops old keys that were not read recently instead. A key
and its value share one record of at most 1/64 of the memory.

### Zstandard

[zstd_tool](examples/zstd_tool.pel) decompresses Zstandard files (RFC 8878). **The functions
that read Zstandard are proved memory safe. The command around them has no proof yet.** For the
machine code of `zstd_open`, `zstd_book`, `zstd_read`, `zstd_drop` and `zstd_decompress` this is
proved, for every input, damaged or not:

- They read and write only inside the slices that the caller gives them, and a stack of at most
  2,048 bytes.
- They end.
- The place in the input that `zstd_read` returns lies inside the input, and the end of the data
  that `zstd_drop` and, after `Ok`, `zstd_decompress` return lies inside `out`.

The proof also shows that no calculation of the source overflows, except where the source asks
for it. What the functions expect from the caller, beside slices that do not overlap:

- `state` has at least 8,704 words and `room` at least 131,200 bytes. For `zstd_read` and
  `zstd_decompress`, `out` and the input are shorter than 2^48 bytes.
- Nothing but these functions writes into `state`. `zstd_open` accepts any words. The others need
  the conditions `sound` and `light`, which `zstd_open` makes and all of them keep.
- `zstd_book` comes directly after `zstd_open`. `zstd_read` and `zstd_drop` get an `out` that is
  at least as long as `state[0]`.

**That the decompressed bytes are right is tested, not proved.** The contracts say nothing about
the bytes of `out`, and nothing about when input counts as damaged.

```sh
python3 -IB core/program.py core/examples/zstd_tool.pel unzstd --room area=536870912 --out unzstd
./unzstd data.zst > data
./unzstd -D dictionary < data.zst > data
```

Without a name it reads standard input, without a second name it writes to standard output.
`-f` replaces the output file. Windows up to 128 MiB are allowed, `--long=31` allows what the
room `area` can hold. The memory in use is about twice the window and a few MiB. The status is
1 for damaged input and 2 for a wrong option or a failed call.

[zstd_frame](examples/zstd_frame.pel) is the library:

```
zstd_open(state: &mut [u64], bound: usize) -> usize
zstd_decompress(state: &mut [u64], room: &mut [u8], out: &mut [u8], src: &[u8]) -> (Reply, usize)
```

- `state` has 8,704 words for the tables, `room` 131,200 bytes for the literals of a block.
  `zstd_open` prepares `state` once. After that it can be used for any number of calls.
- `src` holds complete frames, one after another, also skippable ones. `Ok` comes with the
  number of bytes in `out`. Every other reply comes with the place in `src` of the header or
  block that was refused, and `out` can hold anything.
- `More`: the input ends too early. `Full`: `out` is too short. `Header`, `Window`, `Block`,
  `Sum` and `Size` name what is damaged. `Book`: the frame needs another dictionary.
- `zstd_read(state, room, out, src)` reads input that arrives in pieces. `zstd_open` takes the
  largest window that is allowed, and `out` needs room for the dictionary, this window and
  128 KiB. The reply `More` asks for input, with the number of bytes in `state[1]`, and `Drain`
  for room: `zstd_drop(state, out)` keeps the window and removes the rest. `state[0]` is the end
  of the data in `out`.
- `zstd_book(state, out, dictionary)` after `zstd_open` loads a dictionary for `zstd_read`,
  a trained one or any bytes.

It is stricter than libzstd 1.6.0 in two points, both named by the RFC. The library accepts
Huffman streams that are not used up exactly (4.2.2) and codes of 12 bits (4.2.1, at most 11).
Libzstd 1.5.5 also accepts reserved bits that are set and sequences that leave bits over, which
1.6.0 refuses. With a library before 1.6.0 the test only counts such differences.

[zstd](examples/zstd.pel) decodes one block, [xxh64](examples/xxh64.pel) computes the checksum.
No condition says that the tables hold right numbers. A number from a table is cut to the size of
the table before it is used as a place, so a wrong one could only lead to wrong bytes. `light`
limits the bits and letters of one step with a Huffman table. A test evaluates `sound` and
`light` after each call, and also checks the tables themselves: each state stays in its table,
and all cells of a Huffman code agree.

The tests use eight stored frames, with every cut, short rooms, random pieces, changed bytes and
guard pages. If `zstd` is installed, they also compare random frames of all levels, changed
frames and changed dictionaries with its library, and the command with `zstd`.

Speed of decompression in GB/s of output on an M4 Pro, best of 40 runs on a machine with a load
of 79, one frame for each file at level 3. The C version is `ZSTD_decompressDCtx` of libzstd
1.6.0 from Homebrew.

| Data | MB | Ratio | Pel | C | Pel / C |
| --- | ---: | ---: | ---: | ---: | ---: |
| English text and manuals | 8.0 | 4.2 | 2.38 | 2.06 | 1.16 |
| Source code | 2.2 | 4.9 | 2.38 | 2.03 | 1.17 |
| JSON | 3.9 | 4.4 | 2.23 | 1.87 | 1.19 |
| Program | 5.4 | 2.7 | 1.74 | 1.62 | 1.07 |
| Program (`zsh`) | 1.4 | 2.1 | 1.59 | 1.53 | 1.04 |
| Table of integers | 4.0 | 3.7 | 1.76 | 1.93 | 0.91 |
| Pictures | 2.4 | 1.4 | 25 | 34 | 0.74 |
| `gzip` file | 0.4 | 1.0 | 61 | 71 | 0.86 |
| Random bytes | 4.0 | 1.0 | 57 | 78 | 0.73 |
| Zeros | 4.0 | 27972 | 62 | 167 | 0.37 |

All ten files together take C 1.08 times as long as Pel. The geometric mean of the last column
is only 0.88: it counts each file the same, while in the total the pictures, the `gzip` file, the
random bytes and the zeros hardly count, because both programs need almost no time for them.

Small frames have the speed below, as the geometric mean over the first six files. Most of their
time goes into building tables.

| Size of a frame | Pel / C |
| --- | ---: |
| 1,000 bytes | 0.91 |
| 4 KiB | 0.92 |
| 16 KiB | 1.00 |
| 64 KiB | 1.02 |

### Matrix product

[matrix](examples/matrix.pel) multiplies matrices of 32-bit integers. The result is
exact modulo 2^32. **It has no proof yet.**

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
- The elements between the rows of `out` keep their values. `a` and `b` can overlap,
  `out` cannot overlap them.
- `matrix_plain` has the same contract and uses three plain loops. `matrix_multiply`
  copies `b` in narrow strips to the stack and computes 4 rows and 16 columns at once
  with [vectors](#vectors). It needs 8 KiB of stack.

The test compares both with a C version for all small shapes and for sizes around the
limits of the blocks, with guard pages around the slices. Neither has a proof.

Speed in billions of multiply-adds per second on an M4 Pro shared with other work, one
thread, minimum of many runs, Apple clang 17.0.0:

| Size | `matrix_multiply` | C, no vectors | C, `-O3` | C, NEON by hand |
| --- | ---: | ---: | ---: | ---: |
| 16 x 16 | 42 | 5.5 | 5.7 | 18 |
| 64 x 64 | 52 | 7.8 | 7.9 | 50 |
| 256 x 256 | 50 | 8.2 | 8.0 | 56 |
| 512 x 512 | 50 | 7.5 | 7.5 | 57 |

[matrix_threads](examples/matrix_threads.pel) gives each thread a range of rows
([threads](#threads)). Each part copies its own strips of `b`. The command prints the least
time of several runs and compares the result with that of one thread. **It has no proof.**

```sh
python3 core/program.py core/examples/matrix_threads.pel matrix_time --out matrix_time --room room=1100000000
./matrix_time 4096 8 3
```

Billions of multiply-adds per second, elapsed time, best of the runs in 8 seconds. The
server has 64 cores (Neoverse V2) and had a load of 112 to 133 from other work, so these
are lower limits, above all with 8 threads. C is the version with NEON by hand (gcc), with the
same rows for each thread and `pthread_create`:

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

### A network stack

[net](examples/net.pel) speaks ARP, ICMP echo, UDP and TCP over IPv4. It makes no
system call, reads no clock and keeps no global state. The caller owns the state and
moves the packets, so every run can be repeated exactly. **The stack with TCP has no
proof yet, not even for memory safety.** The part below TCP has one, and so has the
table of connections, see [here](#the-stack-without-tcp) and [here](#the-table-of-connections).

```
net_step(t: &mut [u64], m: &mut [u8], p: &[u8], d: &mut [u8]) -> (usize, usize)
```

- `net_open(t, m, k)` prepares the state from the eleven numbers in `k`: the time, the
  own address, the mask, the gateway, the MAC address, the MTU, 14 for Ethernet or 0
  for bare IP packets, two secret random numbers, the number of connections and the
  size of a stream buffer, a power of two from 2048. `m` needs two buffers for each
  connection. IP addresses are the four bytes as they are in a packet, read as a
  little-endian number. Ports are ordinary numbers.
- Before each call the caller writes the time in microseconds into `t[0]`. It never goes
  back and stays below 2^60. `p` is
  one packet from the network, or empty. A call is also due when the time in `t[1]`
  has come, and after `net_send`, `net_receive`, `net_connect` or `net_end`.
- `d` receives the packets to send. Each has its length in 32 bits before it and is
  padded to a multiple of four. The first result is the end of the last packet.
- The second result is a set of bits. 1: `d` was too short, call again with an empty
  `p`. 2: `net_event` has news. 4: `p` holds a datagram for a port that `net_bind`
  opened. Then `t[16]` and `t[17]` are its place and size in `p`, `t[18]` is the
  address of the sender with its port from bit 32, and `t[19]` the own port.
- `net_datagram(t, d, s, peer, port)` writes a datagram. `Again` means that the MAC
  address is not known yet: `d` holds a question, and the caller tries again later.
- Damaged packets, fragments and packets for others are dropped and counted from
  `t[128]`. IP options are skipped. A frame is not padded to the 60 bytes that a
  network card needs.

| TCP call | Effect |
| --- | --- |
| `net_listen(t, port)` | accepts connections on one of up to 32 ports |
| `net_connect(t, ip, port, from)` | the number of a new connection or 0; `from` is the own port or 0 |
| `net_send(t, m, s, id)` | copies as much of `s` as fits and returns how much |
| `net_receive(t, m, s, id)` | reads; `Ended` after the last byte |
| `net_end(t, id, how)` | 0: nothing more to send; 1: also done with the number; 2: reset, or only forget it if both sides have already finished |
| `net_nodelay(t, id, on)` | 1: small pieces leave at once, which a server wants; 0: they wait for the acknowledgement of the last ones, as at the start |
| `net_event(t)` | a connection and bits: 1 open, 2 readable, 4 writable, 8 the peer has finished, 16 ended with the reason from bit 8, 32 accepted |

TCP follows RFC 9293 with window scaling, selective acknowledgements (2018, 6675),
the timer of RFC 6298, the congestion control of RFC 5681 and 6582, the reset rules of
RFC 5961 and initial numbers from SipHash as in RFC 6528. Four ranges can arrive out of
order; more are dropped and sent again. The smallest timer is 200 ms and not 1 s. There
are no timestamps, so a segment delayed by more than 4 GiB of data can be taken for a new
one. There is no keep-alive: a reader whose peer has vanished waits until its caller
gives up. IPv6, fragments, SYN cookies, ECN and CUBIC are missing.

[tcp_state](examples/tcp_state.pel) states what holds between calls as specification
functions: the order of the positions in the stream, the ranges, the lists, the states
and their order, the timers, and that the buffers hold the bytes of the stream.
`slot_safe` and `cell_safe` are the part that memory safety needs. They hold for free
connections too. The functions for the table and for received bytes are proved to keep
them, the others have contracts without a proof.

The tests run two stacks over a simulated link that drops, repeats, delays, reorders and
damages packets, evaluate these conditions after every call, and send segments made up
around the windows of open connections. Guard pages surround the slices.
`core/tests/net_long.sh FROM COUNT JOBS` does the same for many more seeds. A
connection gives up after 16 attempts without an answer. With a fifth of the packets
lost this can happen by chance, and the test allows it for one stream in 1,000 runs.
The tests also run with [net_plain](examples/net_plain.pel) in place of
[net_bytes](examples/net_bytes.pel), which has the same functions without vectors.
[A host for Linux](tests/net_tap.c) connects the stack to a TAP or TUN device.

A bulk transfer between two stacks over a link in memory, 64 MiB, stream buffers of
256 KiB, on a busy Apple M4 Pro, best of 15 runs, both ends together:

| MTU | Pel, per segment | lwIP 2.2.1, per segment |
| --- | ---: | ---: |
| 1500 | 231 ns, 6.3 GB/s | 237 ns, 6.2 GB/s |
| 9000 | 900 ns, 9.9 GB/s | 812 ns, 10.1 GB/s |

Two runs of the same program differ by about 3 %. With a checksum in NEON, lwIP takes
232 ns and 822 ns. The stack computes checksums and copies with [vectors](#vectors).

The work is not equal: lwIP hands packets to its user, who copies them once, while
`net_step` copies into the stream buffer and `net_receive` copies again. A datagram
takes 18 ns without data and 32 ns with 1,472 bytes, checksums included.

Through a TAP device in a Linux container on the same machine, MTU 1500, in Gbit/s,
best of 5 runs of 1 GB:

| Peer of the Linux kernel | to the peer | from the peer |
| --- | ---: | ---: |
| Pel, buffers of 256 KiB | 12.0 | 6.7 |
| Pel, buffers of 4 MiB | 14.2 | 13.0 |
| a second Linux kernel behind another TAP device and a relay | 8.6 | 8.2 |

The table is from before the checksum with vectors. Under a higher load both versions
ran at the same speed. These numbers mostly measure the system call for each packet. The relay needs two for
each packet and the Pel host one, so they do not show that Pel is faster than the
kernel. Over loopback without offloads two sockets of the same kernel reach 22 Gbit/s at this MTU,
and 86 with them.

#### The stack without TCP

[net_udp](examples/net_udp.pel) is the same code for ARP, IPv4, ICMP echo and UDP with
functions of its own and without vectors. **Its four functions are proved memory safe.**
**This does not cover `net.pel`:** `net_step` and `net_datagram` copy and add with the
vector loops of `net_bytes.pel`, which have no proof yet. The proved functions use the
plain loops of `net_plain.pel`.

| Function | As |
| --- | --- |
| `udp_open(t, k)` | `net_open`, with `t` of at least 512 words |
| `udp_bind(t, port)` | `net_bind` |
| `udp_step(t, p, d)` | `net_step` |
| `udp_send(t, d, s, peer, port)` | `net_datagram` |

For the machine code, any packet `p` and any contents of `d`: every access lies inside
the slices of the caller, and every call ends. The calls need `link_right(t)`, which
`udp_open` makes and each call keeps. The caller changes only the time, and keeps it
below 2^60. The proof does not say that the replies are right: the checksums, the
addresses, the answers and the limits on questions and errors are tested.

To check one of them, give `net_plain.pel` in the place of `net_bytes.pel`:

```sh
cd core/examples
../../target/release/pel-core select net_udp.pel udp_step out net_wire.pel net_link.pel net_plain.pel
python3 -IB ../verify.py out/chosen.pel
```

#### The table of connections

[net_table](examples/net_table.pel) runs the functions that manage the connections of
`net.pel`, without packets and without vectors. **`table_run(t, m, p, acts)` is proved
memory safe** for every packet `p` and every list `acts`. The list holds the eleven numbers of `net_open`
and then two numbers for each act: open a connection, find it, make it ready, report an
event, end it, or store the bytes of `p` from any place at any position of its stream.

- The proof covers the machine code: every access lies inside the slices of the caller,
  and every call ends.
- A change of one connection keeps `slot_safe` for all others. This is the lemma that a
  proof of `net_step` needs as well.
- Bytes can arrive in any order, twice, outside the window and after the end of the stream.
- **It does not cover the rest of TCP:** headers, options, acknowledgements, timers,
  states and sending. It does not say that the bytes are the right ones or that a
  connection is found: the tests do.

### Transforms, convolution and large integers

[fft_prime](examples/fft_prime.pel) is the discrete Fourier transform modulo a prime,
so every result is exact. **It has no proof yet.** Field 0 is the prime 998244353 and
allows sizes up to 2^23, field 1 is 469762049 and allows sizes up to 2^26. A size is a
power of two.

- `ntt_prepare(table, field)` fills a table of `m` words, enough for all sizes up to
  `2 * m`. `m` is a power of two.
- `ntt_forward(a, table, field)` replaces `a` by its transform. With `w = 3^((p - 1) / n)`
  and `r(i)` for `i` with its bits in reverse, element `i` becomes the sum of
  `a[j] * w^(j * r(i))`. The elements can be any 32-bit numbers, the results are below `p`.
- `ntt_inverse(a, table, field)` takes this order and gives the elements back modulo `p`.
- `ntt_convolve(a, b, table, field)` replaces `a` by the cyclic convolution of `a` and
  `b`. Fill both with zeros up to the length of the result to get the ordinary one. It
  uses `b` as room: after `Ok` its contents are lost.

[fft_integer](examples/fft_integer.pel) multiplies integers of up to 2^22 words of 32 bits,
lowest word first. **It has no proof yet.** `integer_multiply(xy, cut, room, table)` takes
the factors `xy[..cut]` and `xy[cut..]` and writes their product over all of `xy`. With
`n`, the first power of two that is at least `2 * xy.len()`, `room` needs `3 * n` elements.
Its contents are lost. `table` holds two tables of `n / 2` words or more, one half for each
field.

Every other result than `Ok` leaves the data unchanged: `Size` for a wrong size, `Field`
for an unknown field, `Table` for a table that is too short or belongs to the other
field, `Room` for too little room.

### Fourier transform with fixed point numbers

[fft](examples/fft.pel) transforms complex numbers whose parts are signed 32-bit
integers. **It has no proof yet.**

- `fft_prepare(table)` fills `3 * h` entries, enough for all sizes up to `4 * h`. `h` is a
  power of two up to 2^24.
- `fft_transform(a, table, back)` replaces `a` by its transform divided by `n`, in the
  usual order. `back` selects the other sign of the exponent and also divides by `n`. The
  size `n` is a power of two up to 2^26.
- Both parts of each input must lie between -2^30 and 2^30, otherwise the result is
  `Range` and `a` is unchanged. This also holds for `Size` and `Table`.
- Each part of the result is less than `log2(n) + 1` units away from the exact value. This
  bound rests only on a derivation by hand and on our own tests. No proof covers it, the
  contract does not state it, and nobody else has checked it. In the derivation a pass
  over two levels adds at most 1.61 units, a single level at most 0.71. The largest error seen for sizes up to 2^18 is 1.9 units.

The program does not use Pel's signed numbers. Between the passes it stores `x + 2^31`,
and adds a constant before each shift, so that no value is ever negative.

Speed of both transforms in nanoseconds per element and level, under the same conditions
as the matrix product:

| Transform | Size | Pel | C, no vectors | C, NEON by hand |
| --- | --- | ---: | ---: | ---: |
| modulo 998244353 | 2^10 | 0.29 | 0.25 | 0.13 |
| | 2^16 | 0.27 | 0.25 | 0.12 |
| fixed point | 2^10 | 0.71 | 0.41 | 0.22 |
| | 2^16 | 0.80 | 0.47 | 0.26 |

### Running WebAssembly

[wasm](examples/wasm.pel) decodes, validates and translates a WebAssembly 1.0 module, and
[wasm_run](examples/wasm_run.pel) runs it. **Proven for the machine code: whatever the bytes of the module are, the five functions read
and write only the slices that the caller gave them and their own stack frame, and each call comes back.**

- **An endless module is stopped.** `wasm_run` returns for every module and every `fuel`; this is part of the proof. Each
  step takes one from `fuel`, which can be read in the loop `steps`, but no contract counts the steps.
  The contract says that at most `fuel` is left.
- **Not proven:** that a module computes the right result, that each valid module is accepted and
  each invalid one refused, how long a step takes, and anything about the command `wasm_tool`.
- **Trusted:** what [the trust boundary](#trust-boundary) lists for every proof, among it the model of the processor and
  the kernel of the prover, and that the caller keeps the contracts. The translator is not trusted.
- The proof of the full loop with its 137 instructions takes 21 minutes on a free server with 64
  processors, and took 47 on a busy one. It is not part of the ordinary tests. They prove the other four functions and `wasm_run` with six instructions. The
  daily run proves the full loop, and only it writes [proved.json](tests/proved.json): hash of source and image, commit and
  date. If the present image is another one, the test run says so in a line with `proved for another`.

```sh
python3 -IB core/program.py core/examples/wasm_tool.pel wasm --out wasm \
  --room memory=4294967296 --room words=268435456 --room text=268435456
./wasm --steps 1000000000 --pages 256 --depth 100000 program.wasm add 2 40
```

```
wasm_load(m: &mut [u64], work: &mut [u64], s: &[u8]) -> (Reply, usize)
wasm_open(m: &mut [u64], mem: &mut [u8], s: &[u8]) -> (Reply, usize)
wasm_find(m: &[u64], s: &[u8], title: &[u8]) -> (usize, usize)
wasm_call(m: &mut [u64], f: usize) -> (usize, usize)
wasm_run(m: &mut [u64], stack: &mut [u64], mem: &mut [u8], fuel: usize) -> (End, usize)
```

- `wasm_load` checks the whole module and writes a compact form into `m`. It keeps nothing in
  `work`. `Invalid` and `Unsupported` come with the place of the section. `Full` means that a slice is too
  short.
- `wasm_open` clears the memory and sets the globals, the table and the memory of the module. It needs the
  text that was loaded. Another text gives `Invalid`, `Outside` or a module with wrong contents, but no access
  outside the slices. `Outside` means that a segment does not fit. After `Ok` with 1 the start function is
  ready to run.
- `wasm_find` gives the kind of an export (0 function, 1 table, 2 memory, 3 global, 4 none)
  and its number. `wasm_call` prepares a call and gives the number of parameters and the
  type of the result. The arguments go into the first cells of `stack`, and the result
  comes back in the first cell. A 32-bit value must be below 2^32 there. A larger one can give a wrong
  result, but no access outside the memory.
- `wasm_run` runs at most `fuel` steps. After `More` or `Host` the same call goes on. `Done` and
  `Host` come with a number, `Trap` with the reason: 1 `unreachable`, 2 division by zero, 3
  overflow, 4 outside memory, 5 to 7 a wrong entry of the table, 8 no stack left. After a
  trap only a new `wasm_call` runs anything.
- `Host` means that the module called the imported function with that number. Its arguments start at
  `stack[m[FRAME]]`, and the caller puts the result there. The command knows one such function,
  `env.write(at, size)`, which writes bytes to standard output.
- The caller limits the steps, the memory (`mem.len()`) and the depth (`stack.len()`), so no
  module can hang or use up the host. One step does a bounded amount of work, except
  `memory.grow`, which clears the new pages.
- **Instructions that calculate with floating point are checked, but running one ends with `Float`.**
  Loads, stores, constants and the reinterpretation of floats work.
- Memories, tables and globals cannot be shared between modules. The caller can set an
  imported global before `wasm_open`. An imported memory or table is a new one of the declared
  size.
- A function has at most 50,000 locals and 65,519 cells, and a type at most 1000
  parameters. The translated module has at most 2^24 words.
- Later additions to WebAssembly are refused, also the sign extension that compilers use by default.
  With clang, use `-mcpu=mvp`.

The translator is a compiler, and its result is not proven to be right. It does not have to be.
`wasm_load` ends with one pass over the finished table, `finished`, which refuses every word that `wasm_run` could not run
safely. This pass is proven, and `wasm_run` relies on nothing else:

- each cell that an instruction names lies in the largest frame of the module, and every call needs
  room for such a frame;
- each jump leads into the code. Second words and rows of a jump table read as `unreachable`, so every
  word of the code is safe to run;
- return addresses grow down from the far end of `stack`, where no instruction can write.

`module_safe` in [wasm](examples/wasm.pel) says this for a loaded module, `machine_safe` for a stopped machine. The
caller has four duties: do not change `m` after `wasm_load`, except the value of an imported global (cell
`m[GLOBALS] + 2 * k`); give the same `m`, `stack` and `mem` to every `wasm_run` of one call; write only
the arguments and the answers of host functions into `stack`, inside the frame at `m[FRAME]`; and start
with a call of `wasm_load`. A `stack` shorter than the largest frame gives `Trap` with 8.

[A test](tests/wasm.py) evaluates the conditions on random modules while they run, and opens them with other
texts. [Another](tests/wasm_table.c) runs random tables that `finished` accepts, between guard pages.
[A third](tests/wasm.c) compares random programs with a simple evaluation in C and loads damaged modules.

Time in ms on an M4 Pro for C programs compiled to WebAssembly with clang 22.1.8 `-O2 -mcpu=mvp`,
minimum of 15 to 45 runs on a busy machine (load 63 to 78). wasm3 is commit 28ecb9a, built with `-O3`. Liftoff
is the fast compiler of Node 24.19.0 and TurboFan its optimizing one. This Node has no WebAssembly
interpreter: `--jitless` removes WebAssembly. Pel, wasm3 and C show processor time, Node elapsed time.

| Program | Pel | wasm3 | Liftoff | TurboFan | C |
| --- | ---: | ---: | ---: | ---: | ---: |
| hash loop, 64-bit | 20.5 | 11.8 | 6.7 | 6.2 | 5.5 |
| recursive calls | 12.0 | 15.8 | 3.9 | 1.1 | 1.7 |
| sieve, 4 MiB | 47.2 | 32.6 | 8.1 | 5.1 | 3.1 |
| quicksort of 262,144 numbers | 64.5 | 54.6 | 21.7 | 14.6 | 13.6 |
| matrix product | 29.4 | 19.2 | 2.7 | 1.7 | 1.6 |
| calls through a table | 18.0 | 26.4 | 6.2 | 4.2 | 2.3 |
| CRC-32 with a table | 14.8 | 11.8 | 6.2 | 5.8 | 5.1 |
| random `switch` | 46.8 | 34.8 | 48.2 | 17.6 | 12.3 |

### Queries over columns

[column_run](examples/column_run.pel) runs a query over tables in memory: it filters,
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

The exact fields are in [the test header](tests/column.h) and its
[test](tests/column.c).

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

#### Several threads

[column_threads](examples/column_threads.pel) runs the same plans with up to `count`
[threads](#threads) and gives the same rows in the same order:

```
column_threads(out: &mut [u64], work: &mut [u8], data: &[u8], plan: &[u64], count: usize, threads: &mut Threads) -> (Answer, usize)
```

- A pass is divided into ranges of at least 65,536 rows if it ends in one `GROUP`, one `KEEP`
  or one `EMIT` without a limit. Passes with `INTERN`, and an `EMIT` after a `PROBE` that can
  give several rows, run in the caller.
- **Rows of a join table and groups are joined by the hash of the key.** Each part sorts what
  it found into one list for each thread. In a second [block](#threads) each thread takes its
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

#### The command

[column_tool](examples/column_tool.pel) loads CSV files and runs one query:

```sh
python3 -IB core/program.py core/examples/column_tool.pel column \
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
[column_print](examples/column_print.pel) writes the result. It is safe in the same sense for
every number of rows and every value, right or wrong. Nothing is proved about running the
query.

### ChaCha20-Poly1305 and X25519

**Do not protect real data with this code.** It has no proof, and nobody has reviewed
these programs for use in production. They exist to test the language. The same holds
for [TLS](#a-server-for-tls-13).

[chacha](examples/chacha.pel) encrypts and authenticates messages as RFC 8439
describes, and [poly](examples/poly.pel) computes Poly1305 alone.
[curve](examples/curve.pel) computes the shared secret of RFC 7748.

```
chacha_seal(out: &mut [u8], secret: &[u8], extra: &[u8], text: &[u8]) -> Seal
chacha_open(out: &mut [u8], secret: &[u8], extra: &[u8], text: &[u8]) -> Seal
chacha20(out: &mut [u8], secret: &[u8], count: usize, text: &[u8]) -> Seal
poly1305(tag: &mut [u8], key: &[u8], text: &[u8]) -> Poly
x25519(out: &mut [u8], secret: &[u8], point: &[u8]) -> Curve
```

- `secret` holds the 32 bytes of the key and then the 12 bytes of the nonce. A
  nonce must never be used twice with the same key. The program cannot check this.
- `chacha_seal` writes the encrypted text and then the tag of 16 bytes. `extra` is
  authenticated but not encrypted. The output cannot replace the text in place.
- `chacha_open` checks the tag before it writes anything. After `Forged`, and after
  every other error, `out` is unchanged.
- `Shape` means that the secret does not have 44 bytes or that the text is too short
  for a tag. `Space` means that `out` is too short, and `Long` that the text needs
  more than 2^32 blocks.
- `x25519` takes 32 bytes for each input, the public point 9 included. `Zero` means
  that the shared secret is zero, which happens only for points of small order. A
  protocol should stop there.
- After the call, no key and no intermediate value is left on the stack or in a
  register: the functions are marked [`cleared`](#clearing-what-a-call-leaves-behind).
  That section says what this does not cover.

No branch and no address should depend on a key or a text, apart from the answers
`Forged` and `Zero`. No contract can say this yet.

The machine code has only these two branches on secret values. Arm promises data
independent timing for the instructions on a list, while the DIT bit of the processor
is set, which is up to the caller.

In `chacha20`, `chacha_seal`, `chacha_open`, `poly1305` and `x25519`, every
instruction that works on a secret is on this list. Values that do not fit into the
general registers wait on the stack, or in vector registers while another function
runs.

[A check](tests/leaks.py) follows the secrets through the machine code. A test fails
if there is another branch or an address that depends on a secret, or an instruction
with a secret that is not on the list. The check is not a proof.

**Open question:** in a statistical test on an M4 Pro, `poly1305` with a key of
zeros differs by about 0.1 ns for each call from other keys, also with DIT set. The
C version does not. The machine code has no branch, address or division that
explains it. The `fmov` do not explain it either: with `ins` and `umov` in their
place, which are on the list, the difference stays. So the cause is not known.

The specification functions state the result of the RFCs. The compiler has not
checked them against the code. [A script](tests/crypto.py) evaluates them on the
vectors of the RFCs. The tests compare the programs with the same vectors, with
C versions for short and random inputs and with changed messages, with guard pages
around the slices. [Another test](tests/limbs.c) gives the field operations the
largest limbs that they allow, because random points almost never lead there.

Speed on an M4 Pro on a shared machine, minimum of many runs. C is a plain version
with `clang -O3`, OpenSSL is 3.6.5 from Homebrew.

| | Pel | C | OpenSSL | OpenSSL without vectors |
| --- | ---: | ---: | ---: | ---: |
| `chacha_seal`, 64 bytes, GB/s | 0.28 | 0.38 | 0.31 | 0.31 |
| `chacha_seal`, 1 KiB | 0.54 | 0.69 | 1.68 | 0.71 |
| `chacha_seal`, 16 KiB | 0.57 | 0.73 | 2.12 | 0.77 |
| `x25519`, per second | 39,200 | 60,500 | 52,400 | 52,400 |

### A server for TLS 1.3

**Do not protect real data with this code.** It has no proof, and nobody has reviewed
these programs for use in production.

[tls](examples/tls.pel) is the server side of RFC 8446 as a machine of states. It has
no socket, no clock and no source of random bytes: bytes go in, bytes come out.

```
tls_open(t: &mut [u8], fresh: &[u8]) -> Tls
tls_accept(t: &mut [u8], out: &mut [u8], input: &[u8], id: &[u8]) -> (usize, Tls)
tls_receive(t: &mut [u8], out: &mut [u8], input: &[u8]) -> (usize, Tls)
tls_send(t: &mut [u8], out: &mut [u8], text: &[u8]) -> (usize, Tls)
tls_end(t: &mut [u8], out: &mut [u8]) -> (usize, Tls)
tls_made(t: &[u8]) -> usize
tls_alerts(t: &[u8]) -> (usize, usize)
```

**`fresh` must hold 64 new random bytes for every connection**, from the source of the
operating system. 32 of them become the random number of the server and 32 its private
key for this connection. With the same bytes twice, two connections share a key, and
one of them can give away the other. The program cannot check this; it only refuses a
random number of zeros.

- `t` holds one connection in 8,896 bytes. `id` is the 32 bytes of the Ed25519 key,
  then each certificate with its length in three bytes before it, the own one first.
  `out` needs 16,640 bytes, in `tls_send` 22 more than the text for every 8,192 bytes.
- `tls_accept` runs the handshake until it says `Open`. Then `tls_receive` takes over.
  Both read at most one record and return how many bytes they used. `tls_made` says how
  many bytes they wrote. `Need` asks for more input, `Go` for the next call.
  `tls_send` takes as much of the text as `out` has room for and returns how much.
- `Send` means that `out` is for the socket, `Data` that it is text of the client.
  After `Fail`, send what is in `out` and close the socket. `tls_alerts` returns the
  alert that was sent and the one that was received.
- `End` means that the client sends nothing more. `tls_end` ends the own side.
  `Wrong` means a wrong call, for example `tls_send` before `Open`, or an `id` that does
  not fit. `Space` means that `out` is too short; nothing has changed then.
- What the calls write must reach the socket in the order of the calls and only once.
  `tls_receive` may run while older bytes still wait.
- `t` holds no addresses, so it may move. Then set the old copy to zero. **Two copies
  that both send would use a nonce twice**, and that breaks the encryption.
- After `Fail` the keys are already gone. If the socket does not take the alert, close it.

It speaks one version, one suite (`TLS_CHACHA20_POLY1305_SHA256`), one group (X25519)
and one kind of certificate (Ed25519, up to about 8,000 bytes in total). It asks for a
new hello if the client offers X25519 without a share, and it takes new keys when the
client asks for them. There is no resumption, no early data and no certificate of the
client. Everything else ends with the alert of the RFC. A hello above 8,192 bytes ends
with `illegal_parameter`. Extensions that the server does not use, such as the names of
hosts and protocols, are not answered and not checked further. A client that sends early
data gets `bad_record_mac`. Browsers usually do not take Ed25519 certificates.

No text of the client comes out and `tls_send` refuses before the Finished message of the
client is right. Keys are set to zero in `t` as soon as they are no longer needed, and
all of them at the end. **Copies can stay in registers and on the stack.** The compiler
moves values there, and the language has no way to clear them yet. The last text that
`tls_send` sealed stays in `t` until the next one or the end.

The other new programs are [sha512](examples/sha512.pel),
[hkdf](examples/hkdf.pel) (`hmac_sha256`, `hkdf_expand`) and
[ed25519](examples/ed25519.pel):

```
ed25519_public(out: &mut [u8], seed: &[u8]) -> Ed
ed25519_sign(out: &mut [u8], seed: &[u8], text: &[u8]) -> Ed
```

`ed25519_sign` computes the public key from the seed itself. With a public key from the
caller, two signatures of one text under different keys would give away the secret.

[The check](tests/leaks.py) follows the keys through the machine code. It finds no address
that depends on a key and three branches: a forged record, a wrong Finished and a shared
secret of zero. **The check does not see branches on the type and the padding of a
decrypted record**, because it counts `out` and the buffer for messages as public. These
branches exist, and the RFC allows them.

[The tests](tests/tls.py) contain a client of their own that sends wrong messages. They
change every byte of the hello, of the Finished message and of a record, cut all three
at every byte, compare the keys with RFC 8448 and the signatures with RFC 8032, and run
the server on the loopback address against `openssl s_client` and the `ssl` module of
Python.

### Hashes, lists, sets and sorted sets

`serve_more` finds these commands in [containers](examples/containers.pel).
**Only three small functions of the pool have a proof.** `serve.pel` keeps these
types in its log. `server.c` runs without a pool when it has a log, and answers
these commands with the `OOM` error.

- Hashes: `HSET`, `HSETNX`, `HMSET`, `HGET`, `HMGET`, `HDEL`, `HLEN`, `HEXISTS`,
  `HSTRLEN`, `HGETALL`, `HKEYS`, `HVALS`, `HINCRBY`, `HINCRBYFLOAT`, `HSCAN`,
  `HRANDFIELD`, and for the expiry of single fields `HEXPIRE`, `HPEXPIRE`,
  `HEXPIREAT`, `HPEXPIREAT`, `HTTL`, `HPTTL`, `HEXPIRETIME`, `HPEXPIRETIME`,
  `HPERSIST`, `HGETDEL`, `HGETEX`, `HSETEX`.
- Lists: `LPUSH`, `RPUSH`, `LPUSHX`, `RPUSHX`, `LPOP`, `RPOP`, `LRANGE`, `LINDEX`,
  `LLEN`, `LTRIM`, `LSET`, `LINSERT`, `LREM`, `LPOS`, `LMOVE`, `RPOPLPUSH`, `LMPOP`, and
  the forms that wait: `BLPOP`, `BRPOP`, `BLMOVE`, `BRPOPLPUSH`, `BLMPOP`.
- Sets: `SADD`, `SREM`, `SCARD`, `SMEMBERS`, `SISMEMBER`, `SMISMEMBER`, `SPOP`,
  `SRANDMEMBER`, `SMOVE`, `SINTER`, `SUNION`, `SDIFF`, their `STORE` forms,
  `SINTERCARD`, `SSCAN`.
- Sorted sets: `ZADD`, `ZINCRBY`, `ZREM`, `ZSCORE`, `ZMSCORE`, `ZCARD`, `ZCOUNT`,
  `ZLEXCOUNT`, `ZRANK`, `ZREVRANK`, `ZRANGE`, `ZRANGESTORE`, the older range
  commands, `ZREMRANGEBYRANK`, `ZREMRANGEBYSCORE`, `ZREMRANGEBYLEX`, `ZPOPMIN`,
  `ZPOPMAX`, `ZMPOP`, `ZRANDMEMBER`, `ZSCAN`, `ZUNION`, `ZINTER`, `ZDIFF`, their
  `STORE` forms, `ZINTERCARD`, and the forms that wait: `BZPOPMIN`, `BZPOPMAX`,
  `BZMPOP`.

A command that has to wait changes nothing. `session_serve` returns `(0, 0)` with
`x[3] = 5` and the time in milliseconds in `x[4]` (0 means forever). The host
keeps the request and repeats it when the word at `t[POOL] + 1032` has changed,
which happens when a list, sorted set or stream appears or a stream gets an entry.
The client that has waited longest comes first. Before each repetition the host
writes the value of that word at the start of the round into `x[4]`. When
`XREADGROUP` with `CLAIM` waits, `x[8]` is the earliest time at which such commands
should be repeated as well. The host sets it back to 0 then. A list that
another waiting client filled in this round is then left for the next round, as in
Redis. When the time is over, the host sets `x[0] = 6` and calls
once more for the reply. Inside `MULTI`, and through `serve_more`, these commands
answer at once. `server.c` and `serve.pel` do this. `cache.py` lets six clients wait in random
order on this server and on Redis and compares who gets what.

A hash whose fields and values take at most 128 bytes lies in the record of its key:
a byte with the number of fields, then each field and value with its length. If that
would make 8 bytes, a zero byte follows and the first byte has its highest bit set.
A command copies the hash to a fixed place at the start of the pool, works on it
there like on a table, and writes it back. A hash that grows beyond 128 bytes moves
to the pool and stays there. `small_right` states the conditions.

A hash gets room for deadlines when its first field gets one: it moves to the pool,
and each field takes 8 bytes more. Its root holds a time that no deadline of its
fields comes before. A tree in the pool, the agenda, orders these hashes by that time.
Every command first removes the due fields of a few hashes, and a command on a hash
removes the due fields of that hash before it reads. The log keeps deadlines as
absolute times, and it notes each removal with its time, so a restart removes the same
fields. `slots_later` and `agenda_whole` in [kinds](examples/kinds.pel) state the
conditions. [hash_time](examples/hash_time.pel) has the commands.
**Nothing of this is proven.**

The record of every other such key holds an 8-byte reference to a root in the
[pool](examples/pool.pel), the last part of `m` from `t[POOL]` on. `kinds_open`
prepares it. The elements lie in blocks of the pool:

- A hash or set is a [table](examples/table.pel) of buckets. A bucket is one
  block that packs about 16 elements. The table grows and shrinks by one bucket
  at a time.
- A list is a [tree](examples/row.pel) whose leaves pack elements up to about
  1 KB. Inner nodes count the elements below them, so any index takes one walk
  down.
- A sorted set is a tree ordered by score, then member. With more than one leaf
  it also has a table from member to score.
- Elements above 512 bytes have a block of their own.

Scores are doubles. [real](examples/real.pel) adds them with integer
instructions, and `test_real` compares it with the processor on ten million
pairs.

Other small values are one block and large ones many blocks of the same kind, so no
command converts them. A root is alive as long as a record refers to it.
`DEL`, `SET`, expiry and eviction only end the record. Later commands that
create a container look at a few roots and free those without a record.

A command makes room first and then opens its keys. `kinds_ready`, `record_room` and
`cache_room` can drop any key, also one that this command uses. A command that must
look at a key to know its need opens it again afterwards, and the key may be gone.
So between the last time that a command makes room and its end, nothing is dropped:
`t[EVICTED]` does not change when `record_store` writes a record. Only a build with `HARSH` checks this. Nobody has
proved it. Commands on strings may drop keys when they store, but the log has their
value and not the command. `RESTORE` and scripts run several commands, and the rule holds for each.

The conditions that each command must keep are `spec fn` next to the code:
`pool_whole` in [pool](examples/pool.pel), `table_whole` in
[table](examples/table.pel), `row_whole` and `row_ordered` in
[row](examples/row.pel), and `kinds_whole`, `record_right` and `records_differ` in
[kinds](examples/kinds.pel). `owned` counts references: each block in use has
exactly one, and no reference leads anywhere else. A root without a record is
allowed until it is freed. This costs memory for a while, but is not an error.
Three functions of the pool are proved: `pool_class`, `pool_link` and
`pool_unlink` set the links of a free list as stated and change no other byte.
[conditions.py](tests/conditions.py) evaluates the text of these functions on the
memory of a running store. It also damages the memory and compares the verdict
with `kinds_right`.

`kinds_right` checks the whole structure while the program runs: blocks follow
each other without a gap, free neighbours are joined, every used block has
exactly one owner, counts are exact, an element is in the bucket of its hash and
only once, and every record has its own root. `test_blocks` compares the pool,
the table and the tree with plain arrays, and finds six faults put in on
purpose. `test_containers` sends random commands to this code and to
redis-server and compares every reply, errors included. It also fills small
stores with eviction and expiry, repeats every log entry on a second store and
compares all keys.
A second build has `HARSH` in [pool](examples/pool.pel) set to 7. There one of eight
calls that make room drops every key, and freed blocks are overwritten.

Processor time per command with 100 commands per read, one million commands on
one million names, Apple M-series, redis-server 8.6.0:

| Command | Pel | Redis | Memory, Pel | Memory, Redis |
| --- | --- | --- | --- | --- |
| `HSET`, one large hash | 570 ns | 870 ns | 21 MB | 40 MB |
| `HGET`, one large hash | 480 ns | 650 ns | | |
| `HSET`, many hashes with one field | 630 ns | 810 ns | 46 MB | 70 MB |
| `HGET`, many hashes with one field | 480 ns | 490 ns | | |
| `SADD`, one large set | 460 ns | 710 ns | 12 MB | 21 MB |
| `ZADD`, one large sorted set | 1480 ns | 2140 ns | 39 MB | 47 MB |
| `ZSCORE` | 530 ns | 630 ns | | |
| `ZRANK` | 810 ns | 1400 ns | | |
| `ZRANGE` of 10 elements | 630 ns | 790 ns | | |
| `ZINCRBY` | 1950 ns | 2410 ns | | |
| `RPUSH`, one list | 270 ns | 460 ns | 11.4 MB | 12.4 MB |
| `LINDEX` in the middle | 310 ns | 1460 ns | | |
| `LRANGE` of 10 elements | 500 ns | 1800 ns | | |
| `LPOP` | 320 ns | 550 ns | | |

A hash with one field of 5 and 10 bytes takes 70 bytes, in Redis 98. With five
short fields it is 112 against 146, with ten 160 against 198.

With a deadline on one of five short fields a hash takes 340 bytes, in Redis 267. Such
a hash has left the small form. `HEXPIRE` takes 2050 ns against 2400 there, `HTTL`
700 against 950, `HSETEX` 1150 against 2100, and `HGET` 500 against 700.

To change all fields or none has a price. Instructions per command, before and now, in
hashes of 500 fields for 100 fields and of 5000 for one:

| Command | Before | Now | Change |
| --- | --- | --- | --- |
| `HSET`, 100 values that change their length | 185219 | 219508 | +19 % |
| `HPEXPIREAT`, 100 fields | 219972 | 236183 | +7 % |
| `HGETEX` with a deadline, 100 fields | 292081 | 308746 | +6 % |
| `HSET`, one value that changes its length | 4883 | 5091 | +4 % |
| `HSET`, 100 new fields | 264239 | 273467 | +3 % |
| `HSET`, one new field | 5929 | 6052 | +2 % |
| `HSET`, 100 values of the same length | 146113 | 146750 | +0.4 % |
| `HSET`, 100 fields of a hash with deadlines | 209411 | 164437 | -21 % |
| `HSETEX`, 100 fields | 410710 | 297396 | -28 % |

The machine was busy, so single numbers vary by about a third.

Differences from Redis:

- `LSET` refuses an index above 32 bits. Redis cuts it to 32 bits.
- The order of `HGETALL`, `SMEMBERS` and scans differs, and a scan returns whole
  buckets.
- A score of `-0` is stored as `0`. Redis shows `-0` in the reply of `ZADD INCR`
  and `ZINCRBY`.
- Scores are always written as the shortest text that reads back the same.
  Redis writes up to 17 digits in some replies.
- A field of a hash is gone at its deadline. Redis keeps it until its cleaner comes, and
  until then `HLEN` and `HDEL` count it and `HEXPIRE` brings it back.
- `HINCRBYFLOAT` adds decimal numbers exactly. Redis adds binary numbers, so its
  last digits can differ.
- A radius of 0 finds the member it starts from. Redis finds it on macOS but not
  on Linux for Arm, where its own rounding moves the member by up to 3 nm.
- Ranges by `LEX` need equal scores. With different scores the result is undefined
  in Redis, and it differs here.
- `OBJECT IDLETIME` is always 0.
- `DEBUG quicklist-packed-threshold` is accepted and changes nothing.
- `DEBUG RELOAD` takes no options. It sends every value through `DUMP` and `RESTORE`
  in place and writes no file.
- `DEBUG` cannot be used inside `MULTI`.
- The memory limit counts records, elements and 4 KiB for the server itself.
- `ZUNION` and `ZINTER` add the scores of more than 64 keys in the given order.
  Redis starts with the smallest key, so the last digit can differ.
- `OBJECT ENCODING` follows the present size. Redis keeps the large form when a
  key shrinks again.
- A full pool answers the `OOM` error, or drops keys of containers if eviction is
  on. If memory ends in the middle of a command with many elements, the elements
  before stay, the reply is the error, and the log holds what was applied. This is
  not so for `SADD` and for hashes: they change all elements or none.
- **`GEOSEARCHSTORE`, and `GEORADIUS` and `GEORADIUSBYMEMBER` with `STORE` or `STOREDIST`, can
  lose the target.** If the pool is full and eviction is off, the reply is `OOM`, but the old target is gone and a
  part of the new one may be there. Redis keeps the old target.
- The pool does not move blocks. It uses at most 16 GiB, because the size of a free
  block has 30 bits. More memory than that stays unused.

### Streams

[stream](examples/stream.pel) has `XADD`, `XLEN`, `XRANGE`, `XREVRANGE`, `XDEL`,
`XTRIM`, `XSETID` and `XCFGSET` with their options. [group](examples/group.pel) has `XREAD`,
`XREADGROUP`, `XGROUP`, `XACK`, `XPENDING`, `XCLAIM`, `XAUTOCLAIM`, `XACKDEL`,
`XDELEX` and `XINFO`. **Nothing in them is proven.** [entries](examples/entries.pel)
and [peers](examples/peers.pel) hold the layout and its conditions as specification
functions (`stream_whole`, `group_right`). `kinds_right` checks them while the
program runs, and `conditions.py` compares both after random damage.

A stream is a tree of blocks with many entries, in the order of their IDs. The time
part of an ID is the key of the tree, so an ID is found like a score in a sorted
set. A stream keeps up to 15 different lists of field names. An entry with a known
list stores only its values.

A group keeps its pending entries in a tree by ID, each with the time, the number of
deliveries and the consumer. Each consumer keeps a second tree with only its own
IDs, so reading its history or removing it does not look at the entries of others.

`XADD` with `IDMP` or `IDMPAUTO` adds an entry once, however often a producer sends it.
[ledger](examples/ledger.pel) remembers for each producer the IDs it sent: a table from
its ID to the ID of the entry, and a tree by the ID of the entry, from which the oldest
go first. The log keeps this table, also after a rewrite, so a repeated request is
found after a restart. `ledger_whole` states the conditions.

`test_containers` compares random commands with redis-server, `test_cache` clients
that wait, and `durable.py` the state after a restart.

Measured beside Redis 8.6.0 with a million entries, processor time of the server,
through one connection with 1000 commands at a time, on a busy machine:

| Command | Pel | Redis |
| --- | ---: | ---: |
| `XADD`, one short field | 640 ns | 1000 ns |
| `XRANGE` of one ID | 2000 ns | 3600 ns |
| `XRANGE` with `COUNT 10` | 2800 ns | 6300 ns |
| `XREAD` of the last entry | 1400 ns | 5800 ns |
| `XDEL` | 1500 ns | 3700 ns |
| `XREADGROUP` with `COUNT 1` | 3800 ns | 6500 ns |
| `XACK` | 2600 ns | 3600 ns |
| `XCLAIM` with `JUSTID` | 2900 ns | 4400 ns |
| `XADD` with `IDMP`, one producer | 1550 ns | 1550 ns |
| `XADD` with `IDMP`, 1000 producers | 3500 ns | 1800 ns |
| Bytes for each ID kept, 1000 producers | 31 | 113 |
| Bytes per entry: one short field | 18.9 | 17.4 |
| Bytes per entry: three short fields | 36.4 | 41.7 |
| Bytes per entry: one field of 200 bytes | 224 | 220 |
| Bytes per pending entry | 43 | 323 |

Differences from Redis:

- `COPY` leaves out what `XADD` with `IDMP` has remembered, as in Redis.
- `CONFIG` has no `stream-idmp-duration` and `stream-idmp-maxsize`. The start values
  are 100 seconds and 100 IDs.
- `XREADGROUP` with `CLAIM` and `BLOCK` wakes up when a pending entry becomes old
  enough. If another client makes the entry older with `XCLAIM` and `IDLE` or `TIME`,
  it can notice that late.
- `XREADGROUP` with `CLAIM` returns entries that were delivered in the same
  millisecond in the order of their IDs. Redis returns them in the order of delivery.
- `XREADGROUP`, `XCLAIM` and `XAUTOCLAIM` do not answer `OOM` when the pool is full. They
  hand out fewer messages. The rest stays undelivered or with its old consumer.
- A client that waits in `XREADGROUP` for a key that expires gets the error with the
  next command that changes something.
- A client that waits in `XREAD` with `$` for a key that is deleted, and then
  replaced by another stream with smaller IDs, gets the entries of that stream.
- A client waits for a key, another client gives the key a value of another type, and
  `SORT` with `STORE`, `ZUNIONSTORE`, `GEOSEARCHSTORE` or a similar command replaces it
  by a list or sorted set. The waiting client gets its element. In Redis it goes on
  waiting although the element is there.
- `XINFO STREAM` counts nodes as if each held 100 entries.
- Trimming with `~` removes whole hundreds of entries, or all of them. Redis
  removes whole nodes, whose size also depends on the bytes, so the number of
  removed entries can differ.
- `LPOP` and `RPOP` with a count and `LMPOP` are logged as `LTRIM`, `ZPOPMIN`,
  `ZPOPMAX` and `ZMPOP` as `ZREMRANGEBYRANK`, so a load needs no room for the elements.
- `XADD` with an ID that the server chose, or with trimming, is logged with the
  final ID, and trimming as its own `XTRIM` with the exact length.
- Reading the own history with `XREADGROUP` raises the number of deliveries, as in
  Redis. Here the log keeps it, as one entry with the first and the last ID, so a restart
  does not lower the number. Redis does not log it and does not count it in
  `rdb_changes_since_last_save`.

### An ordered store in one file

[btree](examples/btree.pel) keeps keys in order in a B-tree on disk. A committed
write stays when the program or the machine stops at any moment. **It has no
proof yet**, not even for memory safety.

```sh
python3 -IB core/program.py core/examples/btree_tool.pel btree \
  --room area=268435456 --room room=134217728 --out btree
./btree data.db put colour blue
./btree data.db get colour
printf 'a\t1\nb\t2\n' | ./btree data.db load
./btree data.db scan a
./btree data.db check
```

`back` lists downwards from a key or from the end. `del` removes a key. `load`
reads lines with a key, a tab and a value, commits after every 100,000 lines or
after the given number, and prints how many are confirmed. `check` reads the
whole tree and the free lists. The status is 1 for a missing key and 2 for damage
or a failed call.

| Function | Use |
| --- | --- |
| `btree_open`, `btree_close` | open or create a file, for changes or only for reading |
| `btree_get`, `btree_put`, `btree_delete` | one key |
| `btree_commit`, `btree_undo` | keep or drop all changes since the last commit |
| `btree_seek`, `btree_edge`, `btree_step`, `btree_value` | move a cursor to a key or an end, then one key in either direction |
| `btree_keep`, `btree_leave` | let a cursor see the last committed state while changes go on |
| `btree_check` | check order, checksums, and that each page is used once |

The caller gives two slices: 8 MiB of cells and 512 MiB of pages is one choice,
552 KiB of pages the least. Pages stay in memory until others need the room, and
a transaction may be larger than the memory. Results of the cursor are offsets in
the page memory, valid until the next call.

- A key has 0 to 512 bytes, a value up to 1 GiB. Above 1000 bytes together the
  value lies in pages of its own.
- Pages have 4096 bytes and a checksum. A page that belongs to the last commit is
  never overwritten. A parent holds the number and a stamp of each child, so a
  lost or misplaced write is found too.
- A commit writes the changed pages and one of two root records, then syncs once.
  If it wrote more than 256 pages, it syncs before the record as well. Opening the
  file takes the newer record if its pages are complete, and the other one
  otherwise. The assumptions about the disk are those of the log below.
- Damaged pages, a cut file and a full disk give an error. Each page is checked when it
  is read from the file, also for cells that lie over each other.
- `btree_open` reports in a cell if it dropped an unfinished commit. Damage to the
  last small commit looks the same until `btree_close`.
- One process opens the file at a time, and one transaction runs at a time.
- The file never gets shorter. Free pages are used again.

Nanoseconds for one operation, 1,000,000 keys of 16 bytes, values of 100 bytes, all
pages in memory, M4 Pro, best of 5 on a busy machine. SQLite 3.53.4 runs with a WAL,
`synchronous=full`, `fullfsync=1`, a table without row numbers and prepared
statements:

| Operation | Pel | SQLite |
| --- | ---: | ---: |
| put in order, 100,000 in a transaction | 224 | 1,052 |
| put at random, 100,000 in a transaction | 1,436 | 3,488 |
| get at random | 555 | 1,486 |
| scan forward | 34 | 118 |
| put with one commit each | 4,293,640 | 4,363,575 |

SQLite does much more for each call: it has types, SQL and several processes. The
file of the store is larger, up to about 2.4 times here, because changed pages go
to new places. A small commit writes about six pages, SQLite one or two.

The conditions of a page, a file and the page cache are specification functions in
[btree_page](examples/btree_page.pel) and [btree_check](examples/btree_check.pel).
[btree_specs.py](tests/btree_specs.py) turns them into C, and the test evaluates
them between random operations. They agree with `btree_check` on pages with changed
bytes and a corrected checksum. That recovery finds the last commit is not among
them: contracts cannot speak about the content of a file yet.

[A test](tests/btree.c) runs random changes against a model on a simulated disk,
checks the whole file after each commit, and stops the store at each write and
sync of a workload, with lost, torn and reordered writes. It also changes bytes in
files. [Another](tests/btree.py) kills the command while it loads.

### Limits of the string commands

Differences from Redis:

- Inline commands accept quotes only around a whole argument and no escapes.
  A NUL byte ends the arguments of the line. Redis 8.6.0 stops answering when a
  NUL byte comes before the line feed.
- Every line of a `*` request and every bulk string must end in CRLF. Redis does
  not look at the byte after CR, or at the two bytes after a string.
- A request has at most 1048576 arguments. Redis allows 2147483647.
- There is one database. `SELECT 0` works. `MOVE` and `SWAPDB` do not exist.
  After a `SELECT` with another number the connection is blocked: it serves only `SELECT`,
  `PING`, `INFO`, `AUTH`, `HELLO`, `RESET` and `QUIT`, and every other command gets an error, until
  `SELECT 0` or `RESET`. This differs from Redis on purpose. A client that ignores the
  error of `SELECT` goes on in database 0, which would mix the data of two databases or
  empty the wrong one. In `MULTI` such a `SELECT` is refused at once and
  `EXEC` runs nothing. A script that catches the error can call nothing but `SELECT` and
  `PING` until it selects 0; its connection is not blocked.
- `INCRBYFLOAT` calculates in decimal and rounds to 17 digits after the point, a
  tie to the even digit, so 1 plus 0.1 is 1.1. Redis uses the `long double` of its machine. Hexadecimal
  numbers are an error, and a value has less than 310 digits before the point.
- `SETRANGE`, `SETBIT` and the like write the whole value again.
- `OBJECT ENCODING` says what Redis uses for a new key with the same content.
  Redis keeps the larger form when a value shrinks. `OBJECT IDLETIME` is always 0.
- [geo](examples/geo.pel) computes sine, cosine and arcsine with whole numbers. A
  distance can differ from Redis in the last digits of a 64 bit number, so in the
  fourth digit after the point now and then. Members at equal distances can come
  in another order.
- `DUMP` writes the plain forms of version 9 of the RDB format, without
  compression, and streams as type 21, which Redis reads since 7.2, or as type 26
  after `XADD` with `IDMP`. `RESTORE` reads the forms that Redis 8.6.0 writes, and
  streams of types 15, 19, 21 and 26. It checks `IDLETIME` and `FREQ` and ignores
  them.
- The sparse form of a HyperLogLog has at most 3,000 bytes.
  `hll-sparse-max-bytes` cannot be set. `PFSELFTEST` is missing, and
  `PFDEBUG SIMD` always answers `disabled`.
- In a script, Redis sorts a set for `SORT` with `BY nosort`. `serve` keeps its own
  order there.
- `SORT` with `ALPHA` compares whole elements by their bytes. Redis stops at a
  NUL byte and uses the order of the locale.
- `BITFIELD` with `OVERFLOW SAT` and a number near -2^63 stores the smallest value
  of the field. Redis stores the largest one, because its own check overflows.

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
| header | `PELLOG2\n`, generation, length of the part that was synced before the file got its name, check |
| frame | length of the entries, sequence number, time in ms, entries, zeros up to a multiple of 8, check |
| entry | kind (1 byte), key length (4), value length (4), deadline (8), key, value |

Files that start with `PELLOG1\n` have the same form and are still read. A
program that meets an unknown version or an unknown kind of entry stops with an
error.

| Kind | Meaning |
| --- | --- |
| 1 | put a string |
| 2 | drop a key |
| 3 | new deadline of a key, 0 for none |
| 4 | clear everything |
| 5 | repeat the request in the value, for types other than strings |

Hashes, lists, sets, sorted sets and streams use kind 5. The server without a C host
replays it. The C host refuses it, so it has no such types when it writes a log.

An entry of kind 1 to 4 describes a change of the state, not a command. The functions of the cache write it when they make the
change, so a command cannot forget it. A key that expires or that `--evict`
drops gets an entry too, and so it does not come back after a restart. The check of a frame covers all its words and starts from the
check of the frame before it. The first one starts from the generation, so an old
frame that shows up in a reused block does not continue the log.

One frame holds the changes of all requests that the host read in one round. The
host writes it, syncs once and then sends the replies. If a write or a sync
fails, the process stops without a reply.

For the server without a C host, [serve](examples/serve.pel), the order is
tested, not proved. On Linux, [order](tests/order.c) follows its system calls: no
reply to a `SET` leaves before its entry is written, and with
`appendfsync always` none before the sync. The parts below it are proved.
`log_put` leaves no entry waiting when it succeeds, and `sync_bytes` and
`log_swap` leave no write that is not synced. A small program made of them
answers only after the sync, also when the log changes to a new file.

`save` of the server is proved: when it succeeds and there is a log, no entry
waits, and with `appendfsync always` nothing is left to sync. `send_ready`, which
sends the replies of a round, asks for just this. That `cycle` calls the two in
this order is tested, not proved. While a script runs, `busy_round` also sends
replies. It must skip a client whose reply waits for that round, which bit 2 in
`F_LISTED` marks and `released` checks. This is tested too, not proved.

Recovery reads the header, takes the longest prefix of valid frames, applies
it and cuts the file there. Nothing expires while the log is applied, because
every removal has its own entry. The cache then goes on from the last recorded
time. It then writes the last frame
again and syncs the file and the directory before it answers any request. The
second write matters after a failed sync: the cache can hold a frame that the
disk does not have. A file whose prefix ends before the length in the header is
damaged, and the host refuses to start.

The Pel server keeps what it cuts. It first copies the part after the last valid
frame to a new file, `NAME.cut-1`, and prints one line with the place, the bytes, the
number of whole commands in the part, or "at least" a number if counting takes too
long, and the name of the file. A power cut can leave such
commands behind a gap, and so can a fault of the disk. If the copy fails, the
server does not start.

A frame can be valid and still hold a command that answers an error when it is
repeated. Then the server does not start. It prints the byte, the command, the key and
the answer. Two options help. They need `--appendonly yes`,
and the server ends after each of them:

- `--log-check yes` reads the whole log, prints each refused command, at most 100, and
  the counts, and changes nothing on the disk. The status is 1 if something is wrong.
- `--log-repair skip` leaves out the refused commands. `--log-repair cut` ends the log
  before the first one. Both first copy the old file to `NAME.before-1`. Later commands can depend
  on one that was left out. The count of later commands with the same first
  key gives a hint, no more. Both also mend a log whose synced part is damaged; a normal
  start refuses such a file.

If memory is too small for a command, the server says so. It never leaves out a command for that reason.
A rewrite of the log prints the same line once if it meets a refused command.

To shorten the log, a child process of the C host writes the live entries to a
new file and syncs it. The parent goes on with the old file, then copies the frames written in
the meantime, syncs the new file, renames it and syncs the directory. A crash
before the rename leaves the old file in place. A crash after it finds a
complete new file.

[rewrite](examples/rewrite.pel) does the same without a second process. The
synced part of the old file does not change any more, so it stands for a state.
The program applies it to a second, empty store, writes that store to the new
file, and then copies the frames written in the meantime. The server
answers requests between the steps. A step does about 1 MiB of work and four
times the bytes that the last round added to the log, so the rewrite always
catches up. The live store
is not read, so no change can be seen half. The price is address space for a
second store. Its memory is used only once a rewrite runs. If the second store
or the disk is too small, the program gives up and keeps the old file.

These functions have proofs about the machine code:

- `log_note` appends one entry and leaves the earlier ones alone.
- `log_seal` turns the waiting entries into a valid frame.
- `log_scan` returns the longest prefix of valid frames.
- `log_survives` states the link to the assumptions: if two files agree on the
  synced bytes, every frame that is valid in the first is valid in the second at
  the same place. With `log_scan`, recovery finds every synced frame.
- `log_open`, `log_head` and `log_last` write the header, read it and find
  the last frame.

`log_replay` and `log_dump` have no proof yet, and neither has the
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
mostly uses recent nodes, so most lookups stay in the cache. Nodes with a common
child are spread over 1/32 of the table. A smaller spread made large proofs slow.
The hash only affects speed: the contract does not depend on it.

The store keeps every theorem with its derivation, so it only grows. A
proof with 21 million steps needs about 3 GB.

The rules are stated in the source as specification functions. They are the
part to review: the proof shows that the machine code follows them, not that
the logic is consistent.

[checker](examples/checker/main.c) reads a proof trace and gives each step to
the kernel. It also expands arithmetic into kernel steps. The host is not
verified. It cannot make the kernel accept a wrong step, but it connects
names to nodes, so a wrong host could report a theorem under a wrong name.
Use the Pel command below instead. The C host stays as a comparison for tests.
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
  `=`, `@` and the two hidden constants are the ones the checker uses.
- Neither function promises that every valid text is accepted.

[replay](examples/replay.pel) is the rest of the checker in Pel. `trace_check`
takes the table and does the work of `checker/main.c`: types, terms,
definitions, sealed and named theorems, every rule, evidence for
substitutions and the expansion of arithmetic. `trace_begin` comes first and
clears the memory that the guarantees rest on.

- An earlier version of `trace_check` was proved as one linked image. The
  present version, with the stronger contract below, is not proved yet.
  `python3 -IB core/tests/whole.py` tries this proof and those of `trace_read`
  and `trace_names`. It needs about 3 GB of memory.
- `test_checker_helpers_*` checks each function alone, in six parts, with stubs
  in place of the functions that change memory. A caller's proof uses only the
  contract of a stub, not its body. This is faster after an edit, but the code
  of a caller differs from the code in the image.
- The contract of `trace_check` says: if it accepts, it visited every record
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
  constants belong to that type. A call never changes an earlier entry and only
  adds names that its file defines. A constant or type is used only after the
  line that defines it, or after an earlier file did.
- The parameters of a new type are in the order of their names. A type has as
  many arguments as its declaration says. The type of a constant is an instance
  of the type of its definition. The body of a definition is closed.
- In one file all `theorem` and `lemma` lines with the same name state the same.
  `hol/check.py` does not ask for this.
- The result is 0 or 1. The table and the names stay as they are. Only the first
  file after `trace_begin` can be read in the relaxed mode of `logic.trace`, in
  which statements may have free variables.
- `told` in the source states this for one line. The code that builds the nodes
  is not trusted for it: a second pass compares every line with the store.
- An audit of the contract found points that are still open. The program does
  what one expects, but the contract does not promise it:
  - `trace_check` does not promise to leave the old nodes alone. They lie in
    memory that it may write.
  - It does not say that the type of `=`, `@` and of the two constants of a new
    type is an instance of theirs, that a definition hides no type variable, or
    that `T`, `!` and the others have the standard definitions.
  - A new type could have a parameter that its predicate does not mention.
- The contract does not say what a `seal` line or a proof step does. It needs
  no zeroed memory after `trace_begin`, but other contents can make it refuse
  a valid trace.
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

[holcheck](examples/holcheck.pel) is the whole checker as a command without a C
host. It reads each file, calls the three functions and prints the number of
theorems, the number of nodes and the reported names:

```sh
python3 -IB core/program.py core/examples/holcheck.pel holcheck --out holcheck \
  --room m=6425678848 --room text=1073741824
./holcheck --logic core/examples/checker/logic.trace base.holproof arm.holproof
```

- `--logic` names the file that is read in the relaxed mode. The command refuses
  to run without it. It compares the SHA-256 of this file with that of the known
  `logic.trace`, so no other file is ever read in this mode.
- For a rejected file it prints the file, the line, the reason and the line
  itself, for example:

  ```text
  twins.trace:45: the statement differs from the theorem
    theorem twins 9 19
  ```

  A separate function finds the reason after the refusal. It has no influence on
  the result.
- Status 0 means that every file was accepted, 1 that a file was rejected, and
  2 that there is no verdict: a file could not be read, the output failed or
  there is no room. The store holds 58 million nodes, and a file can have 16.7
  million lines. It stops at the first such file.
- `--hide N` or `--hide N-M` before a file makes the constants, types and
  theorems of these earlier files unknown to it. File 1 is the first file after
  `logic.trace`. `--digest` prints the SHA-256 of the bytes that were checked.
- It copies each file before it checks it, so a later change of the file has no
  effect on the result.
- The contract counts files. It does not say what was checked: a program that
  opens no file was proved to meet it. The command is tested, but not proved.
- The printed names and counts are only tested. No contract states them.
- `text` must be larger than the largest file.
- Measured on an Apple M4 Pro that was busy with other work, in processor time
  and peak memory:

  | Files | Pel | Go checker | `hol/check.py` |
  | --- | --- | --- | --- |
  | six traces, 4 million lines | 1.2 s, 373 MB | 0.95 s, 95 MB | not measured |
  | the proof of `trace_names`, ten files, 16 million lines | 6.1 s, 1,354 MB | 3.9 s, 110 MB | 51 s with the check of the image |

  The Go checker drops terms and theorems after their last use. The store in Pel
  keeps them, 32 bytes for each node, and the text, the table and the log of the
  largest file stay in memory.

[native.py](check/native.py) uses this command as a third receiver beside Go
and Python. `core/verify.py --pel` and `core/tests/whole.py --pel` turn it on:

```sh
python3 -IB core/verify.py core/examples/find_from.pel --pel
```

- Each file sees only the files that it depends on, as in
  [receive.go](check/receive.go) and [replay.py](check/replay.py).
- The script requires the definitions and the statement that belong to the
  position of each file. It reads the image from the definitions and compares it
  with the given bytes.
- A difference between the receivers stops the run with an error. So does a run
  of `holcheck` without a verdict.
- It does not replace the Python receiver. The compiler whose proofs it checks
  also compiles the command, and neither the command nor the script is proved.
- The hash table has 128 million cells. A new node lies about three cells after the
  one before it, so the table has room for all 58 million nodes. With 64 million
  cells the search became very slow after 43 million nodes.
- Forgetting files saves nothing here: the last large file depends on all others.
  The proof of `term_admit`, 22 files with 47 million nodes, needs 2.2 GB.
- `json_check` takes about 10 s of processor time. For `term_admit`, Python needed
  220 s and this receiver 100 s in the same run on a busy machine.
- The proof of `trace_check` does not fit into its store, so there is no verdict.
  `--records` takes it.
- **The image of `trace_check` that the present compiler makes has no proof yet.**
  The source did not change since the last proof, but the compiler did. A new
  proof follows after the next change of its register use.
- `--claim FILE` with `--pel` or `--records` writes what the proof says: the
  definitions of the contract and the three final theorems, as the script reads
  them from the accepted files. Read there which function the claim is about. If
  the selected function is a small one that is only there to select something,
  the claim is about that one.

[holrecords](examples/holrecords.pel) is a second build for proofs that are too
large for `holcheck`. `core/verify.py --records` and `core/tests/whole.py
--records` use it. It calls the same proved functions as `holcheck` and adds
[parts.pel](examples/parts.pel) and [forget.pel](examples/forget.pel):

- It reads a file in parts of about 1 MB and checks each part like a file. It
  cuts only before a `begin` line, because the lines of a block refer only to
  lines of the same block. A block must fit into the 64 MB of `text`. Sealed
  theorems stay usable in the later parts of the file.
- As soon as the parts have added about a million terms and theorems, it drops the
  terms and proof steps that no later line can use. An accepted theorem stays as a
  record: its statement and hypotheses without its evidence.
- **What a record means.** A theorem of the last part holds because its evidence
  is in memory. A record holds because the checker accepted its theorem earlier in
  the same run. The memory no longer shows this. It follows by induction over the
  calls, outside of any contract: `trace_check` accepts a part, `trace_forget`
  copies its theorems, and nothing else writes a record. The loops in `parts.pel`
  and `holrecords.pel` make these calls, so a reader has to trust their order too.
  The same holds for the statements. While a part is in memory, each theorem line is
  tied to its text. For the earlier parts of a file this rests on the same argument
  on paper, so only the last part of each file is covered by contracts.
- **The command is unproven.** It is trusted like the Go and the Python receiver,
  which are not proved either. `holcheck` stays the default, and the proved kernel
  is the same in both.
- `trace_forget`, which drops terms, moves the rest and moves all tables that point
  to them, is proved with everything that it calls (`test_forgetting`). If it
  succeeds, the store is sound again: every kept term, type and definition still
  follows from the rules, every kept theorem is a record with the same statement,
  no term is there twice, and the hash table finds each one. Every node after the
  move comes from a node before it, so no record can appear from nothing. Each entry of the
  tables of constants, types, names and seals points to the moved form of the same
  term or is empty, and every other cell is as before. The lemmas are in
  [moved.pel](examples/moved.pel) and [forget.pel](examples/forget.pel). It checks
  at run time that the places in the hash table are still reachable, and gives up
  if not.
- `term_admit`, `term_derive` and `trace_check` promise that they leave old nodes
  alone and make no record. Each function of them was proved to keep this, one at a
  time and with the Go receiver only. The proofs of the linked images follow.
- Not proved: the reading in parts, and that the parts together are the file.
- In one file all `theorem` and `lemma` lines with the same name must state the
  same, also in different parts. The command keeps the statement of each name until
  the end of the file and refuses the second line otherwise.
- `trace_forget` has a contract. A test evaluates the text of every clause on
  real memory after each of four files. It also runs 13 wrong versions of the
  function and one wrong contract, and all are found. Another test compares the
  verdicts with those of `holcheck` on changed files, once with a store of 400,000
  terms and theorems. `last_begin`, `slide` and `wipe` are proved alone, outside
  the suite.
- If a part fills the store, `undo_part` takes it back. The command checks the part
  again up to the block that filled the store, drops what it can and goes on with
  that block alone. There is no verdict only if a single block needs more than the
  whole store. A `COMPUTE` step needs much of it, because the checker builds a
  theorem for each step of the evaluation.
- A block without a `define`, `seal` or another ending line is allowed inside a file.
  If a part ends right behind one, there is no verdict.
- `undo_part` is not proved. A mistake in it could let a wrong file pass. A test
  writes files with definitions, types, seals, lemmas and arithmetic, finds out
  where a checker with a small store took a part back, and plants a mistake there:
  in that part, in the block that filled the store or in the block after it. Each
  one must be refused for the reason that fits, on the same line as in `holcheck`.
- The same generator ran against 19 versions of `undo_part` that each lack one
  piece, outside the suite. It finds 15 of them. For the other four the missing
  piece should do no harm. A further test supports this for one of them. For the
  other three it is only a reading of the source.
- If too much must be kept, `trace_forget` returns `false`. The memory is then
  unusable and the command stops with status 2.
- Measured for a proof of the JSON reader with 97 million lines, 38 million of
  them in one file, on a busy Linux server:

  | Receiver | Processor time | Peak memory |
  | --- | --- | --- |
  | Go | 47 s | 466 MB |
  | `holrecords` | 146 s | 746 MB |
  | Python | 473 s | 466 MB |

  `holcheck` had no verdict after 1,074 s.
  The reader has a longer proof since then. For a version of it with 131 million lines
  `holrecords` took 264 s of processor time and 3.0 GB, and Go 64 s and 0.65 GB. Both
  accept it, and so does Python.
  The proof of SET and GET with 160 million lines takes 177 s and 983 MB.

To repeat four of the proofs yourself, build the tools and give one command for each.
Go replays every proof. `--python` adds the Python receiver and `--records` adds
`holrecords`. The answer is a JSON report, and the status is 0 only if every
receiver accepts. The first run also builds the base files.

```sh
sh core/build.sh
export PEL_MEMORY_MB=16000

# SET stores a value and GET returns it
python3 -IB core/verify.py core/tests/set_get.pel --function store_then_ask --python --records

# the JSON reader returns the values of the text
python3 -IB core/verify.py core/examples/document.pel --function json_read --python --records

# an LZ4 block
python3 -IB core/verify.py core/examples/lz4.pel --function lz4_block --python --records

# answers to ARP and UDP
target/release/pel-core select core/examples/net_udp.pel udp_step target/udp \
  core/examples/net_wire.pel core/examples/net_link.pel core/examples/net_plain.pel
python3 -IB core/verify.py target/udp/chosen.pel --python --records
```

On a busy Linux server the LZ4 proof took about a minute, SET and GET 26 minutes and
the JSON reader 36 minutes, with up to 2.7 GB of memory.

A caller cannot import a contract with a specification function yet.

The body of a lemma can use `if` and `else` to call other lemmas in separate
cases. A private function can take up to 20 argument words. The first 12 lie in
general registers, the others in vector registers, so put the slices of a hot
loop first.

General alias reasoning between dynamic offsets is outside this subset.
The compiler can reject valid programs outside its instruction, register
or proof limits.

### An example for `requires`

If no input meets the preconditions, a claim says nothing. So each proof contains an input
that meets them. The compiler searches for one, and for a prepared state, such as an open
store or a compiled pattern, it often finds none. Then name one:

```pel
pub fn last(t: &[u64]) -> usize
    requires t.len() == 4, chain(t, 3) == true, t[3] > 10
    example t.len() == 4, t[0] == 20, t[1] == 17, t[2] == 14, t[3] == 11
```

An example is a list of numbers: a parameter, a length or an element at a fixed place, `==`,
and a constant. Everything that it does not name is 0. The prover checks that this input
meets every precondition, and a wrong example is refused. An element that is named must
lie within the length that the example gives to its slice.

**The example shows that `requires` can be met, and nothing else.** It does not say that the
program is right, that the real program ever reaches this state, or that the preconditions
are the ones you want. `reference.thy` does not contain it, because the claim is the same
with every example.

### Parameters for contracts only

A claim often speaks about a value that the machine code never sees, such as "for any
key that was stored before". `ghost` declares such a parameter:

```pel
pub fn first(a: &[u8], x: usize, ghost p: usize) -> usize
    ensures result <= a.len(), p < result ==> a[p] != x
{
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), p < i ==> a[p] != x
    {
        if a[i] == x { return i; }
        i = i + 1;
    }
    return a.len();
}
```

The machine code gets `a` and `x`, and a caller in C passes nothing else. The claim holds
for **every** `p`. In `reference.thy` it reads:

```text
define request image = !(g_p:num). conforms (admitted g_p) (expected g_p) image;
```

A ghost is a number, a `bool`, an enum, a struct or a slice `&[T]` that is only read. A
ghost slice is a sequence without a place in memory: any bytes, and any length whose size in
bytes is below 2^64.
The claim does not ask that it can be read or lies apart from other slices. Contracts,
invariants, `assert` and the arguments of lemmas can name a ghost, and everything else is
refused. A case split over a ghost, such as `if p < 4`, belongs in a lemma, because an `if`
in the function is code. The compiler makes the machine code from the function without its ghosts and
without the conditions that name one, and compares the bytes with those that the proof is
about. A build with checks lists these conditions as not tested.

**A ghost in `requires` can hollow out a claim.** For a start that no ghost fits, the claim
then says nothing, not even that the function ends or stays inside its slices. So
`requires stored(t, key)` is seldom what you want, and `old(stored(t, key)) ==>` in
`ensures` is. If a ghost stands in `requires`, the reference shows these conditions apart
as `ghosts_chosen`, `verify.py` prints a note, and a caller in C must know that such a
value exists. An [example](#an-example-for-requires) can name ghosts too. It shows that one
start and one value fit together, not that every start has a value.

Each ghost must stand in an `ensures`. Not possible yet: a call from Pel, `with io`,
threads, `inline`, an interface file, ghost results, and a proof if other parameters are
narrower than `usize` or take more than eight words.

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
  bytes. Each array must lie within the first twelve words of its function,
  after its parameters. Slices and arrays take two words each.
- Two functions cannot call each other in turn.

[descent](examples/descent.pel) checks a JSON text by recursive descent. The
proof covers memory safety, termination and stack use. The contract does not
say which texts are valid. A native test compares its answers with
[json](examples/json.pel).

[cover](examples/cover.pel) walks a table of terms with two recursive
functions. Its contract gives the exact answer: every type variable of one
term occurs in another. It follows at most 200 levels.

## Clearing what a call leaves behind

A function that works with a key leaves copies behind: in registers, and in the
part of the stack that it used. With `cleared` after the stack bound, the code sets
all of them to zero before it returns:

```
pub fn hmac_sha256(out: &mut [u8], key: &[u8], text: &[u8]) -> Hkdf
    stack 896 cleared
```

This is a sentence of the public contract, and the proof covers it. At the return,

- every register that a call may change is zero, except the results: `x0` to `x15`,
  and `v0` to `v7` and `v16` to `v31` in full width,
- the `N` bytes of `stack N` below the stack pointer are zero,
- the condition flags say the same after every call.

All other registers, `x16` and `x17` included, hold what they held before the call.
All other memory is covered by the contract as before.

The sentence does not cover

- what the caller holds: the slices, the results, its own copies of the arguments,
  and argument words on its own stack,
- copies that the kernel makes, for example when it switches to another thread or
  writes a core dump. A signal handler writes a copy of the registers below the
  stack pointer, possibly deeper than `N` bytes,
- the time before the return,
- caches and other traces inside the processor, and the register FPSR. The compiler
  emits no instruction that writes to FPSR.

The mark is for public functions. A function that is used inside another program
does not clear anything itself, the public function around it has to. A function with
`io` cannot be marked: a program does not return, and threads have stacks of their
own. A marked function takes at most
eight argument words, `N` is a multiple of 32, and a function that is proved apart
cannot be marked. The compiler refuses all of these.

The code clears all `N` bytes, whether the call used them or not, so choose a small
bound. If it is too small, the compiler keeps values in vector registers instead,
which is slower and uses instructions outside of Arm's list for independent timing.
The clearing takes 16 bytes of `N` itself and 204 bytes of code. The TLS functions became
up to 30 percent slower for short records with a bound of 8,192 bytes, and 1 to 6
percent with a bound that fits. X25519 and a handshake show no difference.

The proofs of `hmac_sha256` and `hkdf_expand` contain this sentence. The other
functions of [chacha](examples/chacha.pel), [curve](examples/curve.pel),
[ed25519](examples/ed25519.pel) and [tls](examples/tls.pel) are marked, but have no
proof yet. For them a check follows the secrets through the machine code and finds
none left.

## Several functions in one file

A file can hold several `pub fn`. They share constants, specification
functions, lemmas and private functions. Name the one to check:

```sh
python3 -IB core/verify.py core/examples/store.pel --function store_get
```

`pel-core select FILE NAME DIR` writes the chosen function with only the
declarations it uses. The result is an
ordinary source file, so a recipient reads and checks the contract of
that function alone. One public function can call another.

Declarations can stand in any order. `select` puts each one after those that it
uses, so the proof of a function still rests only on functions that are proved
before it. Two functions that call each other are refused. A function can call
itself with `decreases`.

`use store;` at the top of a file makes the declarations of `store.pel` in
the same directory available. `select` puts the used declarations in front
of the chosen function, so the result is still one file. A used file can use
other files, but not in a circle. `verify.py` finds them all. `select` takes
their paths in the order a reader meets them, each file before the files it
uses.

A name means the declaration of its own file first, then one of a file it uses
directly. So a private helper or constant never clashes with a name of another
file. If two used files have the name, the public function wins. A system call
counts as public. Otherwise the name is refused, and the file says which one it
means: `use pool: step, LIMIT;` takes these two names from `pool.pel`, whatever
the other files declare, now or later. In the combined text the
compiler renames a hidden twin, for example to `step_in_store`. The proof covers
the combined text.

Comments such as `//= 120 store` in that text say that the next line is line 120
of `store.pel`. So a message names the file and its own line, as in
`line 120 of store.pel: cannot prove subtraction`. A line without a file belongs
to the file that was given.

### Inline helpers

`inline fn` puts the body of a private helper into each caller instead of a
call. This saves the call, and a result that the helper returns as a constant
leads straight to the branch that tests it.

```
inline fn said(w: &[u8], a: usize, b: usize, c: usize) -> bool
    ensures result == says(w, a, b, c)
```

Each caller proves the preconditions and the postconditions at the place of the
call. The body is therefore proved for these calls only, not for every input
that the preconditions allow: a precondition that is too weak is not noticed as
long as all callers do better. Remove `inline` to check a helper alone. An
inline helper cannot change a number of its caller, act on the system, call
itself or have a local array. It can read constant tables. The compiler never
chooses a helper by itself.

An inline helper can write to its slices. `old(...)` in its contract means the
values at the place of the call. The slices of a call must be apart if one of
them is written, as for a normal call.

### The high half of a product

`a.mul_high(b)` is the upper 64 bits of the product of two 64-bit numbers, one
`umulh`. With `a.wrapping_mul(b)` it gives all 128 bits. A contract can use it
too. Its meaning is `a * b / 2^64` without overflow, and the prover knows that
it is at most `a` and at most `b`. The prover does not know how it fits together
with `wrapping_mul`.

### Rotation of 32 bits

`x.rotate_left_u32(n)` turns the lower 32 bits of `x` to the left by `n` bits, a
constant from 1 to 31. The upper 32 bits of `x` are ignored and those of the result
are zero, so it is one `ror` of a `w` register. A contract can use it too: with
`y = x % 2^32` it means `y * 2^n % 2^32 + y / 2^(32 - n)`, and the prover knows that
it is below 2^32. A sum of 32-bit values needs no cut before a rotation:

```
let d = (d ^ a.wrapping_add(b)).rotate_left_u32(16);
```

[ChaCha20](examples/chacha.pel) and [XXH32](examples/xxhash.pel) use it. XXH32 runs
at 11.9 GB/s instead of 8.2 on an M4 Pro (64 KiB).

### A choice without a branch

`choose(c, a, b)` is `a` if the comparison `c` holds and otherwise `b`. It
compiles to a compare and a `csel` or, if one value is 1 or `x + 1`, a `csinc`, so
it costs the same whichever value is taken. Both values are computed, so both must be allowed. It stands alone after
the `=` of a `let` or an assignment and chooses between numbers. `c` compares two
numbers, not structs.

It never becomes a branch. If `a` and `b` are the same value, also after a call of
an inline function, no compare is left either. Where the compiler could not avoid a
branch, it refuses the program. What you do with the result can still branch.

```
let step = choose(c < x, c, limit);
n = n + step;
```

Use it when a branch cannot be predicted. On random bytes this loop runs at 3.7
GB/s and the same loop with `if` at 0.35 GB/s; on equal bytes the loop with `if`
reaches 2.8 GB/s (Apple M4 Pro, one byte at a time). C compiled with `clang -O2`
without vectors runs at 3.7 GB/s on both. Choose the addend and not the sum:
`n = choose(c < x, n + c, n + limit)` runs at 1.8 GB/s, because each round then
waits for two instructions of the last one. A later load whose address depends
on the choice has to wait for it, while a predicted branch does not wait. The
compiler never makes a choice out of an `if` by itself.

### Many choices of one value

A list of `if op == CONSTANT` for one value becomes one jump, so the last choice costs as
much as the first. Nested tests such as `if op < 30` count too.

```
if op == ADD { a = a + b; continue; }
if op == SUB { a = a - b; continue; }
```

The compiler does this when

- the tests compare one value with constants below 1024, and the function computes nothing
  between them,
- they lead to at least 8 different places,
- the numbers from 0 to the largest constant are at most four times as many as the places.

The code of each choice starts at a fixed distance, 4 to 128 bytes, from the one before. The
address comes from the value itself, so no table is read. All larger values take one comparison before the
jump. The proof goes through every value and shows that the jump lands on the code of its choice.

The order of the tests has no effect on speed then. A jump helps most when many choices are
frequent. It gains little when a few choices are the usual ones and come first, and it can be slower: a
chain of comparisons can be predicted better when the choices repeat after a few thousand steps. Processor
cycles against comparisons, Apple M4 Pro on a busy machine, best of several runs:

| Program | Cycles |
| --- | ---: |
| WebAssembly runner, 138 choices, mean of 14 programs | 18 % fewer |
| its best program, a hash loop on 64-bit numbers | 43 % fewer |
| its worst program, a random `switch` | **8 % more** |
| Lua scripts in the cache server, mean of 7 loops | 1 % fewer |
| best and worst of these loops | 6 % fewer, 6 % more |
| search with a regular expression, 8 patterns | no difference |

Very small functions without loops and calls keep the comparisons.

### One copy of a loop per state

A scanner often keeps its state in a variable and tests it in every round,
although each path has just set it to a constant. `per NAME` after a `while`
condition gives each constant value of the variable its own copy of the loop.
The tests of the variable disappear there, and `continue` goes straight to the
copy for the new value. A value that is not a constant leads to the general loop.

```
while i < s.len() per mode
    invariant i <= s.len(), mode <= 5
{
    let c = s[i];
    i = i + 1;
    if mode == 0 {
        if c == 92 { mode = 5; }
        continue;
    }
```

Each copy is an ordinary loop with the same invariants, so the contract and the
proof obligations stay the same. The code grows, up to 24 copies, and only a
measurement tells whether it pays. M4 Pro, 1 MiB, in GB/s:

| Loop | plain | `per` | C, plain |
| --- | ---: | ---: | ---: |
| `name:digits,` with 1 byte each | 1.93 | 3.85 | 2.20 |
| `name:digits,` with 1 to 8 bytes | 0.78 | 0.99 | 0.79 |
| JSON string, only escapes | 0.74 | 1.03 | 0.78 |
| JSON string, up to 7 bytes between escapes | 0.66 | 0.76 | 0.69 |
| words of 1 to 5 bytes | 0.68 | 0.64 | 1.28 |
| `json.pel`, mixed document | 1.71 | 1.79 | 1.57 |
| `json.pel`, integers | 0.95 | 0.90 | 1.28 |

`json.pel` would grow from 764 to 6190 instructions, so it does not use it.

## System calls

A function that acts on the system says so with `with io`:

```pel
fn load(file: usize, room: &mut [u8]) -> (usize, error) with io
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
system fn read(file: usize, buf: &mut [u8]) -> (usize, error) with io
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

### Passing an error on

`error` is a type for the last result of a function. It is a `usize` in the
machine and in contracts, and 0 means that there was no error. The error of a
system call has this type.

```
fn first(s: &[u64]) -> (usize, error)
    ensures result.1 == 0 ==> s.len() > 0 && result.0 == s[0]
{
    if s.len() == 0 { return (0, 1); }
    return (s[0], 0);
}

fn twice(s: &[u64]) -> (usize, error)
    ensures result.1 == 0 ==> s.len() > 0 && result.0 == s[0] / 2 * 2
{
    let x = first(s)?;
    return (x / 2 * 2, 0);
}
```

`let x = first(s)?;` takes the error away and binds the other results. If the
error is not 0, the function returns at once with this error, 0 for its other
numbers, `false` for a `bool` and the first name of an `enum`. It is short for

```
let (x, problem) = first(s);
if problem != 0 { return (0, problem); }
```

and gives the same instructions. `f(..)?;` alone drops the other results. `?`
stands only behind a whole call, as a statement or as the right side of a
`let`. The called function and the function around it must both have `error`
as the last result. A count or a place is never taken for an error.

**The 0 beside an error is not a value.** Tie each clause about another result
to `result.1 == 0`, as above. The compiler does not ask for it. A contract that
says only `result.0 <= s.len()` is true for the 0 of a failed call, and a
reader could take it for an answer. A caller without `?` gets both numbers and
must look at the error first.

### The history of calls

The contract of an `io` function can name what was read and written. The system
file declares the names and says in the contract of each call how they change:

```pel
system io {
    input: [u8], got: usize, ended: usize,
    output: [u8], sent: usize,
    faults: usize,
    follow: usize, dirty: usize,
}
```

- `io.input[0..io.got]` holds the bytes that `read` returned in this run, in
  order, from any descriptor. `io.ended` is 1 if the last `read` that had room
  and did not fail found the end.
- `io.output[0..io.sent]` holds the bytes that `write` moved to descriptor 1.
  After `write_at` or `send` to descriptor 1 nothing is known about `io.sent`.
- `io.faults` counts the calls that failed, except interrupted ones, and the
  calls of `write` that took no byte.
- `io.dirty` speaks about the open file with the number `io.follow`. Every
  `write`, `write_at` or `cut` on this number sets it to 1, whatever the call
  returns. A `sync` or `sync_data` without an error sets it to 0. No call
  changes `io.follow` and nothing is known about it, so a proof holds for every
  file. If a number is closed and opened again for another file, `io.dirty`
  stays as it is, which errs on the safe side. Bytes that reach the file through
  another number are not counted.

A number that the contract of a call does not name stays the same. The names
exist only in contracts, invariants, assertions and lemma calls. They cost
nothing at run time. `old(io.got)` is the value at the entry of the function.

A public function states where its history starts, for example
`requires io.got == 0`. The `requires` of a public function can say nothing else about the history: any
other condition would limit what the kernel may answer.

If a system call that the program uses names the history in its `requires`, the
history is always kept, and the program has to prove the condition.

```pel
fn read_all(file: usize, room: &mut [u8]) -> (usize, error) with io
    ensures result.0 <= room.len(), io.got == old(io.got) + result.0,
        forall j in 0..result.0: room[j] == io.input[old(io.got) + j],
        result.1 == 0 && result.0 < room.len() ==> io.ended == 1
```

[json_check](examples/json_check.pel) has a complete contract of this kind:

- Status 0: the input was read to its end, all its bytes together follow the
  JSON grammar of RFC 8259, and `valid` with a line end was written to standard
  output. UTF-8 is not checked.
- Status 1: the same with bytes that do not follow the grammar and `invalid`.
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
zero byte. Up to five `&mut` slices of numbers follow, its rooms. They are
separate zeroed memory. A program can give the size of a room itself with a line
such as `requires table.len() == 4096`. Other rooms have 16 MiB or
`--room NAME=BYTES`. The start code reserves them with `mmap`, so unused pages
cost nothing. If it cannot reserve a room, the program names the room and its size
and ends with status 125. The exit status is otherwise
the lowest 8 bits of the result: 256 ends with status 0. The builder refuses
a program if its rooms do not meet the `requires` of the function, or if the
`requires` depends on the arguments.

These points are assumed, not proven:

- The kernel follows the contracts in the system file. That they do not
  contradict each other is proven; that they describe the real kernel is not.
- This includes what a write and a sync do to `io.dirty`: every `write`,
  `write_at` and `cut` may leave something that is not synced, whatever it
  returns, and after a `sync` or `sync_data` without an error nothing is left.
  This rule was reviewed, not proved.
- A call changes only its result registers, the flags and the slices that its
  contract names as `&mut`.
- The call instruction itself behaves as `core/proof/effects.thy` states: the
  processor model has no such instruction. Linux returns the value or a negated
  error below 4096 in `x0` and keeps all other registers. macOS sets the carry
  flag for an error and can also change `x1` and `x18`.
- A failed call leaves its slices unchanged. On macOS this is assumed only for
  an interrupted call and for one that would wait. A failed `write` on macOS can
  have moved bytes. Then `io.sent` counts them, but the program does not know
  how many they are.
- A call that opens a file, a socket or an event queue returns a descriptor below
  2^32. The kernel looks only at 32 bits of a descriptor, so `write`, `write_at`
  and `send` require such a number. Otherwise 4294967297 would mean 1.
- `read` changes no byte behind its result. Linux breaks this for a descriptor
  that was opened with `O_DIRECT`. No Pel program opens one, but standard input
  could be one.
- The kernel does not change the program code or any memory that the program
  cannot write.
- `used_time` (`getrusage`) writes only into its slice, which needs 144 bytes.
  Its contract says nothing about the numbers. Only the cache server uses it.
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
- No signal handler, thread or shared mapping changes the memory. A signal can
  end the program at any point, for example when the reader of a pipe is gone.
  The claim then covers the run up to that point.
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

[serve](examples/serve.pel) is the cache server without a C host. It uses
`session_serve`, the same log format, and `epoll` or `kqueue`:

```sh
python3 -IB core/program.py core/examples/serve.pel serve --out serve \
  --room table=1073741824 --room memory=17179869184 --room area=17179869184
./serve --port 6380 --appendonly yes --appendfilename cache.log
./serve cache.conf --maxmemory 512mb --maxmemory-policy allkeys-lru
```

Settings have the names and the units of Redis. They come from a file, whose
path is the first argument, and from arguments, which win over the file:

| Setting | Default | `CONFIG SET` |
| --- | --- | --- |
| `port`, `bind` (one IPv4 address) | 6379, 127.0.0.1 | no |
| `maxclients` | 10,000, less if `area` is small | yes, up to the number at the start |
| `timeout` in seconds | 0, never | yes |
| `requirepass` | none | yes |
| `maxmemory` | 0, what the rooms hold | yes, up to the value at the start or the rooms |
| `maxmemory-policy`: `noeviction` or `allkeys-lru` | `noeviction` | yes |
| `appendonly` | `no` | yes, not inside a transaction |
| `appendfilename` | `appendonly.pel` | no |
| `appendfsync`: `always`, `everysec` or `no` | `always` | yes |
| `auto-aof-rewrite-min-size`, `auto-aof-rewrite-percentage` | 64 MiB, 100 | yes |

If the log needs more room than `maxmemory` gives when the server starts, it loads
the log again with a store of twice the size, and says so. The limit for clients
stays the same: with `noeviction` they may read `-OOM` until there is room. A log
that does not fit into the memory of the server ends it and stays unchanged.
While it loads, the elements of hashes, lists, sets, sorted sets and streams may take
three and a half ninths of `memory` instead of two, because the same commands can
need more room when they are repeated. Clients keep to two ninths.
So a log that the server has written and confirmed loads again on the same machine
with the same settings. This is tested, not proved: servers of 8 MB that were filled
until they refused or evicted, with each of these types and with keys and fields that
expire, killed, started again and compared. With `maxmemory` full and
eviction allowed, the server may evict a few keys directly after the start.

A log written by this version may hold entries that an older version cannot load. Keep a
copy of the log from before the update if you may want to go back.

Logs from versions before 24 December 2026 can hold a hash field without the deadline
that `HSETEX` gave it, if the memory ran out at that moment. After a start the field is
there and stays, and nothing marks it.

New log entries wait in a buffer until they are written, at least a ninth of the memory. If the
entries of one command or transaction do not fit, the server writes a new log of all
data before it answers.
`maxmemory` counts the data in the store. When a new limit is lower, the server
drops old keys step by step, or refuses commands that need memory.

The limits that choose the encoding of a type in Redis, such as
`hash-max-listpack-entries`, `list-max-listpack-size` or
`stream-node-max-bytes`, and their older `ziplist` names are accepted, checked
and returned. **They have no effect:** this server has one form for each type,
and `OBJECT ENCODING` answers with the default limits.

`save` and `databases` exist with one possible value each. Without
`requirepass` everybody who reaches the port can use the server.

**TLS.** `tls-port` opens a second port on which the server speaks TLS 1.3 and nothing
else. **Do not protect real data with it: nobody has reviewed this code for use in
production, and nothing in it is proven.** The limits of [the library](#a-server-for-tls-13)
hold: one suite, X25519, Ed25519 certificates.

```sh
openssl req -x509 -newkey ed25519 -nodes -keyout key.pem -out cert.pem -days 30 \
    -subj /CN=localhost -addext subjectAltName=DNS:localhost
./serve --port 0 --tls-port 6380 --tls-cert-file cert.pem --tls-key-file key.pem \
    --tls-auth-clients no
redis-cli --tls --cacert cert.pem -p 6380
```

- `port 0` closes the open port. Both ports can be used at the same time.
- `tls-cert-file` holds the certificate of the server and then those above it, in PEM,
  together up to 8,000 bytes. `tls-key-file` holds the Ed25519 key without a password.
  The server does not start if the first certificate is for another key.
- The server cannot check certificates of clients. Redis asks for them unless
  `tls-auth-clients no` is set, so this server refuses to start without that line.
- The four settings cannot be changed while the server runs, and other `tls-` settings
  do not exist. A new certificate needs a new start.
- Each connection takes 64 new random bytes from the system. A reply is encrypted only
  after the log holds its command.
- A connection takes up to 76 KiB more, and only with `tls-port` is this room kept.
- A client that stops in the middle of the handshake keeps its place until it leaves or
  `timeout` ends it.

Processor cycles of the server for each command, 50 clients, Apple M4 Pro on a very busy
machine, best of 4 runs:

| Command | `serve` | `serve`, TLS | Redis 8.6.0 | Redis, TLS |
| --- | ---: | ---: | ---: | ---: |
| `SET`, 3 bytes, 16 at once | 1,345 | 2,045 | 2,836 | 3,222 |
| `GET`, 3 bytes, one by one | 21,004 | 27,650 | 22,156 | 26,607 |
| `SET`, 4 KiB, one by one | 23,127 | **52,687** | 22,611 | 31,057 |
| `GET`, 4 KiB, one by one | 22,866 | **57,841** | 22,935 | 30,288 |

Long values are slow over TLS, because the cipher works without vector instructions.
OpenSSL chooses its own cipher here. The open port needs as many instructions as before.

[pem](examples/pem.pel) reads the files and [veil](examples/veil.pel) lies between the
socket and the buffers of a client.

The host itself answers PUBLISH, SUBSCRIBE, UNSUBSCRIBE, PSUBSCRIBE,
PUNSUBSCRIBE, PUBSUB, AUTH, HELLO, INFO, CLIENT, CONFIG, TIME, ROLE, RESET,
BGREWRITEAOF, SHUTDOWN, SLOWLOG, MONITOR, EVAL, EVALSHA and SCRIPT. These points
differ from Redis:

- `appendfsync` is `always` unless it is set. Redis uses `everysec`.
- `HELLO 3` selects RESP3. [resp3](examples/resp3.pel) turns each finished RESP2
  reply into its RESP3 form: maps, sets, doubles, null and push messages. It has
  no proof. Clients that stay on RESP2 do not run it. There are no attributes, big
  numbers or client side caching.
- Scripts: see [below](#scripts-in-the-cache-server). No ACL.
- `CLIENT` knows ID, INFO, LIST, KILL, PAUSE, UNPAUSE, REPLY, UNBLOCK, SETNAME,
  GETNAME, SETINFO, NO-EVICT, NO-TOUCH, GETREDIR and HELP. There is one user, `default`.
  A name has at most 512 bytes; Redis has no limit. `CLIENT KILL LADDR` compares with the address of `bind`. NO-TOUCH has no effect.
- While `CLIENT PAUSE` holds writes, a read still removes a key whose time is over.
- SLOWLOG times single commands. If `slowlog-log-slower-than` is 5000 or more, up to 256
  short commands such as GET and SET are measured together with the next longer one, so
  a time can be too high by about the time of these. It keeps at most 1,024 entries in 1 MiB.
- MONITOR shows no commands that scripts send.
- `INFO commandstats` and `INFO errorstats` count calls, refused and failed
  commands and errors like Redis, also inside transactions and scripts. The time
  of a command is not measured: `usec` is always 0. `INFO` alone leaves
  `commandstats` out, as in Redis. `KEYSIZES` and `latencystats` are missing.
- After a restart from the log the `idle` time of consumers in `XINFO` is not exact, and a
  consumer without pending messages may show no last activity.
- `SMOVE` of a member that the target already has counts as a change of the target
  for WATCH, so EXEC may answer null where Redis runs the transaction.
- `SORT`, `ZUNIONSTORE` and the like wake a waiting client if they replace a key of
  another type by the type it waits for. Redis wakes it at the next change.
- After a script that fills keys more than 64 times, waiting clients may be served in the
  order in which they began to wait. Redis goes by the order in which the keys were filled.
- `CONFIG SET appendonly yes` writes all data to a new log, which replaces the
  file of that name. The server answers nobody meanwhile: 0.2 seconds for
  800,000 small keys. Redis writes in a child process.
- One text value may have 1/576 of `memory`.
- A ninth of `memory` holds records and two ninths hold the elements
  of hashes, lists, sets, sorted sets and streams. The rest is for the entries of one
  round and for the second store and the buffers of a rewrite, which also need half
  of `table`. The room for the log is kept when the log is off. A room is address
  space. It takes memory only where it was used.
- It reads the log in parts, so the log may be larger than every room.
- It waits up to five seconds if another process holds the lock of the log.
- Each client has two buffers of 64 KiB. For longer requests and replies it
  borrows large buffers, 1/42 of `area` each. Eight clients can do so at a time,
  others wait. While others wait, a client that reads nothing for a minute loses
  its connection, and so does a client whose messages fill its buffer.
- If macOS has no network buffers left, `send` fails, and nobody knows how many
  bytes went out before. So the client loses its connection. A second try could
  send bytes twice.
- EXEC starts only when a large buffer is free. Longer replies wait in the free large
  buffers, twice 1/42 of `area` in each. If these are not enough, the transaction runs
  completely and the client loses its connection. A message for a client that still has
  to receive such replies also ends its connection.
- EXEC runs a queue that was accepted before the memory limit was reached. Redis
  refuses it.
- The queue of a transaction may have 192 KiB, and for four clients at a time the
  size of a large buffer. Longer ones are refused before they run. The names a
  client subscribes to may have 64 KiB.
- The server rewrites the log in steps between requests, not in a child process.

Time in the cache never goes back. If the wall clock is set back, the monotonic
clock continues it.

#### Scripts in the cache server

`EVAL`, `EVALSHA`, their `_RO` forms and `SCRIPT LOAD | EXISTS | FLUSH | KILL` run Lua 5.1.
[lua_compile](examples/lua_compile.pel) turns the text into instructions,
[script](examples/script.pel) runs them, [lua_run](examples/lua_run.pel) holds the
values, [lua_match](examples/lua_match.pel) patterns and `string.format`,
[lua_codec](examples/lua_codec.pel) `cjson`, `cmsgpack` and `bit`, and
[number](examples/number.pel) the arithmetic, which uses integers only.
None of these files has a proof, not even for memory safety.

- Closures, varargs, `pcall`, `error`, all loops, `s:len()`, `redis.call`,
  `redis.pcall`, `redis.sha1hex`, `redis.error_reply` and `redis.status_reply` work,
  most of `math` and `table`, all of `string` but `dump`, `cjson.encode` and `decode`,
  `cmsgpack.pack`, `unpack`, `unpack_one` and `unpack_limit`, and `bit`.
- Not supported yet: `struct`, metatables, `os.clock`, `loadstring`, `redis.setresp`,
  the settings of `cjson`. A script that reaches one of them ends with an error.
- `no-writes` in a `#!lua` line is enforced, as in `EVAL_RO`, and `allow-oom` lets a
  script write above `maxmemory`. The other flags are accepted and have no effect.
- **Functions.** `FUNCTION LOAD`, `LIST`, `DELETE`, `FLUSH`, `DUMP`, `RESTORE`, `STATS`,
  `KILL`, `FCALL` and `FCALL_RO` work ([library](examples/library.pel)). Redis reads the
  dumps of this server and the other way round. Differences: a call begins with the code
  of the library, so its local variables start anew each time, while Redis keeps them.
  A counter `n = n + 1` therefore gives 1 in every call. For a function that writes to
  such a variable, `FUNCTION LOAD` succeeds and the server writes a warning to its error
  output, with the names of the library, the function and the variable (at most 16 KiB of
  warnings while the server runs). A table that serves as a cache starts empty in every
  call; the results stay right, only slower. There is no warning for tables, so a
  counter inside a table is wrong too and not reported. Keep such numbers in keys.
  Loading may use `pcall`, `error` and `math`, which Redis refuses. The libraries have
  4 MB. With a log they are kept in a file of their own, `<appendfilename>.functions`,
  written before the reply to `FUNCTION LOAD`; without a log they are lost at the end.
- **Time.** After `lua-time-limit` (also `busy-reply-threshold`, 5000 ms, 0 for never)
  other clients get `BUSY`, as in Redis. `SCRIPT KILL` stops a script that has written
  nothing, `SHUTDOWN NOSAVE` ends the server without the writes of the script. Pattern
  matching can be stopped as well. `WATCH` waits until the script ends, and so do
  the time-outs of waiting clients.
- `table.sort` is written in Lua and slower than in Redis.
- `cjson.encode` and `cmsgpack.pack` write the fields of a table in an order of their own.
- **Errors.** Writes made before an error of the script stay, as in Redis.
- **Memory.** `script-memory-limit` (64 MB, 8 to 384 MB) bounds what one script may
  allocate. Nothing is freed while a script runs. `INFO memory` shows the largest use
  so far as `script_memory_peak`. An eighth of `area` is address space for scripts.
- Before the first write the server checks `maxmemory` and the room in the store.
  Before each write it checks the room in the log. A script can still end with `OOM`
  after some writes.
- All writes of a script reach the log together or not at all.
- An error message does not name the variable: `attempt to index a nil value`.
- `a % b` rounds twice, as the formula of Lua says. Redis on Arm rounds once, so the
  last digits can differ for fractions and very large numbers.
- In `v ~= f()` or `v + f()`, where `f` changes `v`, the old value of `v` is used. Lua
  leaves the order open. The same holds for `#t` if `t` has holes.
- A reply of a script may have about 1/65 of `area`: 63 MB with 4 GiB.

[A test](tests/scripts.py) runs random scripts here and in redis-server, compares
replies, data and the commands for functions, and then restarts the server from its log. It also compares what other
clients see during a slow script, and kills the server during one: every confirmed
write is there, nothing of the script. [Another](tests/script_library.py) compares the
libraries on random patterns, formats, JSON texts and packed values.

A comparison with redis-server 8.6.0 on the same machine, requests per second
with `redis-benchmark`, best of three, without a log. The machine was busy with
other work, so read them as an order of size:

| Clients, pipeline | SET serve | SET redis | GET serve | GET redis |
| --- | --- | --- | --- | --- |
| 1, 1 | 53,191 | 61,100 | 51,458 | 70,755 |
| 50, 1 | 90,539 | 92,764 | 91,827 | 87,374 |
| 500, 1 | 97,276 | 92,081 | 98,717 | 108,401 |
| 50, 16 | 1,048,218 | 672,948 | 956,938 | 849,618 |
| 50, 100 | 4,338,395 | 1,417,434 | 2,202,643 | 1,823,154 |

[A test](tests/serve.py) compares the replies of the host with redis-server and
tries slow readers, 500 clients, limits, time-outs and the log policies.
[Another](tests/durable.py) kills the server under load: every confirmed command
is there after a restart. [A storm](tests/storm.py) sends random commands of all
types from six connections: transactions, waiting clients, RESP3, channels, expiry,
rewrites of the log and kills. It compares each reply and the data after each
restart with redis-server, and shrinks a fault to a short case. With `--crowded` it
fills a small `maxmemory` and compares the server with itself.
[A test](tests/shelf.c) runs the code that
writes, reads and rewrites the log on the simulated disk and stops it at every
write, sync and rename, with steps of 64 bytes. It compares the state after
recovery with the last states before the crash. **The server has no proof.**
`MSG_NOSIGNAL` needs a recent macOS.

### Data from and to Redis

[rdb_log](examples/rdb_log.pel) turns an RDB file of redis-server into a log, and
[log_rdb](examples/log_rdb.pel) turns a log into an RDB file:

```sh
python3 -IB core/program.py core/examples/rdb_log.pel rdb_log --out rdb_log \
  --room area=4294967296 --room y=4096
python3 -IB core/program.py core/examples/log_rdb.pel log_rdb --out log_rdb \
  --room table=268435456 --room memory=4294967296 --room area=4294967296
./rdb_log dump.rdb cache.log
./log_rdb cache.log dump.rdb
```

`rdb_log` reads the format of Redis 8.6.0: strings, lists, sets, sorted sets,
hashes, streams, deadlines of keys and of hash fields, and compressed values.
Streams keep their groups, consumers, pending entries and what `XADD` with `IDMP`
has remembered. `log_rdb` needs room for a whole stream in `area`.
`rdb_log` stops with an error at module data, functions and databases other
than 0, and at older encodings that Redis 8.6.0 does not write. `log_rdb`
writes all types, and the deadlines of keys and of hash fields. Both refuse to
replace a file. An RDB
file may take up to half of `area`.

[digits](examples/digits.pel) writes a double as the shortest text that reads
back as the same number. The scores of sorted sets need it.

None of these programs has a proof. [A test](tests/rdb.py) fills redis-server
8.6.0 with random data and moves it through both programs. The content must be
equal, and damaged files must be refused.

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

The machine model describes floating point for one state of the processor: all bits
of `FPCR` that change a result are 0. So `RMode` rounds to the nearest double and
ties to even, `FZ`, `FZ16` and `FIZ` keep small numbers, `DN` and `AH` leave the
usual results for a NaN, `NEP` clears the unused upper lanes, and no exception
traps. macOS and Linux start a program in this state. **The model does not check
it**, so it is a condition for every caller of a proved function whose machine code
calculates with doubles (`fadd`, `fmul` and so on). The compiler described here
emits no such instruction yet: `json_read` finds the nearest double with integers
only and does not need the condition. Code that changes `FPCR` must set it back
before the call. Each thread has its own `FPCR`: on Linux a new thread takes over
the state of the thread that starts it, on macOS it starts with 0. The flags in
`FPSR` may change, and no claim says anything about them.

The result depends on the chosen definitions, the machine model and the
independent checker. Linked verification compares the function's bytes in
the file. The loader, calling convention, host code and OS remain assumptions.
The append policy assumes truthful progress and synchronization results for
one log. It establishes ordering, with no guarantee of eventual success or
power-loss durability.
