# The compiler and its proofs

This folder holds the Pel command, the direct machine-code producer, the automatic
prover and the receivers. [Programs with main](../docs/programming.md) use the
[typed compiler](../compiler/README.md) and can submit [linked functions](../docs/programming.md#checking-a-linked-function)
to the same proof machinery. See [Start here](../docs/start.md) for a whole-program
proof and [Programs](../docs/programs/README.md) for larger examples.

This page is about the proofs: how somebody who does not trust the author, the compiler or the source
checks that machine code keeps a contract.

- [What the recipient chooses](#what-the-recipient-chooses), [calling another function](#calling-another-function),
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
