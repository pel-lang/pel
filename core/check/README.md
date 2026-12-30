# Checking an implementation

A recipient chooses a predicate on machine code. An author supplies bytes
and a proof of that predicate applied to those bytes. The author can use a
compiler, an assembler or a program that writes proof steps directly.

The verifier needs no source, compiler, tactic engine or network access.
From the repository root, build it with Go alone.

```sh
sh core/check/build.sh
target/release/pel-accept --help
```

There is a second implementation in Python. It needs only
[submission.py](submission.py), [the Python kernel](../../hol/check.py)
and the standard library. To check a linked executable, also copy
[linked.py](linked.py) next to `submission.py`, and for `--still`
[still.py](still.py). Both implementations
start from empty proof tables for a new invocation.

## Choose the statement

Prepare a local profile from a specification you control. The following
example uses the optional Pel tools to elaborate a [declaration](../examples/submit/double.peli).
A profile is reusable across authors and builds.

```sh
sh core/build.sh
work=$(mktemp -d)
example=core/examples/submit
python3 -IB core/offer.py claim "$example/double.peli" "$work/claim" --callee
python3 -IB core/check/submission.py --identify "$work/claim" --show
```

`--callee` chooses the form that [a caller proved apart](#replacing-a-callee) can use: the code
has no table and uses no stack that the contract does not name. Without it the claim accepts
both, as `pel verify` does.

Review the definitions and target before approving the profile. Here the
input register holds a byte. The answer is twice that value. Memory stays
unchanged, execution returns to the address in x30 and registers from x16
onwards are preserved, except the vector registers v0 to v7 and v16 to v31. The [same statement in HOL](../examples/submit/double.thy)
makes the arithmetic obligations explicit.

For this local example, record the approved identifier.

```sh
accept=target/release/pel-accept
pin=$("$accept" --identify "$work/claim" |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["Claim"])')
```

In an application, keep this pin under the recipient's control. Taking
the pin and the profile from the author lets the author choose what to
prove. The identifier binds the exact proof files and predicate name.
It provides no information about who wrote them. Identification alone
always returns `Accepted` set to false.

## Three ways to implement the same contract

Build the [Pel function](../examples/submit/double.pel) with the standard
compiler. The packaging step removes the model and the recipient's contract.

```sh
python3 -IB core/verify.py "$example/double.pel" --interface "$example/double.peli" \
  --callee --out "$work/build"
python3 -IB core/offer.py pack "$work/build" "$work/compiled"
```

Prepare a [handwritten proof](../examples/submit/hand.thy) and reusable
[execution lemmas](../examples/submit/algebra.thy). The handwritten
implementation loads 2 into x1 and multiplies. The stock proof tool
elaborates the script into primitive inferences.

```sh
python3 -IB "$example/prepare.py" "$work/library"
```

Write a third proof directly with [a Python program](../author/arithmetic.py).
Its input is a move from x0 to x1, an addition of x1 to itself and a return.
It uses public proof files from the previous step. It does not import a
checker or invoke a Pel tool. The verifier checks every shared lemma again.

```sh
python3 -IB "core/author/arithmetic.py" "$work/claim" "$work/library" \
  e10300aa2000018bc0035fd6 "$work/direct"
for package in "$work/compiled" "$work/library/hand" "$work/direct"
do
  "$accept" --verify "$work/claim" "$pin" "$package"
  python3 -IB core/check/submission.py --verify "$work/claim" "$pin" "$package"
done
```

All three proofs establish the same contract. They have different image
and evidence digests. Require a successful exit and `Accepted` set to true.
Pass `--image FILE` to compare with bytes already in hand. Both verifiers
accept `--linked EXECUTABLE SYMBOL` to locate a function in an unstripped
ARM64 Mach-O or ELF file and compare its bytes. For two adjacent functions
use `--interval PROGRAM FIRST SECOND SPLIT` with the symbols in physical
order and the distance between their starts in bytes. Match the executable
digest and [layout fields](format.md#linked-images) in the receipt to
the file you use. Check the selected predicate for any execution entry
point. Checking never runs the submitted code.

Both also take `--still` as the first argument. They then refuse an image, before they read a
proof, if one of its words would move the stack pointer or name `x18`. A signal or macOS can
break such code although its proof is right, see
[the reference](../../docs/reference.md#what-the-system-may-change-during-a-call). The rule
looks at every word, also in tables. It leaves out instructions that the machine model does
not know, because no proof can use them. `pel verify` asks for it with every package.
With `stack 0` it refuses words that move the stack pointer in its own bundles too.

## Checking a series of submissions

Both verifiers can check several implementations in one process. Supply a
locally approved profile and pin with each request. A batch may use more
than one profile.

```sh
for package in "$work/compiled" "$work/library/hand" "$work/direct"; do
  python3 -IB core/check/submission.py --request "$package" --profile "$work/claim" "$pin"
done > "$work/requests"
"$accept" --batch < "$work/requests"
python3 -IB core/check/submission.py --batch < "$work/requests"
```

Check every reply. A rejected request leaves the process ready for the
next one. To keep one profile in memory, use `--serve CLAIM_DIR PIN`
and omit `--profile` when preparing the requests. The
[session protocol](format.md#verification-sessions) describes how to
match a result to its inputs and which proof steps can be reused.

## Checking a source program

An interface can leave some behavior open. To specify the behavior of a
particular program, select its executable reference. This binds the proof
to the input conditions, definedness obligations, exact result, memory
effects and stated laws. The final theorem combines source validity and
the behavior of the image.

```sh
source=core/examples/advance.pel
python3 -IB core/offer.py claim --reference "$source" "$work/advance"
python3 -IB core/check/submission.py --identify "$work/advance" --show
python3 -IB core/verify.py "$source" --out "$work/advance-build"
python3 -IB core/offer.py pack "$work/advance-build" "$work/exact"
advance=$("$accept" --identify "$work/advance" |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["Claim"])')
"$accept" --verify "$work/advance" "$advance" "$work/exact"
```

Add `--function NAME` to both `verify.py` and `offer.py claim` when the
source has several public functions.

This example uses the Pel frontend to turn the selected source into a
logical statement. Review that translation before trusting it to describe
the source. The checkers operate on the approved statement. Neither needs
the original text. If a build includes both a reference and a separate
contract, `pack` selects the contract by default. Use `pack --reference`
to select the source of a single function. For a chain of calls, submit
the complete image against its outer declaration.

## Code between functions

A retained caller may reach a helper across unrelated instructions.
For direct execution claims, the producer can prove the same behavior
for every byte string that fits each intervening gap. The caller and
helper instructions stay fixed. In particular, changing a branch
displacement changes a fixed instruction.

For example, a one-gap proof can define

```text
define layouts (claim:bytes -> bool) =
  !gap. extent gap = 64 ==> claim (join caller (join gap (join helper End)));
```

The candidate must define `layouts` and prove `layouts request`.
The delivery theorem `delivered_layout` must prove `layouts guaranteed`
for that same definition.
Both readers check the closed length and concatenation equations from
the selected model. They require one positive, word-aligned length per
quantified byte string. Each variable occurs once in the image, in order,
with named literal fragments on both sides. The readers compare all fixed
fragments, their offsets and the full size with the submitted bytes.
This instantiates the theorem for the concrete image named by the receipt.
Checking a linked image also requires the current executable and symbol.

This rule belongs to the direct execution readers `pel-receive` and
`core/check/replay.py`. Process proofs, client policies, composed callers
and numbered submission packages keep their existing formats. The proof
says nothing about starting execution inside a gap.

## Specifying an operation directly

The [statement writer](../author/statement.py) defines a
contract for the low 64 bits of a product. It reads the target from
the existing profile, then supplies its own definition of `product`.
The [HOL version](../examples/submit/product.thy) describes the same
operation. Neither implementation of the statement needs a Pel function.

```sh
python3 -IB "core/author/statement.py" "$work/claim" "$work/product"
python3 -IB core/check/submission.py --identify "$work/product" --show
python3 -IB "core/author/arithmetic.py" "$work/product" "$work/library" \
  007c019bc0035fd6 "$work/mul" --word
python3 -IB "core/author/arithmetic.py" "$work/product" "$work/library" \
  e80301aa007c089bc0035fd6 "$work/move-mul" --word
```

After reviewing this statement, use its own pin for both submissions.

```sh
product=$("$accept" --identify "$work/product" |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["Claim"])')
for package in "$work/mul" "$work/move-mul"
do
  "$accept" --verify "$work/product" "$product" "$package"
done
```

The example writer supports a small set of straight-line arithmetic
instructions. The receiver has no dependency on that list.

## Choosing an implementation at run time

A branch can be an implementation detail. Here a test of x0 selects
the compiled function on zero and the direct implementation otherwise.
Both must prove the same contract. The recipient keeps the original pin.

```sh
python3 -IB core/offer.py routing "$work/rules"
dispatch=core/author/dispatch.py
python3 -IB "$dispatch" choose "$work/rules" 0 "$work/claim" \
  "$work/compiled" "$work/direct" "$work/switched"
"$accept" --verify "$work/claim" "$pin" "$work/switched"
python3 -IB core/check/submission.py --verify "$work/claim" "$pin" "$work/switched"
```

The [proof writer](../author/dispatch.py) recognizes declarations built
from `complete` and `conforms`, including the fold and record contracts.
It derives preservation of the original statement from the two proofs.
The verifier checks the resulting primitive steps without recognizing
the writer or the shape of the contract.

## Choosing between operations

When the operations differ, the recipient specifies the selection rule.
For example, x2 equal to zero requests doubling a byte in x0. Any other
value requests the product of the two words in x0 and x1. The selector
can be any argument register from x0 through x7. Both operations see the
original arguments.

Build this profile from local, reviewed definitions on the same target.
Review the combined statement before pinning it.

```sh
python3 -IB "$dispatch" claim "$work/rules" 2 "$work/claim" "$work/product" "$work/either"
python3 -IB core/check/submission.py --identify "$work/either" --show
either=$("$accept" --identify "$work/either" |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["Claim"])')
```

An author can now supply either of these implementations.

```sh
python3 -IB "$dispatch" link "$work/rules" 2 "$work/claim" "$work/product" \
  "$work/compiled" "$work/mul" "$work/a"
python3 -IB "$dispatch" link "$work/rules" 2 "$work/claim" "$work/product" \
  "$work/direct" "$work/move-mul" "$work/b"
for package in "$work/a" "$work/b"
do
  "$accept" --verify "$work/either" "$either" "$package"
  python3 -IB core/check/submission.py --verify "$work/either" "$either" "$package"
done
```

[The rule](../proof/routing.thy) requires an implementation of each
operation. The combined code satisfies every pair of execution contracts
entailed by the respective policies, under the selected precondition.
Choose policies that constrain execution. A predicate about the size of
an image alone says little about its behavior. Check that the selector
and preconditions admit the calls you intend to make.

Preparing the [general lemmas](../proof/dispatch.thy) once uses the Pel
prover. Composing submissions needs only Python, the selected profiles
and these proof files. The writer proves the branch encoding and offset,
the sizes and placement of the components and the behavior of the combined
image. It can also use a linked submission as a component. The usual
[submission limits](format.md#submitted-directory) still apply. Only the
final verification checks the complete result.

## Checking a sequence of records

A receiver can specify the record format without choosing how to scan
the log. The [record relation](../examples/recover/record.pel) describes
one step. The [prefix contract](../proof/prefix.thy) requires that the
answer can be reached by whole steps starting at zero, that no further
step is possible and that the input is unchanged.

```sh
log=core/examples/recover
python3 -IB core/offer.py claim --prefix "$log/record.pel" "$work/records"
python3 -IB core/check/submission.py --identify "$work/records" --show
python3 -IB core/verify.py "$log.pel" --prefix "$log/record.pel" --out "$work/scan"
python3 -IB core/offer.py pack "$work/scan" "$work/reader"
records=$("$accept" --identify "$work/records" |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["Claim"])')
"$accept" --verify "$work/records" "$records" "$work/reader"
```

For a policy written in HOL, pass `claim --theory PREDICATE FILE DIR`.
The [append policy](../examples/append/policy.thy) describes a history
of calls. Its conclusion about acknowledgments assumes the caller reports
the events truthfully.

## Replacing a callee

For a source caller and a helper written in Pel, the
[`pel compose` workflow](../README.md#building-with-a-replaceable-helper)
produces the same submission format in one command. The following steps
also work when an author supplies a proof from a different tool.

[Reading a value](../examples/read_value/main.pel) checks a record header
and passes a borrowed range to [a copy routine](../examples/copy_bytes.pel).
The compiled routine can move sixteen bytes at once. A [different proof](../examples/submit/reverse.thy)
establishes the same frame, contents and result for a loop that works
backwards one byte at a time.

```sh
src=core/examples
python3 -IB core/offer.py claim --caller "$src/read_value/interface.peli" "$work/read"
python3 -IB core/offer.py caller "$src/copy_bytes/interface.peli" \
  "$src/read_value/main.pel" "$work/caller"
python3 -IB "core/author/compose.py" "$work/read" "$work/caller" \
  "$work/library/reverse" "$work/backward"
```

At this point the program is complete. The compiler has seen only the
declaration of the copy function. It proved a statement for every
implementation satisfying that declaration. The Python composer
specialized it to the supplied proof. A regular compiled implementation
can use the same route.

```sh
python3 -IB core/verify.py "$src/copy_bytes.pel" \
  --interface "$src/copy_bytes/interface.peli" --callee --out "$work/copy"
python3 -IB core/offer.py pack "$work/copy" "$work/fast"
python3 -IB "core/author/compose.py" "$work/read" "$work/caller" \
  "$work/fast" "$work/forward"
```

Inspect and approve the local read contract as above. The switch to
`--caller` selects the convention that preserves registers from x18.
The recipient needs only this outer specification. Both submissions
reuse the same caller instructions, caller theorem and linking proof.

```sh
python3 -IB core/check/submission.py --identify "$work/read" --show
reader=$("$accept" --identify "$work/read" |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["Claim"])')
for package in "$work/forward" "$work/backward"
do
  "$accept" --verify "$work/read" "$reader" "$package"
done
```

The [composer](../author/compose.py) uses distinct private names
for each component and imports its last theorem as a lemma. It needs an
implementation of the selected leaf declaration, with a literal image.
It can join up to eight callers supplied in order from inner to outer.
The resulting submission is self-contained relative to the outer profile.
The recipient runs the ordinary proof checks on every part of it. Errors
in the composer do not grant it authority to certify a result.

## One contract for a leaf or a caller

A [single function](../examples/try_encode.pel) and a
[caller](../examples/try_encode/main.pel) with a separate encoder can
both implement the [record interface](../examples/try_encode/interface.peli).
Choose the caller convention, which requires the implementation to preserve
registers from x18 onwards. A leaf preserves registers from x16 onwards.
Both may change the vector registers v0 to v7 and v16 to v31.
The [adapter proof](../proof/adapter.thy) uses this stronger guarantee
without changing the machine code.

```sh
src=core/examples
record=$src/try_encode/interface.peli
python3 -IB core/offer.py claim "$record" "$work/record-claim" --caller
record_pin=$("$accept" --identify "$work/record-claim" |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["Claim"])')

python3 -IB core/verify.py "$src/try_encode.pel" --interface "$record" --callee \
  --out "$work/leaf-build"
python3 -IB core/offer.py pack "$work/leaf-build" "$work/leaf-record"
python3 -IB core/offer.py caller "$record" "$work/adapter"
python3 -IB core/author/compose.py "$work/record-claim" "$work/adapter" \
  "$work/leaf-record" "$work/direct-record"
cmp "$work/leaf-record/body.bin" "$work/direct-record/body.bin"

python3 -IB core/verify.py "$src/encode_record.pel" \
  --interface "$src/encode_record/interface.peli" --caller "$src/try_encode/main.pel" \
  --out "$work/joined-build"
python3 -IB core/offer.py pack "$work/joined-build" "$work/joined-record"
for package in "$work/direct-record" "$work/joined-record"
do
  "$accept" --verify "$work/record-claim" "$record_pin" "$package"
done
```

With no caller source, `offer.py caller` prepares just the change of
convention. The adapter must prove that the input conditions, claims about
the result and memory effects agree. A caller proof alone cannot establish
that x16 and x17 are preserved.

## What acceptance means

The [target definitions](../proof/target.thy) describe a model of AArch64.
The standard interface checks that its input condition has a solution
with unrestricted permissions. It requires a terminating execution for
every admitted invocation. Entry assumes aligned code loaded without
address wrap, a return address outside the image and no write permission
over the code. A step uses the modeled instruction bytes and the given
read and write permissions. The proof relates execution within the image
to instruction fetch from memory. It covers every reachable stopped state
of the restricted execution. The return observation includes the program
counter, x0, the preserved registers and the entire resulting memory.

The recipient decides which results, effects and inputs matter. A custom
predicate may express a different observation or be too weak to be useful.
For example, a predicate that always returns true proves nothing about
the behavior of the code. A proof of a contract alone cannot establish
equivalence to an unspecified source program.

Trust the selected formal definitions, their correspondence with the
intended contract and hardware, and the verifier that checks the proof.
The [Go](../../hol/check.go) and [Python](../../hol/check.py) kernels
implement the same logic separately. Their parsers, primitive inferences,
definitions, computation rules and byte checks matter. They share the
logic and model assumptions. Agreement is useful evidence and leaves the
functional correctness of both checkers open. The linked check additionally
depends on the object format reader. The loader, surrounding program,
operating system, device behavior and timing remain outside these claims.

The tools assume a stable local snapshot. Run them with resource limits
for untrusted input. Keep the approved profile separate from the submission.
See the [wire format](format.md) for the exact checks and the
[replay benchmark](../benchmarks/submissions/README.md) to measure
verification time on your own submissions.
