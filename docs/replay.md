# Check a linked function on another machine

`pel-accept` reads a proof and the executable as data. It never runs the
program. The checking machine needs just this tool, a statement you have
approved, the proof package and the executable. It can work offline without
Pel source, a compiler, a prover or a cache.

Here is a complete exchange for [the line index](../examples/location).
In a [source checkout](install.md), start at the root of the built tree
with fresh output paths. With an installed kit, work in a separate
directory containing your copy of `examples/`. Use `pel` on your path and
prefix script paths with the kit directory. The two preparation steps
can happen on separate machines.

## Choose the claim

As the recipient, choose the contract. Given sorted line starts,
`after` should return the first index whose start exceeds `pos`, or the
length if none does. Equal starts are allowed.

This exchange checks the public entry. To check the entry used by a
build with `--keep-call after`, choose `pel_body_after` in the declaration
and in both readers' `--linked` arguments. Pass `--keep-call after` to
`pel check` as well. The premise about sorted starts applies to both
entries.

```sh
cat > after.peli <<'END'
fn after(starts: &[u64], pos: usize) -> usize
  stack 0
  requires forall k in 1..starts.len(): starts[k - 1] <= starts[k]
  ensures result <= starts.len(),
          result < starts.len() ==> starts[result] > pos,
          forall j in 0..result: starts[j] <= pos;
END
python3 -IB core/offer.py claim after.peli approved
python3 -IB core/check/submission.py --identify approved --show > statement.json
python3 -IB -m json.tool statement.json
```

This one-time preparation uses `pel-core` and `pel-prover` to translate
your declaration and the local machine model into the files in `approved/`.
It needs no implementation. Review the target and the translated definitions,
including the input conditions (`asked`) and result (`wanted`). If you rely
on the translation, include those tools in your [trust boundary](../core/README.md#trust-boundary).

Identification reports `Accepted: false` because no implementation has
been checked yet. Once you approve the statement, save its `Claim` identifier.

```sh
python3 -IB -c 'import json
print(json.load(open("statement.json"))["Claim"])' > after.pin
```

Keep `approved/` and `after.pin` under your control. A sender who chooses
both can choose what the proof means. The pin identifies the statement,
so you can reuse it across builds. Choose the symbol separately.

## Send the proof and program

The author builds the example and exports the proof in the
[portable format](../core/check/format.md).

```sh
bin/pel check examples/location after --exact-result --out proof
python3 -IB core/offer.py pack proof package --compact
cp proof/program location
```

Send `package/` and the unstripped executable `location`. Keep the executable
outside the package. The package contains only `body.bin` and numbered proofs.

## Check the files

Use your own `pel-accept` for the checking host. You can copy it from
`target/release/` or, in a source checkout, build it with Go using `sh core/check/build.sh`.
Put it beside your `approved/` and `after.pin` and the received
`package/` and `location`. On a stable copy of the files, run

```sh
read -r pin < after.pin
./pel-accept --still --verify approved "$pin" package --linked location after
```

Require a successful exit and `Accepted` set to `true`. Check that `Claim`
matches your pin, `Symbol` is `after` and `Linked` is the SHA-256 of the
executable you intend to use. `Image` and `Bytes` identify the proved bytes
at that symbol. ELF requires the exact function size. On Mach-O the proof
covers that many bytes starting at the symbol. `--still` also checks for
stack pointer changes and uses of register x18.

A caller can change while this proof still passes. Its executable digest
will change. **Only `after` is covered.** The caller must supply sorted
starts. The index validator, batch processing and file handling remain open.

For a [second independent reader](../core/check/README.md), copy
`hol/check.py`, `core/check/submission.py`, `core/check/linked.py` and
`core/check/still.py` from your trusted tree, preserving their paths.
Use Python 3.10 or later with its standard library.

```sh
python3 -IB core/check/submission.py --still --verify approved "$pin" package --linked location after
```

### Also check an object file

To check the complete symbol in a specific object, ask for the original
`proof/` directory too. In your [full Pel tree](programming.md#checking-a-linked-function),
use your declaration and the chosen files. This command starts
`pel-prover` to prepare the local model and statement.

```sh
bin/pel verify proof after.peli --object proof/component.o --program location
```

Compact proof directories depend on the local machine model. If a proof
step fails after an upgrade, the proof may use a different model, be
damaged or belong to a different contract. Use `--verbose` to see the
failing step. Check your declaration, object and executable. With the
intended toolchain, generate a proof in a new directory and check it
against the original executable.

```sh
bin/pel check after.peli --object proof/component.o --out renewed
bin/pel verify renewed after.peli --object proof/component.o --program location --python
```

## Check an inlined loop

The [location resolver](../examples/location) also contains an inlined
binary search. A proof of the exported `after` function leaves this copy
open. To check the copy, first [produce the loop proof](programming.md#checking-an-inlined-loop).
Send `loop/submission` and the executable `locate`.

As the recipient, use a fresh directory. Choose your own declaration
and select the instructions in the executable. For the example, start
with [after.peli](../examples/location/after.peli).

```sh
bin/pel sites examples/location/after.peli --loops --program locate --out ranges
cat ranges/0.json
python3 -IB core/offer.py claim examples/location/after.peli approved-loop --program locate --site ranges/0.json
python3 -IB core/check/submission.py --identify approved-loop --show > loop.json
python3 -IB -m json.tool loop.json
```

Check the symbol and executable digest, then the offset, length and
registers against the code you want to check. Review `sliced` in the
statement. It assumes a sorted input slice at the selected entry and
requires the first greater index or the slice length at the end of the
range. Save your chosen `Claim` in `loop.pin`.

On the checking host, use your own readers and approved statement.
The compiler, prover and loop guide are no longer needed.

```sh
read -r pin < loop.pin
./pel-accept --verify approved-loop "$pin" submission --linked locate pel_local_resolve
python3 -IB core/check/submission.py --verify approved-loop "$pin" submission --linked locate pel_local_resolve
```

Require both readers to accept and agree. Check `Linked` against the
digest you selected. The receipt gives the size of the complete symbol
in `Bytes`. The claim covers the instruction range you reviewed. The
path into the loop, the next branch and the other lookup paths remain open.

For the [proof that follows the result](../examples/location/README.md#follow-the-search-result),
send `delivered/submission` as `submission` and add `--handoff` to the recipient's
`pel sites` command. Review the destination and register in `handoff`
and any [stack slot](programming.md#following-a-loop-result) before
preparing the claim. Look for `delivered_site` in the statement and the
receipt. It includes `sliced` and checks the branch, move and any selected
store. The two claims have different identifiers. Keep the same enclosing
symbol in both `--linked` arguments.

When a site uses a slice, check whether its length names a register.
A null slot quantifies the length independently of the register file.
Review any extra registers listed in `clobbers`. The proof leaves
their values unconstrained at exit unless they are named results.

For repeated instructions, review the definition of `copy_at`. Check
that `sliced` includes a conjunct for every offset you selected. Each
conjunct assumes entry at that address. A proof for several copies
leaves the code between them open. Approve the complete list before
pinning the claim.

A producer can omit unused lemmas. This changes the evidence digest,
file count and step count. The recipient still chooses the claim and
executable independently and checks every dependency of the result.
A missing step leaves the submission unverified.

## Check a lookup table

A compiler can replace a series of comparisons with a table lookup.
A proof about the indexing instructions alone would leave the contents
of the table unspecified.

In [the mail index example](../examples/mailidx/README.md), select the
comparison with `pel sites --expressions`. The site identifies a range
of instructions and a read-only symbol. The recipient chooses the
expected answer for each command and the default for every other key.
The proof covers the actual bytes of the table and the instructions
that locate and read it. You can change the indexing algorithm without
changing the declaration.

For a lookup, review `classified` in the approved statement. The image
contains two regions, the enclosing function and the table. Use
`--regions PROGRAM 'FUNCTION,@TABLE'` with both standalone readers,
substituting the names from the reviewed site. The `@` marks a data
symbol. Review the offsets and sizes in `Regions`. The theorem covers
the selected range within the function. It assumes that the code and
table are loaded at the stated separation and that the entry address
has the stated remainder modulo 4096.

For the [WAV indexer](../examples/waveidx/README.md), choose
`--symbol pel_local_role` in place of `--site FILE` with
`core/offer.py claim`. Review `classified_call` and use the same
two-region format. The proof starts at function entry with the slice
address in x0 and its length in x1. It reaches the incoming x30 with
the result in x0, the same memory and registers from x16 up preserved.
The return address must lie outside the function. The loaded code must
be protected against writes, the table readable, and the address at
entry plus eight must have the specified remainder modulo 4096. These
conditions apply even when the length check skips the table. Reaching
the function and continuing execution after return remain open.

## Check a linked interval

[The ELF reader](../examples/phnum) calls `count_offset` from `phnum`.
The proof covers the bytes of both functions and states what happens
on entry to `phnum`. With a full kit, choose your own declaration and
executable. Check the example's proof with both readers.

```sh
bin/pel verify phnum-proof examples/phnum/phnum.peli --through count_offset --program phnum --python
```

This builds a local policy from the chosen declaration and caller
position. It requires one direct call instruction from the caller to
the helper. An individual execution can skip the call. The command
ignores the sender's copies of the declaration, policy and executable.
As above, review the translation or include the local preparation tools
in the trust boundary.

### Check two separate regions

The `routed` predicate covers two code regions. The submitted image
prefixes each region with two little-endian 32-bit words giving its
offset from the lower address and its length. The receipt's `Bytes`
includes these headers. Use `Regions` to see how many instruction bytes
were checked for each symbol.

The claim requires a viable entry, a return from the caller and the
same stack bound under the disturbance assumptions described below.
It holds for every sequence of bytes of the intervening length. The
whole span must be loaded and protected against writes. The return
address must lie outside it. These conditions do not establish any
independent property of functions in the gap.

For a borrowed slice, check the memory premises even if the caller
can reject an unexpected length immediately. With `&[u64]`, the byte
length is eight times the element count and must be less than 2⁶³.
The entire range must fit in the address space, be readable and be
disjoint from the frame. The helper is checked along paths from the
caller. Its other uses need their own claims.

For a local caller declared in `storage.peli` and a helper named
`pel_local_blocks`, you can prepare the statement without a submission.

```sh
python3 -IB core/offer.py claim storage.peli approved-call --routed pel_local_blocks --program app
python3 -IB core/check/submission.py --identify approved-call --show
```

Check the caller offset, both lengths and the gap. Review the input,
memory, stack and result conditions in the statement. For offline
replay use `--regions app SYMBOL1,SYMBOL2` in increasing address order.
The same proof can apply after a change in the gap. Always match the
receipt's `Linked` field against the program you intend to use.

### Prepare an interval claim for offline use

Choose two adjacent symbols in your unstripped executable in increasing
address order. Record their distance in bytes. For example, if
`count_offset` comes first and `phnum` starts 144 bytes later, the caller
offset is 144. If `phnum` comes first its offset is zero. Check the layout
again after rebuilding.

For the first layout, prepare a local statement and inspect it.

```sh
python3 -IB core/offer.py claim examples/phnum/phnum.peli approved-call --interval-entry 144
python3 -IB core/check/submission.py --identify approved-call --show > call.json
python3 -IB -m json.tool call.json
```

Review the requirements, results, stack allowance and initial program
counter in `direct` and `guarded`. The `retained` predicate requires viable
inputs, a return under the model and a stack bound under its disturbance
assumptions. These require aligned, loaded code that cannot be written,
a return address outside it, word-sized registers, a valid slice with
the declared permissions and a suitable stack.

Keep the approved directory and save the `Claim` identifier from
`call.json` in `call.pin`. Transfer the sender's `phnum-proof/submission`
and the program separately. On the offline machine, run

```sh
read -r pin < call.pin
./pel-accept --verify approved-call "$pin" submission --interval phnum count_offset phnum 144
```

Require acceptance, your claim, the expected image and executable
digests, and the exact physical layout in `FirstSymbol`, `SecondSymbol`
and `Split`. Only your chosen predicate specifies the initial program
counter. Calling the helper on its own requires a separate claim.

## Check the caller's setup

For the [digits example](../examples/digits/README.md), choose the
contract, executable, caller and linked helper. The default build puts
selection and conversion into one loop.

```sh
pel verify pair examples/digits/output.peli --program render \
    --chain pel_local_emit pel_compose_6_digits_ascii --from-entry --python
```

The readers check execution from the first instruction of
`pel_local_emit` through the return of the selected helper. Check the
reported frame size against the writable space below the aligned stack
pointer. That space must be separate from the input slice. The proof
covers register saves and argument copies. The subsequent write and
stack restoration remain open.

For a build with two calls, specify `--chain pel_local_emit digits ascii`.
This checks the length guard and the shortened slice as well. With two
calls, omitting `--from-entry` selects a different claim starting at the
first call. The two proofs have different claim digests even when they
cover the same symbols.
