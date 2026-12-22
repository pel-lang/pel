# Executable references

A function describes the behavior a caller expects. A compiler or a human
can supply the instructions. Pel checks that the AArch64 bytes implement
the function and satisfy its contract.

This is an experimental compiler in the source tree. Build it from the
repository root with the [development tools](../docs/install.md#build-from-source).

```sh
sh core/build.sh
work=$(mktemp -d)
python3 -IB core/verify.py core/examples/find_from.pel --out "$work/search"
python3 -IB core/verify.py core/examples/find_from.pel --receive "$work/search" --python
```

The first command after setup compiles a [search](examples/find_from.pel),
constructs proofs and replays them with the Go checker. The second starts a
fresh recipient and also runs the Python checker. Choose a new output
directory for each export. To check a different implementation, pass
`--image FILE` at either step. The file contains raw little-endian instructions.

## What the recipient chooses

Supply your own source and, if needed, a policy for a particular caller.
The recipient reconstructs the model, reference and obligations locally.
It takes the image and proof traces from the bundle. It ignores the sender's
source, scripts, model, manifest and receipts. With `--image` the recipient
also supplies the image. A local policy requires its own proof.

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
byte it uses to lie in that interval. The current reader accepts up to
sixteen alternatives after expanding the boolean expression.

The result must be reachable from zero by a sequence of valid steps. No
further valid step may start there. Memory must be unchanged. With multiple
possible steps this describes a maximal parse. To specify a unique answer,
make the next boundary unambiguous. The same rule checks
[frames](examples/frames/frame.pel) and [digits](examples/decimal/digit.pel).
The recipient selects the relation independently of the implementation.

## Language

Each file defines one total function. Arguments and results can be
`usize` (64 bits), `u8` or an enum. The first argument may be a byte slice,
shared or exclusively writable. It uses two registers for its address and
length. Scalars occupy one zero-extended word each. Up to eight input words
are available. The result is in x0. Enum tags start at zero in declaration
order.

* [lookup](examples/lookup.pel) uses an input bound. The compiler can remove
  the fallback branch. The recipient checks the code under the chosen bound.
* [stage](examples/stage.pel) distinguishes entry memory, an intermediate
  snapshot and the final state. Snapshots and assertions have no runtime cost.
* [find_from](examples/find_from.pel) uses a half-open range. Its contract
  states that no earlier byte in the search interval matched.

Operands evaluate left to right. Boolean guards short-circuit. Addition
and subtraction require a representable result. Discarding a computation
preserves its obligations. Slice writes currently use constant offsets.
A single forward loop over an immutable slice supports early returns,
`continue` and mutable locals. A `for` loop advances by one. A
`while cursor < bytes.len()` loop must advance the cursor on every back
edge. [Word counting](examples/words.pel) carries a counter and a mode.
The compiler infers bounds on these values and checks them at entry and
after each iteration. It can reject valid programs outside its instruction,
register or proof limits.

## Trust boundary

The local parser and elaborator select the typed reference and generate
safety obligations. Review the generated `reference.thy` and `demands.thy`
when evaluating that translation. The proof checks a witness for the input
conditions, the generated obligations, and the public laws on the same
final state as the exact computation. The machine proof starts from the
bytes. The [bridge](proof/bridge.thy) relates execution inside the image to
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
