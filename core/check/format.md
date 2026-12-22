# The `pel-arm64-1` submission format

The boundary consists of a local statement and an ordered sequence of
proofs about a byte string. None of the files contain paths to dependencies.
Check a stable snapshot and require a successful exit. The result applies
to the image whose digest appears in the receipt.

## Local statement

The recipient supplies five regular files. Replay the first four in order
as conservative extensions of the initial logic. Each can bind definitions
and named lemmas. None may export a `theorem` record.

| File | Contents |
| --- | --- |
| `base.holproof` | Logic, naturals, data types and supporting arithmetic |
| `arm.holproof` | [Machine state and execution](../../prover/theories/arm.thy) |
| `machine.holproof` | [Fetch and decoding](../../prover/theories/machine.thy) and [contract semantics](../proof/target.thy) |
| `policy.holproof` | The recipient's application-specific definitions |
| `predicate` | The name of a constant defined in the fourth file, followed by LF |

The name matches `[A-Za-z_][A-Za-z_0-9]{0,254}`. Its type is exactly
`bytes -> bool`. An application may select any such definition, including
a relation over executions or a protocol over a sequence of calls. A
[Python example](../author/statement.py) writes a complete
predicate without using the compiler's surface language or the prover.
The target and policy digests fix the interpretation of every name.

## Submitted directory

| File | Contents |
| --- | --- |
| `body.bin` | Little-endian AArch64 instructions, a positive multiple of four bytes below 1 MiB |
| `000.holproof` through `063.holproof` | One to 64 proof files numbered from zero without gaps |

The directory contains exactly these regular files. Each proof file,
including a local one, has a maximum size of 1 GiB. The receiver replays
each file with access to the definitions and named lemmas of earlier files.
The last file must export exactly one theorem. Its conclusion must be the
application of the local predicate constant to a constant of type `bytes`
defined in the submission. The label of the theorem and the name of the
image constant are free choices. The checked proposition cannot retain
assumptions, free term variables or unbound indices.

The image definition is a literal list of octets,
`Byte b0 (Byte b1 (... End))`. Numerals use `0`, `BIT0` and `BIT1`.
The checker also supports `join` on literal fragments. It requires the
proved equations for both `End` and `Byte` and bounds the pending stack
to three right operands. The extracted bytes must equal `body.bin` in
length and content. A hash or disassembly alone cannot establish equality.

## Proof records

The language is the existing `pel-hol-3` calculus. Write the header
`pel-hol-3` followed by LF. Use one space-separated record per line
and terminate every line with LF. Use ASCII names and decimal indices.
A `begin` record starts a block with empty type, term and inference
tables. Appending to a table assigns the next zero-based index. References
are local to the block unless explicitly imported. A small valid example
of a library lemma proves reflexivity on a boolean constant.

```text
pel-hol-3
begin
ta bool
ta fun 0 0
ta fun 0 1
c T 0
c = 2
a 1 0
a 2 0
REFL 0
lemma true_refl 0 3
```

| Table | Records |
| --- | --- |
| Types | `tv name` for a type variable, `ta name type...` for a constructor application |
| Terms | `v name type`, `c name type`, `b index type` for free variables, constants and bound variables |
| Terms | `a function argument`, `l function_type body` for application and abstraction |
| Inferences | `REFL term`, `TRANS proof proof`, `COMB proof proof`, `ABS variable proof`, `BETA redex` |
| Inferences | `ASSUME term`, `EQMP equality proof`, `DEDUCT proof proof` |
| Inferences | `INST proof variable term ...`, `INSTTYPE proof name type ...` |
| Inferences | `DEF name`, `ABSREP type_name`, `REPABS type_name`, `AXIOM name` |
| Inferences | `SEALED id` within a file, `NAMED name` from a prior file |
| Inferences | `COMPUTE term n rules... m equations... k constructors...` |

Bound variables use de Bruijn indices, with zero for the nearest binder.
Inferences produce sequents. Assumptions propagate through congruence,
transitivity, equality elimination and substitution. Abstraction forbids
a variable free in a hypothesis. Deduction antisymmetry removes each
conclusion from the other premise's hypotheses. `COMPUTE` takes indices
of previously checked characteristic theorems, checked first-order
equations and constructor terms. The checker evaluates the term itself.
The [example writer](../author/compute.py) demonstrates the
argument order for instruction decoding.

End a block with a binding or export. `define name term` binds a fresh
constant to a closed expression. `deftype name abs rep proof` uses a
proved witness for a new type. `seal id proof` keeps a sequent across
blocks. `lemma name proof term` publishes a closed fact to later files.
`theorem name proof term` exports a conclusion to the recipient. Both
compare the claimed term with the checked conclusion. A theorem export
alone does not create a named lemma.

The primitive axioms are `eta`, `select` and `infinity`. The kernels check
the definitions of the logical constants used by those axioms. See the
[Go reader](../../hol/check.go) and [Python reader](../../hol/check.py)
for the complete rule side conditions.

## Receipts and repeated checks

Let `H` be SHA-256 in lowercase hexadecimal. Define `S(role, fields)` as
`H` of the ASCII line `pel-arm64-1 <role>` followed by one line per field.
Every line ends in LF. Use these fields in order.

| Field | Value |
| --- | --- |
| `Target` | `S("target", [H(base), H(arm), H(machine)])` |
| `Policy` | `H(policy.holproof)` |
| `Predicate` | Name from the local file, without LF |
| `Claim` | `S("claim", [Target, Policy, Predicate])` |
| `Evidence` | `S("evidence", [H(000.holproof), ...])` in file order |
| `Image` | `H(body.bin)` |

A pin is a `Claim`. Different derivations of the same statement may
require different pins. A verifier never accepts a pin supplied in place
of replaying the proof. `Files` and `Steps` include the four local proofs.
Both verifiers accept `--linked EXECUTABLE SYMBOL` in place of `--image FILE`.
Use a little-endian ARM64 ELF executable or shared object with a symbol
table, or an unstripped ARM64 Mach-O executable. Supply the C symbol name
without the leading underscore added by Mach-O. The reader locates a
unique definition and compares the proved bytes at its address in both
the text section and the executable, nonwritable file mapping. ELF also
records the function size. On Mach-O the proof determines how many bytes
to check.

`Linked` is the digest of the entire file. `Symbol` and `Platform` identify
the checked entry point and target. The theorem covers the submitted
code under the selected model. Verification makes no claim about other
functions, loader behavior or changes to memory at run time.

For a series of local submissions, start `pel-accept --serve CLAIM_DIR PIN`.
The first output line identifies the pinned statement. Send one JSON
object per line on standard input. The required fields are `Package`
(a local path), `Image` and `Evidence`. Obtain these from
`python3 -IB core/check/submission.py --request PACKAGE` or compute them
as above. Only the recipient should supply filesystem paths. The helper
computes a request without evaluating its validity.

Each response has a `Result` with the same fields as a fresh verification,
plus `ReusedFiles`, `ReusedSteps` and `Error`. Match the claim, image and
evidence to the outstanding request and require `Result.Accepted`.
The selected profile is an immutable in-memory snapshot. Start a new
process to choose another one. The checker hashes the current files and
reuses only the identical ordered prefix of the last successful submission.
A changed file invalidates its entire suffix. The last file is always
replayed and the proved bytes are compared again. Failed submissions
cannot replace the saved prefix. Nothing is persisted across processes.
