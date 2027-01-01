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
| `body.bin` | Little-endian AArch64 instructions or the region records described below. The complete file is a positive multiple of four bytes below 1 MiB |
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

## Proof files

Every `.holproof` file is a text in the format `pel-hol-4`. This section says
all that a checker of such files needs. The [Go](../../hol/check.go) and
[Python](../../hol/check.py) checkers and the
[Pel checker](../../docs/programs/checker.md) read the same texts:
[one test](../tests/spelling.py) gives them the same good and damaged files and
asks for the same answer.

A small valid file proves that a boolean constant equals itself. The constant
`T` comes from an earlier file.

```text
pel-hol-4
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
end
```

### Spelling

- The first line is exactly `pel-hol-4`. A checker refuses any other first
  line. For `pel-hol-3` it says that the proof must be made again. There
  is no second way to read an old file.
- Every line ends with LF, also the last one. No line is empty.
- Exactly one blank (byte 32) stands between two words. No blank stands at the
  start or the end of a line. No other byte below 33 or above 126 occurs. So
  tabs, CR, zero bytes and letters outside ASCII are refused.
- The first word is the kind of the line. Each kind has a fixed number of words.
  After the header, only the kinds on this page may occur. A checker refuses a
  line of an unknown kind everywhere, also where it would do no harm. There are
  no comments.
- So only the header and `begin` start a block.
- A number has one to nine decimal digits and no leading zero. Zero is `0`.
- A name is any word. `7`, `end` and `\/` are names where a name belongs.
- The last line is `end`. Nothing follows it. It comes after a line that closes
  a block, or directly after the header. A file that was cut has no `end`.
- A checker refuses everything else and names the line.

### Lines

A block starts with `begin` and three empty lists: types, terms and theorems.
Each line in the next three tables adds one entry to its list. Entries are
numbered from zero in each list. A number refers to an entry of the same block
that an earlier line made. The lines before the first `begin` form a block too.

| Type | Meaning |
| --- | --- |
| `tv name` | The type variable `name` |
| `ta name type...` | The type `name` applied to its arguments, in number as declared |

| Term | Meaning |
| --- | --- |
| `v name type` | A free variable. Two variables are the same if name and type agree |
| `c name type` | A constant. The type is an instance of the declared one |
| `b index type` | A bound variable. Index 0 is the nearest `l`, 1 the next one outside |
| `a function argument` | Application. The function has type `fun A B`, the argument `A`, the result `B` |
| `l type body` | Abstraction. `type` is the whole type `fun A B`, `body` has type `B`, index 0 in it has type `A` |

The prover calls the variables that it made itself `%0`, `%1` and so on, and starts again in
each file. This keeps the tables of names small. To a checker they are names like any other.

A proved entry is a set of hypotheses and a conclusion, all of type `bool`.
Terms are compared as trees, without regard to entry numbers. `s = t` stands for
`=` at the type `fun A (fun A bool)` applied to both. In the table `H` and `K`
are the hypotheses of the first and second premise.

| Theorem | Result |
| --- | --- |
| `REFL t` | `t = t`. No index of `t` is loose |
| `TRANS p q` | From `a = b` and `b = c`: `a = c` with `H` and `K` |
| `COMB p q` | From `f = g` and `x = y`: `f x = g y` with `H` and `K` |
| `ABS x p` | From `s = t`: `(\x. s) = (\x. t)` with `H`. `x` is a variable that is not free in `H` |
| `BETA t` | `t = u` where `t` is `(\x. s) a` and `u` is `s` with `a` for index 0 |
| `ASSUME t` | `t` with the hypothesis `t` |
| `EQMP p q` | From `a = b` and `a`: `b` with `H` and `K` |
| `DEDUCT p q` | From `a` and `b`: `a = b` with `H` without `b`, and `K` without `a` |
| `INST p x t x t...` | Puts closed-index terms `t` for the free variables `x` of the same type, all at once, also in `H` |
| `INSTTYPE p name type...` | Puts types for type variables, all at once, also in `H` |
| `DEF name` | `name = t` for a constant that a `define` line made |
| `ABSREP name`, `REPABS name` | The two laws of a new type, see below |
| `AXIOM name` | One of the three axioms, see below |
| `SEALED number` | The theorem that an earlier `seal` line of this file kept |
| `NAMED name` | The theorem of a `lemma` line of an earlier file, not of this one |
| `COMPUTE t n p... m p... k t...` | `t = v`, see below |

If a variable or type variable stands twice in one `INST` or `INSTTYPE`, the
first pair counts. Both may have no pair at all.

These lines close a block or use its results. Entries and closing lines may
alternate in one block. Before a `begin` no closing line is needed: a block
without one is checked and has no effect. Only `end` asks for a closing line
directly before it, unless the file has no block.

| Line | Effect |
| --- | --- |
| `seal number theorem` | Keeps the theorem, with its hypotheses, for later blocks of this file. A number is used once in a file |
| `define name term` | A new constant that equals the term |
| `deftype name abs rep theorem term` | A new type |
| `lemma name theorem term` | Gives a theorem to later files. A name is used once |
| `theorem name theorem term` | States a result for the reader |

All `lemma` and `theorem` lines of one file with the same name state the same.

`lemma` and `theorem` need a theorem without hypotheses whose conclusion is
exactly the term. The term has no free variables. Type variables in it mean
"for all types". The free variables of a sealed theorem or of an axiom also mean
"for all values", since `INST` replaces them. A `theorem` line gives no lemma.

### Names

Types and constants have separate names, so a type and a constant may both be
called `tree`. Lemmas have names of their own as well. A name must be declared
before its use, by an earlier line or an earlier file, and it is declared only
once.

These exist from the start: the types `bool`, `ind` (no arguments) and `fun` (two
arguments), and the constants

```text
=  : 'a -> 'a -> bool
@  : ('a -> bool) -> 'a
```

`define` needs a term without free variables and loose indices. Every type
variable inside the term also occurs in its type.

`deftype name abs rep theorem term` needs a theorem `P x` without hypotheses.
The term is this `P x`. A checker compares it with the conclusion, as for a
`lemma`. So the text shows what the new type consists of. `P` has no free
variables. `P` is the function and `x` the argument of the outermost
application. Let `A` be the type of `x`.

- The parameters of the new type are exactly the type variables that occur in
  `P`, each once. Those that only `x` has do not count. The line does not list
  them, but `ta name type...` must give one argument for each. They are sorted
  by bytes, and a name comes before a longer one that starts with it.
- `abs : A -> name` and `rep : name -> A` become constants. The two names differ.
- `ABSREP name` is `abs (rep a) = a` for the variable `a` of the new type.
- `REPABS name` is `P r = (rep (abs r) = r)` for the variable `r` of type `A`.
- Two `deftype` lines with the same term make two different types.

### Axioms

`AXIOM` is allowed when these ten constants are defined, in this file or an
earlier one, exactly as follows up to the names of bound variables. A file that
defines some of them defines all of them.

```text
T        (\p. p) = (\p. p)
/\       \p q. (\f. f p q) = (\f. f T T)
==>      \p q. (p /\ q) = p
!        \P. P = (\x. T)
?        \P. !q. (!x. P x ==> q) ==> q
\/       \p q. !r. (p ==> r) ==> ((q ==> r) ==> r)
F        !p. p
~        \p. p ==> F
ONE_ONE  \f. !x y. (f x = f y) ==> (x = y)
ONTO     \f. !y. ?x. y = f x
```

Here `p`, `q`, `r` are of type `bool`, `f` in `/\` is `bool -> bool -> bool`, `x`
is `'a`, `P` is `'a -> bool`, and `f` in the last two is `'a -> 'b`.

| Axiom | Statement |
| --- | --- |
| `eta` | `(\x. f x) = f`, for `f : 'a -> 'b` |
| `select` | `P x ==> P (@ P)`, for `x : 'a` |
| `infinity` | `?f. ONE_ONE f /\ ~(ONTO f)`, for `f : ind -> ind` |

### Arithmetic

`COMPUTE t n p1 ... pn m q1 ... qm k c1 ... ck` evaluates `t`, a term without free
variables and loose indices, and gives `t = v`. It adds no axiom: the `p` are
theorems that say how the numbers behave, the `q` are defining equations, and the
`c` are constructors. All `p` and `q` have no hypotheses.

- A numeral is `0`, or `BIT0` and `BIT1` applied to a numeral, lowest bit
  outside, without a `BIT0` on `0`. It is below 2^128.
- Each `p` is one of the laws listed as `COMPUTE_RULES` in
  [check.py](../../hol/check.py), for example `SUC (BIT0 n) = BIT1 n`. An
  operation (`SUC + * DIFF DIV MOD < <= = COND /\ \/ ~`) may be used only if the
  laws that `COMPUTE_NEEDS` lists for it are among the `p`.
- `0`, `BIT0`, `BIT1`, `T`, `F` and the operations are recognised by name. Each one that this
  file or an earlier one defines must have exactly the type that its laws use, for example
  `0 : num` and `SUC : num -> num`. A more general type such as `0 : 'a` is refused, since
  the laws are proved for `num` only. Only `=` and the two branches of `COND` may have any
  type, and `=` is evaluated on `num`.
- Each `q` is `f x1 ... xj = body`, where `f` is a constant that is not built in,
  the `x` are different variables, no type variable occurs, and neither an `x`
  nor the body is a function.
- The value `v` consists of numerals, `T`, `F` and constructors with all their
  arguments. `DIFF` below zero, division by zero and results of 2^128 or more are
  refused.

### Limits

A checker may give up on a valid file when it runs out of room. It then says so
and does not call the proof wrong. The Go and Python checkers stop `COMPUTE`
after 40 million steps or 4,000 nested calls. The Pel checker holds 16,777,216
seal numbers.

The Go and Python checkers also print the statement of each `theorem` line. They
refuse a statement with a constant that a reader could take for something else,
such as `42` or `x0`. Allowed are words of letters, digits, `_` and `'` that start
with a letter or `_`, except `x` followed by digits, and the usual signs of logic
and arithmetic. The Pel checker prints only the names of the theorems.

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

## Linked images

For one `--verify` request, both verifiers accept one of the following
options in place of `--image FILE`. Supply a little-endian ARM64 ELF
executable or shared object with a symbol table, or an unstripped ARM64
Mach-O executable. Omit the leading underscore added by Mach-O.

For `--linked` and `--regions`, a name starts with an ASCII letter or underscore.
Digits are allowed after the first character. A dot can separate nonempty
components, including numeric ones. Names are at most 255 bytes. The reader
compares each literal byte. A period in a name has no pattern meaning.
Interval and predicate names retain their ordinary identifier syntax.

- `--linked EXECUTABLE SYMBOL` checks all of `body.bin` at one symbol.
  The receipt identifies it in `Symbol`.
- `--interval PROGRAM FIRST SECOND SPLIT` checks two adjacent symbols in
  increasing order of both file offset and virtual address. Give the byte
  distance from the first symbol to the second as a positive decimal
  integer without a sign or leading zeros. It must be a multiple of four
  strictly less than the length of `body.bin`. The first symbol covers
  the first `SPLIT` bytes and the second covers the remainder. The receipt
  records `FirstSymbol`, `SecondSymbol` and numeric `Split`. It omits
  `Symbol`. This option is unavailable in verification sessions.
- `--regions PROGRAM NAME1,NAME2,...` checks 1 to 32 distinct symbols
  in increasing virtual address order. Supply the comma-separated names
  as one argument without spaces. The first symbol selects code. Prefix
  any later name with `@` to select read-only data, as in
  `--regions PROGRAM classify,@table.0,@table.1`. The tag belongs to the
  selection and receipt. Name length and uniqueness apply to the underlying
  symbol. Each name selects one record in `body.bin`, in order. This
  option is unavailable in verification sessions.

Each name must identify a unique definition. The two names in an interval
must differ. The reader compares each proved code slice at the symbol address in
both the text section and the executable, nonwritable file mapping. ELF
function sizes must match the slices. On Mach-O the proved image, region
lengths or interval split determine how many bytes to check.

For all three options, `Linked` is the digest of the entire program file and
`Platform` identifies the target. The placement fields describe layout
only. Any claim about an execution entry point must come from
the selected predicate. Verification makes no claim about other functions,
loader behavior or changes to memory at run time.

### Region records

For `--regions`, concatenate the following fields for each selected symbol.
There is no count, padding, name or trailing data in the file.

| Field | Encoding |
| --- | --- |
| Offset | Unsigned 32-bit little-endian byte distance from the first selected symbol's virtual address |
| Bytes | Unsigned 32-bit little-endian length of the region in bytes |
| Contents | Exactly `Bytes` bytes at this symbol |

The first offset is zero. Each offset and length is a multiple of four.
Lengths are positive. The next offset must be at least the previous
offset plus its length. The reader checks every address difference against
the same program. Gaps between selected regions are unrestricted. File
offsets may differ from virtual displacements. Code regions may share
file bytes. With `--still` the reader checks only the code regions.

The selected predicate receives the complete encoding, including the
offsets and lengths. The receipt's `Image` and `Bytes` cover that encoding.
Its `Regions` array contains an object for each record in selection order
with the string `Symbol` and numeric `Offset` and `Bytes`. The top level
omits `Symbol`, `FirstSymbol`, `SecondSymbol` and `Split`.

### Read-only data in regions

For a tagged record, the reader checks the exact bytes at the named
symbol. Its section and a single readable, nonwritable load segment
must agree on the file location and cover the entire selected extent.
The reader rejects overlapping data symbols and competing section or
segment mappings of the selected addresses or file bytes.

- ELF requires an `STT_OBJECT` of the exact proved size in an allocated
  `.rodata` section of type `SHT_PROGBITS`. The section must be read-only,
  nonexecutable, uncompressed and outside thread-local storage. Its load
  segment may also contain executable code.
- Mach-O requires a regular data symbol in `__TEXT,__const`. Neither
  initial nor maximum protection may allow writes. Mach-O symbols have
  no independent size field. The proved extent starts at the symbol and
  must stay within the section and end before or at the next named constant.

An execution claim that reads a constant remains conditional on the
selected predicate's loaded-memory premise. At the claimed load address,
memory must contain the specified bytes and permit the specified reads.
The receipt establishes file placement and contents. It gives no guarantee
that a loader or subsequent execution preserves those bytes.

## Verification sessions

Both `pel-accept` and `python3 -IB core/check/submission.py` accept a
sequence of local requests on standard input. The recipient controls
all paths and chooses the pins. Keep inputs stable during each check.

| Mode | Profile | Initial output |
| --- | --- | --- |
| `--serve CLAIM_DIR PIN` | Snapshot taken at startup | The pinned statement with `Accepted` false |
| `--batch` | Reread and checked on every request | None |

Send one UTF-8 JSON object per line, up to 65,535 bytes before the newline.
Every field is a nonempty string. Use the exact field names once each and
lowercase hexadecimal digests.

- Include `Package` (the submission directory), `Image` and `Evidence`.
- In batch mode also include `Profile` (the local profile directory) and
  `Claim` (the pin).
- To check a linked function include `Executable` (the file path),
  `Linked` (the digest of that file) and `Symbol` together.

Generate one line with `python3 -IB core/check/submission.py --request PACKAGE`.
Add `--profile CLAIM_DIR PIN` for a batch and `--linked EXECUTABLE SYMBOL`
for a linked function. This helper computes identifiers without checking
the proof.

Read one response per request, in order. Require an empty `Error` and
`Result.Accepted` set to true. Match the claim, image, evidence and any
linked file digest and symbol in `Result` to the request. A session can
exit successfully after rejected requests. An exit status alone cannot
establish acceptance.

`ReusedFiles` and `ReusedSteps` count previously checked work. The checker
can reuse the identical ordered prefix of the last accepted proof chain,
including local proofs. It hashes each file before reuse except for a
profile pinned at startup. Changing a file invalidates its entire suffix.
Changing the claim prevents reuse of all submitted proofs. The checker
always replays the last proof, compares the proved bytes and repeats any
linked image check. Rejection leaves the last good prefix intact. The
process never imports or saves a cache on disk.
