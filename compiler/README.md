# The Pel compiler

The [Pel command](../bin/pel) uses this crate for programs with `fn main()`
and components with a separate contract. Start with [Writing a program](../docs/programming.md).
The compiler resolves the entry and its dependencies, specializes generic
functions and builds a control flow graph with explicit loans and cleanup.
It selects AArch64 instructions, assigns registers and writes Mach-O or ELF
objects. It emits startup code and argument accessors. The [file
library](../lib/file.pel) calls system functions through [typed native
declarations](../docs/programming.md#host-functions). The
`pel build` command and the development `exe` command use the same
linker arguments. Both invoke `ld` directly. macOS links against the
system SDK. Linux uses the startup objects and libc from the system
development package. Only explicit `--host` sources use the C driver
to compile and link.
The [independent verifier](../core/check/README.md)
checks machine-code claims against the recipient's declaration.

The commands on this page use the compiler directly from the `compiler` directory.
They expose individual stages for compiler development.

```sh
cargo test --locked
cargo build --locked --release
p=../target/release/pel-compiler
"$p" dump programs/array.pel programs/starts.pel
"$p" object programs/array.pel programs/starts.pel -o starts.o
"$p" exe --entry reverse programs/array.pel programs/reverse.pel -o reverse
printf 'one\ntwo' | ./reverse
"$p" object --hooks programs/array.pel programs/starts.pel programs/reverse.pel tests/faults.pel -o faults.o
cc tests/faults.c faults.o -o faults
./faults
```

## Evaluation and storage

By default the input is an ordered list of ASCII files forming one module. Keep declarations and complete seal blocks within a file. For a named project use the selection mode below. All functions are checked. Private code has concrete instances for the types it uses. Loops iterate over half-open ranges with the endpoints evaluated once. The language evaluates operands from left to right, including the receiver and index before the right side of an indexed store. Boolean operators short circuit. A function has pure computation with access to argument slices, allocation authority or allocation and descriptor I/O authority. There is no hidden operator overloading.

Omit the result or write `-> ()` for a function that returns no value. A call is a statement and produces no status. Reaching the end of the body, `return;` and `return f(args);` with another such function all run the usual cleanup. Use `match try` to handle fallible calls locally. Effects are still explicit. The hosted entry point accepts `fn main()` and exits successfully on normal return. The static Linux filter requires an error result. No-result functions have no independent machine receipt yet.

A fallible signature propagates checked failures along explicit graph edges and clears the value on propagation. Explicit returns may supply their own pair. Other signatures trap on a failed check. Termination, stack use and absence of traps are open obligations.

Use `return f(args);` when both functions return `error` or exactly the same `(T, error)`. A scalar result can carry partial progress. If `f` returns `(n, 34)`, a direct return preserves both words. Writing `return (f(args)?, 0);` would propagate `(0, 34)`. Buffers, views and records become available to the caller only on success. Their usual ownership and loan checks apply. Argument checks and `using` cleanup still run. The first error wins. A cleanup error after success clears the value. Scoped acquisitions require `using`.

A buffer owns zero or more initialized elements. A resize takes an editable owner, preserves the common prefix, initializes newly visible elements to zero and invalidates derived views. A growth above the signed byte limit fails before calling the allocator. Failed allocation preserves the descriptor and returns 12. Zero size releases the storage. A failed inner operation releases local owners in reverse order before propagating the error. Explicit movement empties the old slot and changes who performs cleanup. Loans extend to their last live use through loops and evaluation temporaries. Release has no recoverable error in the chosen libc interface. These rules neither roll back prior external effects nor protect against an allocator violating its contract.

In generic code, `needs_drop[T]()` is a boolean constant after specialization. It is true if a value of type `T` can own a buffer, including through a field or enum payload. A borrowed view has no buffer to release. The predicate says nothing about a separate `using` finalizer, or whether the value can be copied. Both branches of a conditional still undergo type, effect and loan checking. The [vector module](../lib/vector.pel) uses it to truncate a vector of scalar records without visiting the discarded elements.

A request that changes the size of heap storage is an observable operation, even if the caller uses only its status. Valid growth requests the new byte size once. Shrinking a buffer of plain elements to a shorter nonempty buffer also requests its new size. For elements that own storage, a shorter nonempty buffer retains its backing allocation after destroying the removed suffix. A request with unchanged size does nothing. An empty result from a failed request must be distinguished from a successful empty buffer. An owned value with no remaining uses still owes cleanup. These requirements do not constrain compiler-created temporaries invisible to the program. Run `sh tests/allocation.sh` to test failure at each request with both the normal allocator symbols and the testing interface.

For a counted loop over complete records, checked range analysis can use a successful division by a constant width. If the count is the number of whole records in a view, the count times the width fits in that view. A checked comparison before the loop can establish the same fact. The compiler carries these bounds through the loop header using the saved count and fixed input values or immutable view lengths. Header subtraction, narrowing and accesses to other buffers still need their own bounds.

Optional search can skip the initial zero stores for a fresh integer buffer when the next counted loop writes every element before any read of its contents or another observable operation. The loop must start at zero, reach the allocation length and write one complete element at the current index on each iteration. An unresolved check, call, early exit, view of the contents or read from the destination keeps the initial stores. Allocation requests, failure behavior and later growth are unchanged. Use `--without-search` to retain ordinary initialization. This optimization has no machine proof.

## Integers

The signed types `i8`, `i16`, `i32` and `i64` use two's complement. The unsigned types are `u8`, `u16`, `u32` and `u64`. On these targets `usize` is `u64`. Arithmetic and bitwise operators extend operands to 64 bits, preserving their values. For example, adding two `i8` values gives an `i64`.

Use operands of the same signedness for arithmetic, comparisons, `&`, `|` and `^`. A plain unsigned literal that fits `i64` can appear on either side of a signed operand. An unsigned constant or an expression such as `1 + 2` needs an explicit conversion. A literal with a minus sign is signed. Unary minus requires a signed operand.

An implicit conversion preserves the value. An assignment, argument, return or store that would change it fails with status 34. An explicit integer cast with `as` takes the low bits of the extended word and interprets them in the target type. For example, `255 as i8` gives `-1` and `-1 as u16` gives `65535`. A cast cannot undo an earlier failure.

In a function body, indices, slice endpoints, loop bounds and allocation counts convert to `usize`. Negative values in these positions and out-of-bounds accesses fail with 34. Contract indices and quantifier bounds must have unsigned types.

Addition, subtraction, multiplication and negation fail with status 75 on overflow. Signed division rounds toward zero. A nonzero remainder has the sign of the dividend. Division and remainder both fail with 33 for a zero divisor and with 75 for `-9223372036854775808` divided by `-1`.

Shift counts must be unsigned. A count of 64 or more fails with 75. Signed `>>` copies the sign bit and unsigned `>>` fills with zeros. Signed `<<` keeps the low 64 bits. Unsigned `<<` fails with 75 if it discards a set bit.

`wrapping_add`, `wrapping_sub` and `wrapping_mul` keep the low 64 bits with the same signedness as the arithmetic operation. Only unsigned operands support `add_high` and `mul_high`. They return the upper half of the 128-bit sum or product. For positive `n`, `x.mul_high(n)` is below `n`. The optimizer uses this bound only when the positivity condition holds. The producer can prove the bound for the receiver from natural-number arithmetic.

`x.leading_zeros()` and `x.trailing_zeros()` count consecutive zero bits from the high and low ends of the extended word. Both return a `usize` and give 64 for zero. For a negative `x`, `x.leading_zeros()` gives 0. The word methods also work in constants and source contracts.

## Local arrays

Use `let mut bins = local_array[usize](256);` to bind a fresh exclusive slice of 256 zeroed words. Use a positive integer literal or a named positive integer constant for the length. The element type must be an integer after specialization. Functions and operation parameters cannot be named `local_array`. Local bindings can. Use the call as the complete initializer of a mutable binding. It needs no effect annotation and has no allocation or recoverable failure. Every access follows the usual slice bounds, conversion and borrowing rules. A helper may return a loan to the enclosing function. No loan into this storage may escape the declaring function.

The compiler reserves fixed space in the function frame and initializes the slice where its declaration executes. An unused declaration can disappear. Put declarations outside loop bodies. A helper called from a loop can use a fresh array on each invocation. The compiler rejects declarations in directly or indirectly recursive functions. It counts each declaration, even in different branches, rounded up separately to eight bytes. The total per function may be at most 2,048 bytes.

A function that emits local arrays has a 4,096-byte frame limit including outgoing arguments, register spills, saved registers and compiler scratch. If optional search exceeds the limit the build retries ordinary code generation. A frame that still exceeds the limit causes a build error. The caller must supply enough stack for the full call chain. Machine page and proposal export remain unavailable for these functions and their callers.

## Scalar constants

Declare a value at module scope with `const MASK: u32 = (1 << 31) | 0x400;`. Use `use flags: MASK as ACTIVE;` in a named project. A scalar constant may be `bool` or any integer type. A decimal or hexadecimal numeral must fit a 64-bit word. The smallest negative literal is `-9223372036854775808`. Hexadecimal uses `0x` or `0X` followed by digits without separators. An initializer may use other constants in any order, grouping, unary and binary operators, word methods and integer casts. The result must fit the declared type. The declaration does not change the arithmetic in the initializer. For example, `const LOW: i16 = -1;` is valid, but `0 - 1` overflows before conversion. Both sides of a logical initializer must be well defined. Cycles, calls, reads from runtime storage and failed arithmetic reject the selected program.

Scalar constants need no storage. They retain their declared type in a function, including inferred local types. A local binding hides a same-named constant for the binding's scope, starting after initialization. Contracts resolve names in the same way. The exported page prints literal values in decimal or as truth values. A standalone receiver declaration has no ambient constant scope and still uses decimal numbers. See `tests/values.pel` for an example.

## Static byte views

Double quotes create a shared `&[u8]` with program lifetime. Write printable ASCII directly, except for the quote and backslash. The escapes are `\"`, `\\`, `\n`, `\r`, `\t`, `\0` and `\xHH` with exactly two hexadecimal digits. Every decoded byte contributes one to the length. No terminator is added. The empty literal `""` has length zero.

```pel
const HEADER: &[u8] = "data\0\xFF";
const NAME: &[u8] = HEADER[..4];
const VERSION: u8 = HEADER[5];

fn label(known: bool) -> &[u8] {
    if known { return NAME; }
    return "unknown";
}
```

Static initializers may use other byte constants, ranges, lengths, indexing and explicit byte fields. Invalid bounds or widths reject the declaration. Operations inside functions use the usual slice checks. A view can travel through a generic function or a field of a private result. It grants no mutation, transfer or release rights. When other return paths lend argument data, the caller keeps each possible argument loan until the last use of the result.

A generated unit keeps its own read-only data. Literal roots start at eight-byte boundaries. A constant subrange keeps the same alignment as a runtime slice of the same bytes, including through nested ranges. Equal byte sequences may share storage when their start offsets agree modulo eight. A body edit replaces the data with its unit. Changing a selected constant rebuilds the selection. Contracts and receiver declarations cannot refer to static byte views. A scalar computed in a constant initializer still projects as its value. Ordinary page export and the `proposal` command reject direct or indirect uses of static byte storage. Exact result inference can handle some [classifiers with literal keys](../docs/programming.md#checking-a-classifier-from-entry-to-return). See `tests/literals.pel` for a hexadecimal formatter and binary field checks.

### Comparing short byte strings

A private, pure comparison can specialize at a call with a constant
byte string of length one through eight. The compiler checks the
length test, the iteration and every exit. For each fixed byte it
computes which of the 256 possible input bytes the loop accepts. A
masked comparison is available only if it represents that set exactly.
The length check guards all loads, including overlapping loads for
widths such as three or seven.

A sequence of these tests on the same input can return a constant
per match and a final default. Within each length the tests must agree
on a mask. The first answer for a repeated key wins. For groups of six
through 64 distinct keys the compiler searches for a collision-free
index, first by extracting bits and then by trying a bounded set of
multipliers. It compares the full key at the chosen slot so unknown
inputs still get the default. Groups without a suitable table use a
comparison tree. Keeping a call with `--keep-call` prevents the caller
from replacing that call.

The [mail indexer](../examples/mailidx) exercises the table path.
Its proof depends on the linked instructions and data. It does not
take the compiler's choice of mask, slot or multiplier on trust.

## Machine boundary

Views enter as a pointer and a count of naturally aligned elements in valid storage with fewer than 2^63 bytes. A mutable view grants exclusive access. Inputs to public functions must satisfy their type and separation rules. A public entry takes narrow integer arguments from the low 8, 16 or 32 bits of each argument word. It sign-extends signed values and zero-extends unsigned values before checking preconditions. A `bool` uses the low byte, which must be 0 or 1. Private calls pass values already in their declared domains. Signed scalar results are sign-extended to a word. A pair of words carries a fallible result. The program adapter maps nonzero status to process exit 1. I/O retries an interrupted transfer. The target is little-endian AArch64 with a 64-bit libc ABI. Use the host target or `--target aarch64-linux-gnu` and link an object on that system.

Preconditions are checked on entry by default. `--assume-inputs` permits the backend to rely on declared preconditions at external boundaries with no internal callers. It is unsuitable for an unchecked call. Internal guards remain. Typed postconditions store intended obligations, including entry snapshots and bounded quantifiers. None is fed to the optimizer as an assumption. The `page` command projects a small pure fragment with an explicit stack claim. A receiver must choose and understand the resulting proposition. An accepted proof speaks about the supplied machine bytes under that proposition. It does not certify the compiler, the source translation, library calls, the linker, unproved callers or the rest of an executable.

For a public function in a program, [check the linked symbol](../docs/programming.md#checking-a-linked-function) by name. The compiler proposes a declaration from the same typed terms it used to build the program. It writes a pair of cases with complementary tests as two implications. Each condition stays with the expression whose arithmetic or memory accesses depend on it. A selected external declaration keeps its original bytes.

For a narrow signed scalar input the generated declaration uses a `u32` parameter and casts it to the source type where it occurs. For example, an `i8` parameter `x` appears as `(x as i8)`. An `i64` parameter keeps its type. Review the proposed declaration and its input domain before accepting a machine proof.

## One declaration and a separate implementation

Use `--contract` with one or more ordered source files. In a named project use `--bind MODULE FUNCTION FILE` with `--select`. Each declaration supplies the name, parameters, return type and contract of one public function. Its body has the form `impl load16 { return data[i: le u16]; }`. Every supplied declaration must have exactly one implementation. Use `--import` for declarations implemented elsewhere. The current machine interface for this form takes `usize` arguments or slices of unsigned integers and returns a `usize`.

```sh
p=../target/release/pel-compiler
"$p" object --contract ../examples/packet/load16.peli --ranges --assume-inputs ../examples/packet/load16.pel -o load16.o
"$p" obligations --contract ../examples/packet/load16.peli ../examples/packet/load16.pel
```

For this build the caller must establish every precondition. Omit `--assume-inputs` to keep ordinary guards. An internal call keeps the callee's guards even with that option. The specified output and preservation conditions remain obligations. A declared frame may guide an alternative proposal. It cannot license a write by the implementation or establish a machine claim. The `page` command on a selected implementation returns the original declaration verbatim and accepts no stack override. A recipient can check an object against that declaration without access to the implementation.

## Products and lending

`programs/vector.pel` defines storage and a logical length in an ordinary generic product. The library chooses how to grow. The `Catalog` type in `programs/catalog.pel` owns two vectors. Its constructor returns ownership through a fallible call. The lookup returns named views without a copy. A caller can extend the catalog after the last use of those views. Run `sh tests/native.sh` to exercise both optimization levels and fault-injected storage.

A private callback can accept [a group of loans](../docs/programming.md#borrowing-several-values-in-a-callback). Each component has the same calling convention and access checks it would have as a separate parameter. An inline group can borrow named variables, fields and indexed elements. Pel evaluates the fields in source order and passes them in declaration order. A loan of a local variable ends at the call. The compiler follows the source of each returned view. Grouped parameters cannot cross the public ABI. A proof of a callee with individual parameters gives no guarantee about a caller that groups loans.

A record value can borrow an indexed element through a field of type `&T` or `&mut T`. A generic field instantiated with the same type works identically. Records can mix these loans with ordinary values and can be nested, moved or returned while their sources remain live. Editing an element requires a mutable binding. A record with an exclusive element loan cannot be copied. See [the pool](../lib/pool.pel) for a pair of disjoint edits.

For an integer or boolean input, `&mut T` passes the address of exactly one value of type `T`. An edit writes only the bytes of that value. A shared scalar captures its value at argument evaluation. An indexed mutable argument checks its bounds before the next argument is evaluated. An encoded byte field has no directly borrowable address. Scalar references stay inside Pel's private ABI. When `T` is an owned buffer, `&mut T` gives the callee the ability to resize it and `&T` gives a read-only slice.

Inputs and results have logical layouts. Each private input path becomes a scalar, a view, or an address for exclusive editing. Private products and loans use separate result slots. A successful return transfers all owners after evaluating the complete product. Earlier failures unwind partial construction. The caller never observes a partially constructed product.

A private function can return an element as `&T`, `&mut T` or the success value of a fallible result. An indexed element and a loan of that element have the same source. Direct calls, function values and static operations follow this rule. An argument passed by address for one call cannot by itself supply a returned element. The caller may pass the result on or update it in place before the loan ends. See [editing a value in place](../docs/programming.md#editing-a-value-in-place).

A private function can return a shared slice or element chosen from several inputs.

```pel
fn longer[T](a: &[T], b: &[T]) -> &[T] {
    if a.len() < b.len() { return b; }
    return a;
}
```

The caller must keep both inputs available for reading until the last use of the result. This applies even when the caller knows which input is longer. Passing two slices of the same buffer can still leave a disjoint range available for writes. The compiler tracks the possible inputs separately for each returned field and follows them through calls. For example, a choice between a record's name and an external default borrows both and leaves unrelated fields free. See [the example](tests/view_choices.pel).

A returned mutable slice or element must have a single argument source. A view into the callee's own storage cannot escape. The compiler rejects cyclic dependencies between returned loans. Machine contracts for borrowed results still require one declared source per slice. The compiler selects a private calling convention for each product. There is no public ABI for products.

## Arithmetic facts

Use `ranges` to inspect proposed eliminations and `--ranges` on a build to enable them. The graph stores the first point after all precondition checks. The analysis starts there. It uses immutable argument sizes, affine comparisons, branch outcomes and facts established along successful checked edges. After the entry checks, it carries order relations between immutable arguments through branches. For example, when a contract bounds both possible indices, a read at the selected index needs no further check. A `for` loop saves its upper bound on entry. At a join, comparisons between that snapshot, scalars, slice lengths and local buffer lengths must hold on every incoming edge. A successful slice constrains the endpoint. A successful resize establishes the new length. Assignment, movement and calls that can replace an owner discard any stale bounds on its storage. Indirect fields remain outside this analysis. For a slice the compiler can check the endpoint and the order of the bounds separately. It cannot use a postcondition as an assumption. Each elimination has a nonnegative linear combination of the available inequalities followed by an interval check on the residual expression. Unsupported arithmetic or an exhausted search keeps the check.

The same facts can change the computation. For a positive divisor `d`,
a dividend in `[k*d, (k+1)*d)` has quotient `k`. When a second quotient
is possible, a comparison with `d` after subtracting the base selects the
answer. The bound is over mathematical integers. Neither the calculation
of a bound nor the code for a comparison requires a machine word for
`(k+2)*d`.

The base can come from an earlier checked product. Given `r < d`, the
return value of `(q*d + r) / d` is `q` whenever the multiplication and
addition succeed. Their failure paths remain observable. A pair of
independently established upper bounds can also prove a product fits.
Facts from the success path of an operation do not license changing
the outcome of its own check. The [arithmetic benchmark](../core/benchmarks/arithmetic/)
compares checked and caller-guaranteed entry conditions.

When the compiler inlines a private helper, it can specialize that copy
to facts known at the call. Other copies and the shared entry keep their
own checks. In the opposite direction, a private helper can describe a
returned word or the length of a returned slice. A proposed bound must
follow from the code at every normal return before the caller uses it.
The compiler drops recursive dependencies and revisits affected callers
after an edit. See [slice views](../lib/slice.pel) and their use in the
[frame decoder](../examples/deframe/main.pel).

In an application, a loop can keep many live values across a single
remaining call. When partial inlining leaves only calls inside loops,
the compiler can try expanding them together. It compares the two
layouts after register allocation. The extra expansion needs a
smaller stack frame and may at most double the caller's code size in
this comparison. A request to keep a call always takes precedence.

### Preserving behavior

An optimization must preserve the [written implementation](../docs/programming.md#what-a-contract-permits)
on every input the caller is allowed to supply. This includes the chosen
result when the contract admits several, observable memory and I/O effects,
and failures in their original order. A new allocation can fail. A lookup
that returns a later equal key can change the result. Either change needs
a justification beyond satisfaction of a weak postcondition.

A top-level `requires forall i in lo..hi: test` checks the predicate for
each index from `lo` to `hi` excluded. An empty range passes. The bounds
and the body of the test retain their arithmetic and access checks.
An established order on a shared slice can turn a first-match scan into
an interval search. A prior validation may also discharge a helper’s
entry check if every path to the call establishes the required relation
on the same data. Writes through a separate exclusive loan preserve that
fact. An unproved postcondition supplies no such guarantee.

The [line index](../examples/location/) exercises this across a batch
of requests. For a stream of immutable keys, the compiler can overlap
independent lookups and save their positions in private stack storage.
Only in-bounds reads with no observable effects may run ahead. Checks
on the requests and writes to the result stream keep their source order.
The [record reader](../examples/records/) uses a different schedule.
One vector comparison can identify many delimiters. The program still
processes them in increasing byte order.

### Searching for scalar expressions

With `--ranges`, the compiler can search for a cheaper implementation of
a small pure function returning a word. Program builds enable this pass.
It follows paths through the typed graph. Equalities on those paths
suggest ways to express the same value with fewer operations. For
example, a check of `free == size - used` lets the compiler consider
returning `free` in place of a second subtraction. It also looks for
simpler comparisons by cancelling common terms and scale factors.
Postconditions can suggest additional expressions and comparisons.
Each must be justified by the computation and its checked conditions.

The pass must account for every path, including arithmetic checks.
It keeps the entry guards, rules out failures in the replaced code and
establishes equality with the original return on each path. A candidate
must take fewer bytes after register allocation and encoding. Its longest
return path must fit within the shortest original one. If search runs
out of work budget or a candidate cannot be emitted, the compiler can
still emit the original body. Use `object --ranges --without-search` to
compare both versions with the other range optimizations enabled.

The separate `proposal` command can suggest a body for a contract.
It produces text for review. It never supplies a missing implementation
during a build.

A private helper can also use equal slice lengths common to all its
call sites. For example, a caller may allocate scratch space with one
element per input item. Reusing the input length is subject to a size
and stack check. At a fresh allocation, every index in a nonempty
zeroed table initially points into the table. This bound can survive a
loop if each store preserves it. An unaccounted write, call or partial
store discards the assumption. The analysis excludes retained calls and
public entries.

The analysis tracks empty buffer descriptors. A private function can use this fact when all possible call sites supply an empty owner or a loan of one. A change of a caller can invalidate an assumption in a callee even when its source is unchanged. The resident generator includes those assumptions in code identity.

These compiler analyses carry no authority in the verifier. Independent
replay checks the submitted machine instructions against the selected
declaration. If the declaration allows several results, a proof of that
declaration alone cannot tell which one the author chose.

In an application you can name a concrete generic helper by its
defining module, source name and type arguments, for example
`'slice.equal[u8]'`. The compiler gets the argument types from
specialization. A selector cannot instantiate new code or select a
different module through an import alias. The local object symbol
includes the resolved function name and argument widths. Use the
reported symbol when reviewing a declaration. Each recipient still
checks the actual instructions at that symbol in the supplied object
and executable.

`pel check DIR NAME --exact-result` asks the front end for a stronger
declaration. It walks the typed graph before optimization, including
arithmetic checks on the path to each return. It retains all existing
postconditions. The output uses the ordinary component interface, so
a recipient can inspect or supply the expected equations and replay
the linked proof without running the search. This translation handles
bounded scalar computations, checked reads from immutable integer
slice parameters, a single counted first-match search or a slice range
update. Where supported, signed arithmetic and conversions retain
their checks. For example, a checked return from `i64` to `(i16, error)`
has a failure case with status 34. A cast `as i16` takes the low bits
directly. A packed read keeps its offset, width and byte order. For
a signed field such as `x[0: be i32]` the inferred expression is
`(x[0: be u32] as i32)`.
The receiver checks the submitted declaration. An older declaration
that expands a field into arithmetic on individual bytes can have
a different policy even when both expressions give the same value.
Review any change before accepting a new policy.

For a pure Boolean test on unsigned integers or records, the compiler
uses the argument layout of the selected entry. Fields passed separately
become scalar arguments. For indirect records, it emits fixed read-only
spans and selects fields at their layout offsets. Nested names, padding
and little-endian widths come from the same layout used to lower calls.
The result equation follows short-circuit evaluation and branches in
the typed body. A guarded helper calculation needs its input bounds on
the path that calls it. The recipient still chooses the declaration
and checks only this entry under its stated assumptions. Mutable and
opaque records, arbitrary calls and loops remain outside this projection.

For loop-free fallible functions the projection distinguishes an
explicit or forwarded pair, a propagated error and a trap. A pair
can carry a partial result. Propagation fills the first word with zero
and the second with the error code. The single return word of an
`error` function is the status. Each checked operation splits off
its first error before the next operation runs. A successful bounds
check can cover a later read from the same slice, at the same base
and within the checked window. The projection also uses integer
widths and the slice length limit to avoid redundant carry cases.
Every possible trap still needs a proof.

The walk follows direct calls to read-only, loop-free helpers. Each
return continues in the caller with the actual arguments, path
conditions and return words. Each callee precondition becomes a goal
on the path to its call. A callee postcondition cannot replace its body.
The walk is bounded to eight nested calls, 128 block or continuation
visits and 32 return paths per invocation. Exceeding a limit leaves
exact inference unavailable.

With search enabled, the same walk can discharge a bounds or carry
check when every path reaching the operation establishes its success.
An inlined helper can use facts specific to that call site. A second
call and the exported body each need their own justification. No
optimization depends on a user postcondition or a successful proof
request. If the walk fails, the compiler discards all its suggestions
for that function. Use `--without-search` to compare the two builds.

For a search it follows one symbolic iteration of the original loop and
checks the cursor update, both returns and the conditions needed to
evaluate the test. The declaration states the bounds, the predicate at a
hit and its negation over the preceding range. The pass runs independently
of the optimizer’s choice of search algorithm.

For a range update, each iteration writes one integer at its own
index. A read of that cell before the write uses its entry value.
The compiler checks the order of the bounds, the extent of each
access and the exit from the loop. The declaration relates the
updated cells to the inputs and preserves both untouched regions.
A `usize` result gives the upper bound. An `error` result gives
the status at the exit, independently of the bounds. A condition on
entry never discharges a condition on exit, even when the two look
identical. See the
[programming guide](../docs/programming.md#checking-the-result-of-the-body)
for the supported inputs and limits.

## Cleanup

The control graph records one link per owning place. Each link releases the current slot and continues to the previous link. Structured returns and propagated failures refer to the current head. The cleanup order must agree where control rejoins. An owner may be consumed on only some paths. After the join, reading, borrowing, moving or explicitly dropping it requires ownership on every incoming path. The same rule applies on every iteration of a loop. It checks push and pop order as well as the exact head leaving a function. A move, explicit drop or transfer to a result leaves an empty slot behind. Local scopes ending at break, continue or normal fallthrough release their suffix before control continues.

At each exit the checker records the owners that may remain in that scope. Slots consumed on only some paths have distinct storage. Clearing a transferred descriptor makes later implicit cleanup a no-op on those paths. Contiguous spans describe a run of such obligations. The backend selects physical slots separately. Adjacent descriptors with compatible release actions may use one reverse loop. Multiple exits can share that loop with different initialized lengths. A scoped finalizer remains a separate action. For recursive types, see [iterative destruction](destruction.md). Run `sh tests/destruction.sh` for release order, deep structures and allocation failures.

## Memory access

Integer elements and record fields occupy 1, 2, 4 or 8 bytes with natural alignment. Signed reads extend the stored sign bit. A write checks that the value fits the destination type.

A byte slice also admits a signed or unsigned integer field with a byte offset and explicit byte order. Read `src[i: be u32]` to decode four bytes in big-endian order. Use `dst[j: le u32] = v` for the reverse operation in little-endian order. A generic body can write `dst[j: le T]` for any integer type `T`. Signed reads interpret the sign bit after assembling the bytes in the specified order. A `take` reads the old field and zeros exactly those bytes. No wider alignment is required. Each access needs all its bytes in the current slice and each write needs exclusive access to all of them. No atomicity is implied. On assignment, evaluate the destination view, convert the byte offset to `usize`, evaluate and convert the value, then check the byte range before writing. No write is issued if these checks fail. Earlier expression effects stand.

Use the same form in a contract. When exporting a source contract, the compiler expands a field into byte indices, shifts and bitwise union, followed by a cast for a signed field. An inferred exact result can keep the packed read. A separately selected machine contract must still be proved on the final bytes. See `programs/bytes.pel` for ordering unaligned binary keys of arbitrary length.

### Little-endian views

`le_view[T](bytes)?` borrows a byte slice as a shared `&[T]` on the little-endian AArch64 targets. Choose any signed or unsigned integer type. For an element of width `w`, the view has `bytes.len() / w` elements. Reading element `i` gives the same value as `bytes[w * i: le T]`. Creating the view needs no allocation or data access.

A nonempty slice needs both a start address and a byte count divisible by `w`. Either mismatch returns status 22. An empty slice always succeeds and uses a null pointer with count zero at call boundaries. Ordinary checks on the argument run first. For example, an invalid subrange fails with status 34 before the layout check.

Pel aligns the start of byte literals, local arrays and standard heap buffers to at least eight bytes. A subrange changes the start by its byte offset. For bytes supplied by a caller or the operating system, including process arguments, the actual address determines alignment. Use individual byte fields for a format that permits arbitrary offsets.

The view keeps the source loan. It can pass through a function or a record, and it cannot outlive its storage. Overlapping writes and changes to the owner must wait until the last use. A view of a local array cannot escape its function. Machine page export currently rejects functions using `le_view` and their callers.

## Alternative implementations

`proposal --policy client.peli` accepts one pure declaration with one writable slice, a declared prefix, an equality giving a stable return extent and a pointwise array equality. It emits an ordinary source proposal for the native producer. On a source file use `proposal --entry name implementation.pel`. The source form requires explicit suffix preservation. Neither mode performs substitution into the input program. A source body that violates the specification still produces its ordinary unchecked or checked machine code when compiled. A proposal gives no evidence that the original function implements its specification.

The candidate writer generates the iteration order and invariant from typed terms, without depending on the original loop form. It does not establish totality, bounds, arithmetic safety or ABI compatibility. The recipient controls the page and the exact image. Only independent machine replay may accept a proposal for that page. Refuse other shapes here and leave the ordinary language available.

## AArch64 code generation

The compiler keeps the typed graph available for range analysis and ownership checks. It then lowers functions to a machine graph with explicit branches for failures. It promotes private storage to registers when no address escapes, inlines small private callees within an object, and uses static single assignment to track values at joins. A value live across a call needs a preserved register or a stack slot. The encoder resolves local branches and emits relocations for calls and static data.

The backend can replace short branches that yield one value with a conditional select. It follows copies to a shared destination or a return. It can calculate both alternatives using register arithmetic when neither path needs a load, store, call or trap. A subtraction can set the flags for the following select. Reversing the operands of a word subtraction negates the difference modulo 2⁶⁴, so one subtraction can supply both alternatives. Signed negation here is a machine operation on bit patterns. Checked source expressions retain their overflow and bounds checks.

With `--ranges`, a counted loop that copies or fills consecutive integers can process 32 bytes per iteration. Before the first wide access, the generated code checks that the full span fits and that no write can change an upcoming read in the same group. Otherwise it enters the original loop, preserving the order of writes and failures. The original loop also handles the tail.

With search enabled, the backend can reuse a value read from a slice or record, or the low bytes written by a store. It matches the address and width along a single path. A call or control-flow join clears the saved values. A write invalidates every entry that might overlap it. Bounds and conversion checks stay in place, and signed reads still extend from the stored width. The encoder selects this change only if it emits fewer memory instructions without increasing the function size or stack frame. Use `--without-search` to compare the ordinary build.

The native search also tracks signed and unsigned ranges of scalar registers. For example, loading a `u32` guarantees that the result fits in another `u32`. A successful index check can justify a later access with the same index and length. At a join the bound must hold on every incoming path, including loop backedges. Assigning a new index or length discards the old comparison. If the analysis runs out of work budget, the backend keeps the earlier code. It selects a shorter body only when the stack frame and number of memory instructions do not grow.

These choices do not discharge a machine-code obligation. A proof for one object applies to its exact instructions. Recheck the selected function after changing optimization or linking.

## Record elements

Boolean fields and slice elements use one byte with alignment one. A memory read interprets zero as false and any nonzero byte as true. A write stores zero or one. This applies to typed field updates, whole-record copies and mutable loans. A boolean has its own type in generic instances. A byte field with an explicit byte order must use an integer. The component interface currently excludes boolean slices.

An element type can name a concrete record containing integers, booleans and nested plain records. Field order is declaration order. The offset of each field is aligned to its own alignment. The alignment of a record is the maximum of these alignments. The stride includes tail padding, including that of each nested record. A public slice uses aligned storage with a count in whole elements. The caller supplies valid memory of that size, disjoint from any other argument if writable. Integer widths are 1, 2, 4 and 8 bytes. Newly allocated and grown storage is zeroed. A typed read or update observes only the declared fields. Padding remains outside the value and writes preserve its original bytes.

An indexed assignment captures the destination view and index exactly once in that order. Evaluate and convert the right side before the bounds check on the destination. Materialize all source fields before the first store. A mutation that would relocate an active view is rejected. For a fallible operation, earlier successful statements are still visible on later failure. The compiler emits a single checked address per accessed element, with field operations using displacements from that address. An invalid index reaches the error exit without dereferencing a pointer. Plain elements can be passed by value or through shared arguments. A mutable record parameter currently needs a named editable place.

A function type argument can be a shared or exclusive loan of a record or scalar, or a reference to an editable buffer. For example, `apply[&mut Page, fn flush](page)` specializes the parameter `T` in `apply` and the input `T` of its operation to `&mut Page`. The generated calls use the usual loan, origin and effect rules. These arguments require a place. A generic record cannot store them and a function cannot return them. Use slices for stored and returned views.

The compiler discovers generic instances from actual calls, including transitively and recursively. Non-generic function declarations are still checked even when private. A generic body that has no uses is parsed but does not undergo instance checks. A family may depend on several concrete or parameterized types and on operations. Interior references and cyclic value layouts are outside this storage model. The machine receiver has no record representation on the new path yet. This is execution coverage only.

`programs/vector.pel`, `programs/stable.pel` and `programs/sort.pel` form a line sorter. Select either `sort_all` or `sort_unique` as the entry point. Both read arbitrary bytes from a pipe, store payload and line descriptors in separate vectors, sort with a stable bottom-up merge and batch output. The two modes share the complete program. The public `sort_spans` also supports internal differential testing. Its caller must supply spans within the referenced input. The client does not yet have a machine receipt.

## Separately implemented functions

Add one `--import interface.peli` per external symbol. The declared function must be pure, take `usize` arguments or slices of unsigned integers and return a `usize`. At most one slice is exclusive and it needs an explicit writable prefix. Views lower to a pointer and an element count. The caller must supply the correct ABI, live storage and separation. Requirements run at the wrapper even under `--assume-inputs`. The wrapper traps on failure. A frame or postcondition is a claim to check separately and never enables the optimizer to assume a result.

```sh
p=../target/release/pel-compiler
"$p" obligations --import tests/xor.peli tests/xor.pel
"$p" object --import tests/xor.peli tests/xor.pel -o combine.o
cc -O2 tests/xor.c combine.o -o test
./test
```

The example supplies a C test double. Link a separate implementation in its place by defining `PEL_LINKED` and adding the object. The inventory reports open graph bodies, imported bindings and direct calls in all generated instances. It records source lines in the concatenated module, block and step, argument access, element widths and the exact imported declaration after its byte count. It describes the input to code generation. A receiver must select the expected policy and bind independently replayed proofs to actual machine bytes. A verified callee alone cannot settle a caller's obligations, the import binding, resource effects or the program as a whole.

## Owned elements

`programs/sequence.pel` and `programs/groups.pel` use the vector library for rows that each own a second vector. A caller can edit the fields of a single checked element in place and lend its contents to helpers. A projection keeps its enclosing storage alive, including while later arguments are evaluated. Two different fields at the same evaluated element have distinct places. Index expressions that might alias remain conservative.

`take(place)` returns the previous value of a mutable binding, field or indexed element and resets it to its zero value. Through an exclusive loan it resets the caller's storage. A buffer becomes empty and owns no allocation. A record follows the same zero-state rules as an element in a new buffer. Taking an owner requires allocation authority for cleanup. The original place remains available immediately. A live loan into the value, a borrowed view or a scoped resource prevents the transfer. `rows[i] = move(item)` releases previous contents, installs the new value and consumes the source owners. A whole row with an owner has no implicit copy. The library implements exchange and unordered removal in terms of these operations. The compiler has no operation specific to either algorithm.

A buffer can hold integers, booleans, records or other buffers. For example, `allocate[Buffer[u8]](n)?` creates `n` empty buffers. Owning elements stay private. A public slice cannot bring borrowed storage that purports to contain live owned allocations. Other options such as a view into a neighboring field, a nonzero default or a user destructor are outside the current model. A user-defined invariant must separately account for the default state. Types that refer to themselves through a buffer have a finite descriptor layout.

On a shrinking resize, owned elements are destroyed from the end and their buffers in reverse field order. A nonempty parent may retain its physical storage. Emptying it releases the allocation. Later regrowth zeros the newly visible range. Expanding a buffer transfers existing descriptors without moving their payloads. Failure to acquire a larger parent leaves the previous ownership tree intact. Stored owners use a [bounded-stack traversal](destruction.md) through recursive fields. Its call depth depends on the static ownership graph. The machine claims for this storage, its users, the nested release code and the allocator remain open.

For a complete `fn main` program, optional search can separate the owning descriptors of private sealed rows from their scalar fields inside the same allocation. A scan can then read adjacent scores without crossing each row's buffers. The two parts have power-of-two strides, and the scalar part takes at most half the row. Direct subviews of the row array, contiguous record arguments and exposure through a public or foreign interface keep the ordinary layout. The allocation size and count stay the same. Growth and nonempty shrink can move scalar data, so this choice can cost more when resizing often or reading both parts together. Use `bin/pel build --without-search` to compare ordinary storage and code generation. This choice has no machine proof.

## Disjoint views

A function can return two writable regions of a single allocation. For example, `cut[T]` in `programs/parts.pel` returns `values[..at]` and `values[at..]` together. Both regions borrow the owner until their last use. Either region may be passed to another function or subdivided. A live view prevents moving the owner or changing the allocation, even if that view is empty.

The checker compares paths from the root, including fields, checked half-open ranges and indexed elements. It recognizes a common boundary expressed by a literal or a stable value relative to the same view. Distinct projections of one call result may be used independently when one of them is exclusive. The callee must establish their separation at every successful return. Two separate calls do not provide that guarantee. An unresolved overlap is an error when either access is exclusive.

The recursive sort in `programs/arrange.pel` divides its input and scratch storage at each level. The directory encoder in `programs/directory.pel` reads a byte prefix while it writes a header and the record offsets in adjacent regions. The source checks do not certify the generated code.

## Type arguments

Type formation precedes physical layout. An application such as `Vector[Pair[u8,u32]]` gets one concrete nominal instance. Repeated uses share it, including `usize` and `u64` on the current target. The collector starts at concrete declarations and follows referenced applications. Templates without a concrete use are parsed and checked for declaration errors. The bodies are checked at their concrete uses. An explicit concrete function supplies the public ABI.

A generic call can omit its type arguments when the input expressions determine them. The caller's type variables stay distinct even when a particular use would happen to assign them the same width. The compiler checks the selected operation signatures and the inferred type arguments together. A direct integer literal can take its type from another argument or a selected operation regardless of argument order. If only integer literals constrain a type parameter, it defaults to `i64` when any has a minus sign and to `usize` otherwise. Named constants keep their declared type.

An input such as `&mut Vector[T]`, `&[T]` or `&mut T` fixes the type of the elements already in storage. If that type is an integer, an argument passed by value as `T` uses the same checked conversion as an explicit call. For example, `append(bytes, n + 1)` on a `Vector[u8]` behaves like `append[u8](bytes, n + 1)`. The expression keeps its original arithmetic width. A conversion outside the range of `u8` fails with status 34 before `append` runs. The rule also applies when the value comes first.

Two storage inputs must agree on `T`. If only by-value operands determine `T`, conflicting typed arguments are rejected. Give explicit types for an ambiguous call or a constructor whose element type has no input. An explicit parameterized operation can still be passed with `fn` inside the brackets.

A type parameter can reach a parameter of another definition unchanged or under one or more type constructors. A cycle containing a growing edge would generate infinitely many concrete applications. The collector rejects such a cycle before expanding the family. Permutations, arguments fixed to closed types and recursion at a fixed element type remain possible. Directly recursive value layouts are a separate error. The parser and emitter retain finite input and symbol size budgets.

`tests/families.pel` constructs rows of typed pairs with two independent parameters, grows nested vectors and borrows a row at a time. The generic operations have no special code in the emitter.

## Function values

Write `fn name` to make a value from a concrete Pel function. It can be passed,
returned or stored in a record. Call the value with the usual parentheses.
The definition may appear later in the file or come from another module.

```pel
fn first(x: usize, y: usize) -> usize { return x; }
fn last(x: usize, y: usize) -> usize { return y; }

fn pick(replace: bool) -> fn(usize, usize) -> usize {
    if replace { return fn last; }
    return fn first;
}

fn merge[T](combine: fn(T, T) -> T, a: T, b: T) -> T {
    return combine(a, b);
}
```

`merge(pick(replace), 10, 20)` returns 20 when `replace` is true and 10 otherwise.
Use a [compile-time operation](#function-parameters-at-compile-time) when the
selection is fixed at the call site.

For a generic function, give every type argument when creating the value.
For example, `fn before[i32]` and `fn before[u32]` select two instances
of `before[T]`. The compiler does not infer a missing argument from the
destination or from a later call. An enclosing type parameter or local
brand can supply the argument. In the [index example](tests/instantiated_values.pel),
`factory[S]` passes `fn hash[S]` and `fn same[S]` to `index`. Its callbacks
accept only peers of that brand. A direct call and a function value with
the same type arguments use the same specialized body.

The parameter types include any loans introduced by specialization.
For instance, `fn inspect[&Counter]` in the example has type
`fn(&Counter) -> usize`. The loan begins when the caller passes a counter.
Storing the callback does not borrow a counter.

The type includes parameter order, access modes, result, error channel and
effects. A callback of type `fn(&mut Counter)` takes a mutable loan and returns no value.
A callback of type `fn(&mut Counter) -> error with io` can update
the counter and perform I/O. Invoking it requires `with io`. A caller that
returns an effectful function can be pure. Write
`-> (fn(usize) -> usize) with io` when the caller performs I/O and the
returned function is pure. Assignment requires the same signature and
effects. Calls enforce the usual rules for `move`, exclusive access, returned
loans and `?`. All possible targets must agree on the source of a returned
loan. Pass any context explicitly. A function value captures no local state.

Reading a callback from a borrowed record or a matched table entry copies
the selected function. Replacing the original field requires editable access
and leaves the copy unchanged.

Inside a seal, `fn name` can refer to a concrete `private fn` in that same
block. Passing or returning the value lets the recipient invoke it. The
name stays private, even in another block of the same module.

The value occupies one word. The compiler assigns each possible target of
a concrete signature a private index and lowers selection to branches and
direct calls. Each signature invoked this way needs a matching `fn name`
target in the selected code, even for a call in an unused helper. An index
has no stable meaning between builds. A function value
has no zero initializer and cannot be created by a cast, imported through the
C ABI or exported as a code pointer. To store optional callbacks in an
allocated table, use a [zero-initializable enum](tests/function_values.pel)
whose first case is empty. A function value cannot name an entry point,
external function, scope guard or generative function. A target may have
type parameters only. If it needs a compile-time operation, write a
wrapper that supplies the operation.

A proof about a target covers its stated inputs and bytes. Proving the
caller also requires checking target selection and the arguments at the call.

## Function parameters at compile time

A generic function may ask for an operation after its type parameters. Give its inputs, result and maximum effects. Supply a concrete function by name at a call. The same operation can pass through other generic functions or recursive calls.

```pel
fn twice[T, step: fn(T) -> T](x: T) -> T {
    return step(step(x));
}

fn halve(x: usize) -> usize {
    return x / 2;
}

pub fn quarter(x: usize) -> usize {
    return twice[usize, fn halve](x);
}
```

An operation can take operations of its own. For example,
`twice[usize, fn twice[usize, fn halve]](x)` applies `halve` four times.
Inside a generic function, `twice[T, fn twice[T, fn step]](x)` forwards
the caller's `step`. Each name is resolved where it is written. The compiler
can infer omitted types from the inputs and the nested signatures. A recursive
call can pass an operation unchanged. Repeatedly wrapping that operation on
a recursive path would require infinitely many specializations and is rejected.
See [the composition example](tests/composition.pel).

A function can name a static operation in its `with` clause.

```pel
fn apply[T, each: fn(&mut T) -> error with io](state: &mut T) -> error with each {
    return each(state);
}
```

Here `with io` sets the maximum effect allowed for `each`. The outer
`with each` gives `apply` the declared effect of the selected function.
For a pure callback, `apply` can update `state` without allocation or I/O.
For an allocating callback, the caller needs at least `with alloc`.
This rule follows forwarded and nested operations, even if a particular
execution skips the callback.

Combine effects with `+`. The strongest one applies. Write
`with alloc + each` when the body also allocates, or `with a + b`
when it calls two selected operations. The compiler checks every
specialized body, including recursive calls and finalizers, against
the resulting effect. Operation bounds and runtime function types
still require fixed effects. The names `alloc` and `io` are reserved
for effects in a list of operation parameters.
See [the collection visitors](tests/visit_effects.pel).

Each distinct list of concrete types and functions selects one implementation. The signatures must match at the selected types, including access modes, nominal identity and failure channels. The operation may use fewer effects. These requirements also apply to an operation that the body never calls. Ownership checks and the origin of each returned loan follow the selected function. An operation may be private if its author explicitly passes it from its defining scope.

The implementation specializes calls before generating a graph. There is no new runtime parameter or indirect call. The selected operation can have a contract. Its implementation, its callers and its use inside a generic function still have their own obligations. The compiler does not infer properties such as transitivity for a comparator.

See `programs/stable.pel` and `programs/reorder.pel` for a stable sort parameterized by an element, an independent context element and a comparison function. The algorithm copies elements into caller-supplied scratch space. Use it with copyable elements.

## Naming a function signature

Give a repeated callback signature a name at module scope.

```pel
type Write[D] = fn(&mut D, &[u8]) -> (usize, error) with io;

fn encode[D, writer: Write[D]](
    sink: &mut D, data: &[u8]
) -> (usize, error) with writer {
    return writer(sink, data);
}

fn send[D](
    writer: Write[D], sink: &mut D, data: &[u8]
) -> (usize, error) with io {
    return writer(sink, data);
}
```

In `encode`, the caller selects a static operation. Its effects may be
lower than the `with io` bound. The clause `with writer` passes the
selected effect on to the caller. In `send`, the caller passes a function
value. Its signature must match exactly, including `with io`.

The name expands to the same function type wherever it appears. It adds
no wrapper or runtime argument. Follow the naming rules for records and
supply each type argument explicitly. A definition can name another signature, as in
`type FileWriter = Write[File];`. Cycles are rejected. Import a signature
like a record, for example `use stream: Write as SinkWrite;`. Names in
the definition resolve in its original module. Only function signatures
can be named this way. See the [callback example](tests/named_signatures.pel).

## Value transfer and evaluation

A private function with allocation authority can accept owned storage by value. Use `move(x)` for a named owner. A new value from a constructor, an evaluated call or `take` can be passed directly. For a copyable numeric input `move` simply supplies the value. One generic append now handles both plain and owning elements.

A named, owned record copies when all its leaf fields are scalar and no part is affine. In a value context, a shared or exclusive borrow can supply an independent copy of a plain record, including a nested field. Every record in this copy must be open or a sealed `zero struct`, with only scalar leaves and no affine parts. The copy retains all type arguments, including local identities. A sealed field remains private. Each field is read when the argument is evaluated. Parameters of type `&T` and `&mut T` still borrow the original place. A borrow never permits `move`.

Assignment to a mutable record, an editable record parameter or an owned buffer evaluates the right side before installing the new fields. The destination must still be live. A successful replacement releases the previous buffers and transfers new ownership. A failed right side unwinds any temporary owners and skips the installation. Previous side effects remain observable. Whole-record replacement excludes affine records and embedded views.

Evaluate the arguments in source order. During evaluation each consumed owner belongs to a temporary of the caller. If a later argument fails, ordinary unwinding releases it. At entry the callee adopts the arguments in order. It releases them in reverse order on every ordinary or propagated exit unless they were transferred further. A callee may return ownership. It may return a loan from a borrowed parameter, subject to provenance and separation checks. It cannot return a loan from an input that it must release.

An expression can project fields of an aggregate result and pass returned slices directly to the next call. A temporary used to initialize a binding can stay live until that scope exits, allowing a bound loan from fresh storage. Conditions and discarded statement temporaries release their storage before a control transfer or the next statement. Tests exercise short-circuiting, repeated evaluation, argument failure, nested combinations of owners, attempted reuse and escaping loans. The inventory and native tests do not establish a machine proof for this path.

## Consuming a value

An `affine struct` can be consumed at most once. Use it for a value such as a reservation that has a meaningful identity even if its representation consists only of integers.

```pel
seal {
    affine struct Ticket { at: usize }

    fn issue(at: usize) -> Ticket {
        return Ticket { at: at };
    }

    fn position(t: &Ticket) -> usize {
        return t.at;
    }

    fn redeem(t: Ticket) -> usize {
        return t.at;
    }
}

pub fn apply(at: usize) -> usize {
    let t = issue(at);
    let n = position(t);
    return redeem(move(t)) - n;
}
```

Pass a named value with `move` when a function takes it by value. A later use must be valid along every path, including repeated loop iterations and paths that recover from failure. Moving one field leaves independent siblings available. It prevents a use of the enclosing value as a whole. Borrowing an affine value protects its identity through the last use of the loan, including evaluation of later arguments.

Consumption composes through generic products and alternatives. To store tickets in a buffer, give the element an empty state such as `zero enum Cell[T] { vacant, ready(T) }`. Borrow a stored value for observation. Use `take(cells[i])` to obtain the value and leave the empty state behind. An affine record has no implicit zero constructor.

The rule consumes no bytes, generates no destructor and needs no allocation permission. It permits discarding a value. Use `using` when cleanup is mandatory. Put construction behind a seal if callers must obtain tickets through a library. The library defines when two tickets can denote the same resource. A source-level ownership check grants no machine receipt.

## Scoped parallel calls

`parallel(first(...), second(...))` needs allocation or I/O authority.
The compiler specializes the two calls, then checks both sets of
arguments as one call. A pair that can perform I/O requires `with io`.
Each worker returns `error` and accepts numbers, booleans and loans.
Groups formed at the call site pass each loan directly. A record
passed as one stored value cannot contain borrowed slices. Both workers can borrow the same read-only input,
including a record that owns buffers.
Writes need disjoint storage. The checker follows subranges whose
offsets it can express relative to the same slice. Separate leaf
fields in one array of records remain disjoint even with dynamic indices.

Arguments are evaluated once in source order before either worker
starts. The operation returns the first nonzero status in source order
after both workers finish. See the [example](../docs/programming.md#running-two-workers).

The calling frame holds the first worker's argument words and status.
The thread entry loads these words and makes an ordinary call, including
any stack arguments. Successful thread creation publishes the arguments.
Successful join makes the status and worker updates available before
any loan ends. Failure to join stops the process, since returning could
leave a worker using storage after its lifetime.

If either worker declares `with io`, all three ABIs require a second
thread. On creation failure the call returns the OS error before either
worker starts. The arguments have already been evaluated. Workers may
communicate, so running them one at a time could block indefinitely.
For a pair without I/O, the field ABI runs both calls sequentially and
the other ABIs use that path if thread creation fails.

Scheduling, allocation outcomes and completion time can vary. The
operation provides no shared mutable state, cancellation or detached
execution. Running a worker takes another stack and nesting pairs can
start more threads. The behavior of the thread library, the allocator
and interactions between threads remain outside the sequential machine
model. The compiler lists worker pairs with their unresolved obligations.

## Private calls

`--abi fields` expands records into individual leaves. `--abi indirect` stores each record in the layout used for its elements in a contiguous buffer. A private parameter or result occupies a single address at a call boundary. `--abi mixed` keeps that representation for exclusive parameters and for other records whose layout takes more than sixteen bytes. It passes the remaining records as individual leaves. Layout, propagation and cleanup are decided before this choice. The external entry points only accept scalar and slice parameters and have the same ABI across all three.

Arguments are evaluated from left to right. A shared record captures the values of its fields, including slice descriptors. A loan of a slice continues to govern the memory it designates. A temporary argument or indexed read holds that loan while later arguments or the index are evaluated. An overlapping write in that interval is rejected, just as it would be for a named view. The implementation may use a stable address directly if the later arguments and callee preserve that observation. Otherwise it takes a copy from the captured values. The address of an exclusive record points into its original storage, including when that storage is an element at a checked index. A change that precedes an error therefore remains visible. A by-value argument occupies private storage. Transferring ownership clears the caller's copy and delegates cleanup to the callee.

After a move, the destination can reuse the old slot or a complete frame in the same field order. Fresh results can use private caller storage during construction if no consumer can observe incomplete values. On failure outstanding owners are released and the caller cannot use a partially constructed result.

Run `PEL_ABI=mixed sh tests/native.sh` and repeat for the other two conventions. These executions test observations, including errors. The receiver must still inspect each particular machine image.

## Editing a project

The `workspace` library keeps versioned source documents. It resolves the requested entry and its dependencies, including constants, record definitions and generic functions. A module has a simple identifier. `use data as db;` introduces the qualifier `db`, so `db::Table` and `db::read_entry` resolve in `data`. Only definitions in that module are visible through the qualifier. The module's own imports and private helpers stay local.

`use data;` also brings names into scope directly. `use data: read_entry, Table;` imports two specific declarations. `use data: Table as Index, make as create;` gives them local names. The `pub` marker controls the machine interface. An imported call keeps its target even if a local function value has the same name as the original function. Private machine symbols and record names can differ in the selected text to keep distinct definitions apart. An ambiguous reference and two simultaneous exports of one machine name are errors.

For applications, the [entry file and its optional `pel.paths`](../docs/programming.md#files-and-names) determine which directories can supply local modules. A project snapshot includes the file contents and the presence or absence of each possible source for the selected target. Creating a second definition of an imported module invalidates the previous selection. A watch request with ambiguous inputs leaves the last successful output intact.

Changes name an exact base revision. Byte offsets are zero-based. Replacing part of one declaration normally reindexes just that declaration. A structural change can reindex the file. A syntactically incomplete edit still publishes a new source version. A request holds an immutable copy of the selection. Call `current` before applying a result. The analyzer retains a bounded number of selections with their semantic results and reuses them by exact declarations and resolved dependencies. It does not infer a machine proof.

`pel-compiler serve` reads one ASCII command per line on standard input. A command with a body is followed by exactly the given number of UTF-8 bytes. Revisions start at zero.

```text
set BASE MODULE LENGTH
policy BASE MODULE LENGTH
bind BASE MODULE FUNCTION LENGTH
unbind BASE MODULE FUNCTION
edit BASE MODULE START END LENGTH
delete BASE MODULE
select BASE MODULE FUNCTION
check BASE MODULE FUNCTION
analyze BASE MODULE FUNCTION
origins TICKET
bindings TICKET
confirm TICKET
quit
```

An update returns `updated VERSION CHANGED DECLARATIONS BYTES`. The final two counts measure the reindexed input. A successful request returns `ready VERSION TICKET STATUS DECLARATIONS LENGTH` and the source for the selected definitions. The status is `selected`, `checked` or `reused`. Only the last two include semantic checking. The origin table labels each declaration as `constant`, `record` or `function` and reports the module, original byte offset, offsets in the selected source, interface boundary and dependencies. The interface of a constant includes its initializer. `confirm` consumes the outstanding ticket and replies `current` only for the latest query at the same version. A competing query or actual edit makes the ticket stale. A refusal returns `error VERSION STAGE LENGTH` and the diagnostic. A transport or framing failure ends the session. Restart with complete input snapshots.

Use `policy` to install a module containing a single external declaration. A selected dependency on that module includes its wrapper and open binding. For an `impl` body use `bind` to set or replace the complete declaration for its defining module and original function name. The declaration supplies the parameters in scope in that body. Every selected `impl`, including every member of a selected seal, needs its own declaration. A binding on a selected ordinary definition or external module is an error.

Bindings persist independently of source documents. A project can hold declarations for multiple selections. `delete` removes the source document and `unbind` removes a declaration. To rename a public operation, update the body, the binding key, the declaration name and its callers. Any changed input advances the revision, including an incomplete declaration. Selection and checking diagnose errors in the requested closure.

On a current selection ticket `bindings` returns `bindings VERSION DECLARATIONS POLICIES [CONTRACTS]`. The final count appears only when positive. Each `binding MODULE NAME RESOLVED SEALED PRIVATE` describes one source declaration in origin order. External `policy MODULE NAME LENGTH` records follow, then `contract MODULE NAME LENGTH` records for selected implementations. Each length precedes exactly that many original declaration bytes. Keep both sets alongside the selected source.

In Rust use `Workspace::bind` and `Workspace::unbind` to update declarations. `Snapshot::inputs()` records the selected source items and their resolved names. `policies()` and `contracts()` return the external and locally implemented declarations respectively. `Snapshot::compile` supplies both automatically. Changing a selected declaration, an import or a seal boundary can require complete analysis even if the emitted code stays the same. A compatible edit to an `impl` body can rebuild only that function with its original declaration.

The `analyze` command retains one active semantic program. It answers with `analyzed VERSION TICKET STATUS DECLARATIONS INSTANCES REBUILT LENGTH`. The two final counts are the number of whole rebuilds for the request (0 or 1) and the selected source length. It sends no source and offers no origin table. Confirm the ticket before use.

An edit to a selected constant rebuilds the selection. An edit to an unselected initializer can reuse it. For one body edit the session checks the concrete instances of the edited definition. It replays the same symbolic instantiations, checks the set of possible sources and dependencies for each returned loan, and repeats the movement, loan and cleanup checks. A change in the reachable declarations, layout, source line count, instantiation requests or return sources may force a new analysis. The session installs a family only after all instances succeed. It can retain the last valid family privately during repairs of the same declaration. An error never makes the previous program current. `Session::program` checks the workspace version by identity and the requested module and entry. Semantic results do not authorize a machine image.

## Incremental code generation

The generator divides the selected graph into groups of at most `WIDTH` functions. Width zero requests one module for the complete application. Private definitions have internal linkage in a single module and hidden linkage for separate compilation. Within a compilation, use one target, ABI and set of options across all groups. Only the group containing the program entry gets the process adapter. No source command grants authority to run an unchecked public call.

```text
generate BASE MODULE FUNCTION GENERATION WIDTH ABI TARGET MODE INPUTS CHECKS RUNTIME [distinct|shared]
```

Choose `fields`, `mixed` or `indirect` for ABI, `linux` or `macos` for TARGET, `object` or `exe` for MODE, `check` or `assume` for INPUTS, `all` or `ranges` for CHECKS, and `libc` or `hooks` for RUNTIME. The final option selects distinct lexical identities by default or the checked sharing mode described below. The reply has the form `generated VERSION TICKET GENERATION RESET TOTAL SENT INSTANCES DECLARATIONS LENGTH`. Each of the SENT records starts with `unit INDEX SIZE` and carries SIZE bytes of a relocatable object after the newline. Replace each returned unit by index. Keep the other units from the previous generation unless RESET is set. LENGTH is the selected source size.

Generation numbers apply only within this process and client. Send zero on a fresh connection or after losing the last complete collection. A reset supplies all indices in `0..TOTAL`. Otherwise replace only the indices supplied in this response. Apply every change before saving the returned generation. A missed generation, a different entry, a rebuilt graph or different options force a reset. Always confirm the ticket after building and before publishing the result. Link only units belonging to the completed collection. Revalidate the toolchain, target, flags and exact ordered inputs separately in any object cache. Check machine evidence against the actual selected image even after a cache hit.

## Local identities and sealed records

A seal block gives a set of definitions joint access to the representation of its records. Code outside that block can name a type, pass whole values, move owners and use the functions provided by the block. It cannot construct the record or inspect or modify a field. Generic bodies keep the access of the defining block when specialized. A separate block has no access to the first. Only code in the defining seal can name a `private fn` in a call or a [function value](#function-values). Other functions may be called through normal name resolution. The implementation and its dependencies must uphold their own invariants.

A generative function in the block returns one of its sealed records with its first type parameter as a direct type argument. Each local introduction supplies a fresh type for this parameter. The caller can use the name in the remaining type arguments and for the rest of the current block.

```pel
let mut source = brand From in pool[usize]()?;
let mut target = brand To in pool[usize]()?;
let old = insert[From,usize](source, 37)?;
let next = relocate[From,To,usize](source, target, old)?;
let page = lookup[To,usize](target, next)?;
```

Here the two stores have different types. A lookup in target with old fails to type-check, even if the two slots have the same index and generation. The old key still has its original type. A lookup in source therefore needs the library’s dynamic deletion check. Handles can survive storage movement. A loan through a key prevents conflicting edits until the last use of the loan.

A brand has no data representation. A caller cannot choose an existing brand when invoking a generative function. Parametric helpers can pass and return indexed values within the introducing scope. A brand cannot appear in the surrounding result type, escape a branch or loop or pass back into its own introducing function through recursive specialization. This last rule conservatively rejects some valid recursions. Other recursion works with a brand introduced by an outer caller. There is no existential packaging for escaping stores.

Ordinary sealed records do not admit construction by zero initialization. The compiler excludes them from element storage, including through wrappers. A zero struct within a seal explicitly permits the all-zero element produced by allocation, growth and take. Its implementation must define that public state. The [pool](programs/pool.pel) treats a zero key as missing. Raw public slices cannot import sealed values of either kind. A brand does not guarantee single use. The [framing example](programs/stripe.pel) puts an owned buffer in each pending reservation and consumes it on completion. Dropping a reservation without committing it leaves the tape incomplete. The protocol checks that state on read.

The [scheduler](programs/queue.pel) uses typed handles around a circular list. The [archive](programs/archive.pel) transfers nested buffers between distinct stores, using two optional typed handles per ticket. Specialization can duplicate otherwise similar helpers for distinct brands. The editor selects an entire seal as one source item and preserves the enclosing braces. Edits inside it or changes to an identity binder can rebuild the complete selection. The block's members are still separate declarations and may occupy separate machine objects. The runtime ABI and receiver are unchanged. The source checks do not prove a representation invariant or establish a machine claim.

The optional `--share-brands` mode first checks the complete program with distinct brands, including provenance and loans. A rejection during this pass is final. If a runtime function value selects a target whose type arguments contain a local brand, the program keeps its distinct brands. This keeps the sets of possible calls and returned loan sources separate.

Otherwise, when there are multiple brand sites, the compiler rebuilds the graph using a common type index only for these phantom identities. Other type arguments remain distinct. The second graph also undergoes ordinary checks and drives code generation and reports. This can avoid duplicate specializations at the expense of an extra frontend pass. When identities have been combined, editing a selected body triggers both complete checks again. No machine equivalence between these modes has been proved.

## Selecting a project from the command line

Use file stems as module names and `--select MODULE FUNCTION` to choose the same dependency closure as the editor. Each `--import` supplies an external module referenced through ordinary `use` statements. Separate mode preserves the original public symbols. Keep every object in a linked collection at the same generation.

```sh
../target/release/pel-compiler object --select transcode transcode --import programs/frames/checksum.peli programs/vector.pel programs/frames/*.pel --hooks --ranges -o packets.o
cc -std=c11 -O2 tests/frames.c packets.o -o packets
./packets
```

Use one `--bind` per selected implementation. Specify the defining source module and the original function name even when the caller uses an alias. The declaration file may have any name. The command rejects duplicate and unused bindings.

The [sensor reader](programs/sensor/sensor.pel) decodes unaligned little-endian 16-bit samples into unsigned sort keys. A generic traversal calls the selected decoder and an external provider that flips the sign bit. Its [recipient declaration](programs/sensor/sample.peli) and the [external operation](programs/sensor/calibration.peli) remain separate open obligations. The C client provides the external operation and checks all 65,536 sample values.

```sh
p=../target/release/pel-compiler
"$p" object --select sensor normalize --bind sensor normalize programs/sensor/sample.peli --import programs/sensor/calibration.peli programs/sensor/*.pel --ranges -o samples.o
cc -std=c11 -O2 tests/sensor.c samples.o -o samples
./samples
```

The [transcoder](programs/frames/transcode.pel) moves owned data between two modules that both define `Stream`, `Block`, `open`, `next` and `commit`. Each has a private issuer. Input consists of a sequence of little-endian 16-bit lengths followed by pairs of nonzero byte counts and byte values until that decoded length is reached. Each output packet carries the same length, the provider's one-byte checksum and the decoded bytes. An invalid run, incomplete input, failed allocation, invalid checksum range or short output leaves the destination unchanged. The [external declaration](programs/frames/checksum.peli) states only the permitted range. The test provider computes a sum modulo 256.

The source boundary assumes the selected implementation and its dependencies are the intended ones. A seal protects representations from other source code. It does not authenticate the author, hide source text, certify a module or enforce a foreign provider's postcondition.

## Typed alternatives and local recovery

A nominal enum records which of its named payloads is active. Arguments may include scalar values, owning records, buffers or loans. An exhaustive match on a value transfers its active payload and a shared match borrows it. An enum stored in zero-initialized memory must explicitly opt in with an empty first case. Use a typed payload to keep an unsent or rejected owner on a domain failure.

The type on a binding or function result supplies the arguments of a generic constructor. Both `let item: Entry[usize] = Entry::missing;` and `return Entry::missing;` in a function returning `Entry[usize]` use the same type. The rule also covers a struct literal and the value in a `(value, error)` return. Write the arguments explicitly for a constructor inside another expression, or when the binding has no annotation.

An enum payload of type `&T` or `&mut T` can borrow one element of a slice or buffer. For an indexed element, Pel evaluates the collection and index once and checks the index at construction. A pattern binding denotes the element itself. Another constructor can borrow it again, including after a guard or a typed `?`. Reusing the loan preserves its origin. A new exclusive loan requires an editable binding. A copy of a scalar, a field of a borrowed record and a slice of arbitrary length cannot stand in for the original element. A scalar assignment through `some(mut n)` changes the original slot. A shared match only permits a read. The same rule covers records and a mutable buffer held inside another buffer. The loan follows the result through a call. It must end before the source storage moves. Only owned values can be stored in a buffer.

```pel
enum Entry[T] { missing, found(&mut T) }

fn find[T](data: &mut [T], i: usize) -> Entry[T] {
    if i >= data.len() { return Entry::missing; }
    return Entry::found(data[i]);
}

fn clear(data: &mut [usize], i: usize) -> bool {
    match find(data, i) {
        missing { return false; }
        found(mut x) { x = 0; return true; }
    }
}
```

For a single visible case with a payload, write `let queued(mut bytes) = pop(jobs)? else { continue; };`.
The call runs once. A failed call propagates its status through `?`. A successful call that returns a different variant takes the `else` block, which must exit on every path. The payload binding is in scope only after the statement. Put `mut` inside the parentheses for a mutable binding, or use `_` to discard the payload.

As with `match`, consuming an owning enum moves it on either path. The selected payload moves into the binding. Other owners receive normal scope cleanup. To keep the enum, borrow it with `let queued(view) = &items(jobs)[i] else { continue; };`. A shared binding must be immutable. The [stream and work queue tests](tests/let_else.pel) show both forms.

A call with a numeric status can use `?` inside a function returning an enum with visible cases `error(usize)` and either `ok` or `ok(T)`. This uses the failure path of `match try`, including failures in argument evaluation. The success value of a failed call is discarded. A typed error can carry zero, so the caller must handle it explicitly before returning a numeric status. See [error propagation](../docs/programming.md#passing-on-a-typed-error).

Use `match try operation(args)` to recover a failed checked computation locally. A successful value binds in the `ok` arm and the numerical status in the `error` arm. Failure releases temporaries of the attempted expression but does not undo earlier mutations. An enclosing fallible function can still propagate errors with `?`. An error can occur before or after an argument transfers its storage. An error handler can use an owner only if every failing path retained it.

On a direct function call returning a number or boolean paired with an error, `error(value, code)` binds both words in return order. The value is the one returned by the callee, including any partial progress. A checked failure during argument evaluation skips the call and supplies zero or `false` for the value. Bindings are local to the arm. Use `_` to discard a word. The built-in `read` and `write` provide zero for a failed operation. A two-name arm cannot expose an owner or a loan.

For example, [workspace.pel](programs/workspace.pel) chooses between owning a temporary array, borrowing existing space and reporting a failure. Sorting uses exactly the same generic algorithm and comparison operation with either choice. [The two clients](tests/workspace.pel) use ordinary integers and an unaligned external ranking table. This feature has native and rejection tests. Independent machine claims for these operations are open.

## Storage policies

See [scoped storage](providers.md) for acquisition and finalization, storage policies implemented in Pel and execution limits. A failure caught in a local match releases only temporaries of the attempted expression. Leaving an arm closes any acquisitions registered in that arm. When returning a value with an owned payload, transfer it to the caller only after the required finalizers succeed.
