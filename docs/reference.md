# Pel language reference

For a first program, follow the [tutorial](tutorial.md). The
[example index](../examples/README.md) groups projects by task.

## Entry point

Put a batch program in `main.pel`. The parameter names in this signature
also appear in the contract.

```pel
pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)
```

`input` holds the bytes read from standard input and must be shorter than
1 MiB. `out` is a separate 1 MiB buffer. Returning `r` selects the first `r`
bytes of `out` for standard output. The [execution model](executables.md)
describes the guarantees for each target.

## Values and bindings

| Form | Meaning |
| --- | --- |
| `u8`, `u16`, `u32`, `u64` | Unsigned integers of the specified width |
| `i32` | A signed 32-bit integer |
| `i8`, `i16` | Narrow signed locals. Use `i32` at function boundaries. |
| `usize` | An unsigned machine word used for lengths and indices |
| `nat` | A natural number in a specification |
| `bool` | A truth value |
| `&[u8]`, `&mut [u8]` | A read-only or writable byte slice |
| `let n = input.len();` | Bind the number of elements in the slice |
| `let mut i: usize = 0;` | Bind a variable that can be reassigned |
| `out[i] = c;` | Write an element at a zero-based index |
| `return n;` | Return a value and establish the postconditions |

[Checked conversion](../examples/conversions/checked8.pel) bounds an `i32`
before assigning it to an `i8`. An explicit [`x as u8`](../examples/conversions/low8.pel)
cast selects the low eight bits. The ARM64 compiler in this release
cannot generate code for an `i64` local.

## Expressions

Operators below are grouped from highest to lowest precedence. Their
availability depends on the operand types and whether the expression is
executable or part of a specification.

| Operators | Use |
| --- | --- |
| `!`, unary `-` | Negation |
| `as` | Conversion |
| `*`, `/`, `%` | Multiplication, division, remainder |
| `+`, `-` | Addition, subtraction |
| `<<`, `>>` | Shifts |
| `&` | Bitwise AND |
| `^` | Bitwise XOR |
| `\|` | Bitwise OR |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | Comparison |
| `&&` | Logical AND |
| `\|\|` | Logical OR |
| `==>`, `<==>` | Implication and equivalence in specifications |

Write `48 <= c && c <= 57` for an inclusive interval. Comparisons cannot
be chained. Implication groups to the right.

## Functions and contracts

Write the contract between the function signature and the body. Each
`requires` clause states what the caller must establish. Each `ensures`
clause must hold at every return. Separate conditions with commas.
In `-> (r: usize)`, `r` names the result in the contract.

| Expression | Meaning |
| --- | --- |
| `r == input.len()` | The result length equals the input length. |
| `forall j in 0..r: out[j] == input[j]` | Each byte of the returned prefix matches the input. |
| `forall j in r..out.len(): out[j] == old(out)[j]` | The unused tail retains its value from function entry. |
| `a ==> b` | Whenever `a` holds, `b` must hold. |

Ranges exclude the upper endpoint. A `forall` over an empty range is true.
Specify the returned length and the contents of the output separately.
A length alone leaves the bytes unspecified.

In [mask](../examples/mask/main.pel), a `spec fn` names a predicate used in
the contract and the loop invariant.

```pel
spec fn digit(c: nat) -> bool {
    48 <= c && c <= 57
}
```

The contract uses two implications, one for digits and one for all other
bytes. The executable branch tests the byte directly.

## Bounds and branches

A read of `input[i]` needs a proof that `i < input.len()`. In Pel 0.1.1,
`if input.len() > 0 && input[0] == 35` can leave the bounds check unproved
for empty input. Establish the bound in an outer branch.

```pel
if input.len() > 0 {
    if input[0] == 35 {
        out[0] = 35;
        return 1;
    }
}
```

The [full function](../examples/first/main.pel) returns zero for empty input
or a first byte other than `#`.

## Loops

Place `invariant` after the `while` condition and before the body. The
invariant must hold on entry and after each iteration that continues the
loop. A `decreases` clause gives a measure of progress. `break;` exits the
innermost loop.

[Trim](../examples/trim/main.pel) first skips spaces and tabs, then copies
the remaining bytes. To establish that the unused tail is unchanged, the
copy loop needs to know that the scan preserved the whole output buffer.

```pel
while start < n
    invariant
        start <= n,
        forall j in 0..start: blank(input[j]),
        forall j in 0..out.len(): out[j] == old(out)[j],
    decreases n - start
{
    if input[start] == 32 || input[start] == 9 {
        start = start + 1;
    } else {
        break;
    }
}
```

Once copying begins, the invariant preserves only the tail starting at
`size`. Another clause describes the bytes already copied. Both loops use
the same `old(out)`, the buffer at function entry.

## Ownership and storage

| Form | Meaning |
| --- | --- |
| `own [u8]` | An owned byte buffer with a length and a capacity |
| `move b` | Transfer ownership. The old binding can no longer be used. |
| `&mut own b` | Lend the owner to a call that may update it. |
| `-> (c: own b)` | Return an owner tied to the storage passed as `b`. |
| `&mut arena [u8]` | Mutable access to a region supplied by the caller |

Index a buffer within `b.len()`. The remaining capacity is spare storage.
[Append](../examples/handoff/append8.pel) passes an owner to `append::<u8>`
and returns the new owner. [Push](../examples/vectors/push8.pel) moves an
owner out of a field, lends it to `vec_push::<u8>` and restores the field.
[Arena allocation](../examples/arenas/take.pel) handles success and failure
with `with … else`.

The [storage guide](storage.md) covers returned views, fallible ownership
transfers, cleanup and dynamic collections in the source build.

## Reusing proofs

A `.peli` file can hold a public contract or shared definitions. A caller
can use the contract of a `trust fn` as an assumption. Check `pel report`
to see which assumptions remain in the final build.

A `proof fn` establishes a lemma that other proofs can call. The
[list definitions](../examples/generic/lists.peli) use a type parameter `A`.
In the [proofs](../examples/generic/lists_lemmas.peli), `len_rev` uses
`len_append` to prove that reversal preserves length.

## Building and diagnosing failures

Run these commands from the repository root with [Pel installed](install.md).

```sh
pel build examples/trim
printf ' \t Pel\n' | examples/trim/build/trim
pel report examples/trim
```

The output is `Pel` followed by a newline. The report lists targets,
theorems and assumptions. The [delivery guide](delivery.md) walks through
independent verification of the Linux binary for `hello`.

If a build fails, run `pel build examples/trim --json`. Look for the source
line and obligation in `failed_goals`. If the list is empty, read
`error.message`. A failure at loop entry can point to a fact lost in an
earlier loop.
