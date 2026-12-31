# Reference

For a program with `fn main()`, see [Writing a program](programming.md) and
the [typed compiler reference](../compiler/README.md). The sections below
describe the direct machine-code producer, its source conventions, contracts
and system calls. [Start here](start.md) for a whole-program example.

- Language: [files](#files) · [types](#types) · [statements](#statements) · [operators](#operators) ·
  [signed integers](#signed-integers) · [slices](#slices-of-wider-elements) · [structs](#structs) · [arrays](#arrays-in-registers) ·
  [layouts](#layouts) · [constants](#constant-expressions) · [functions](#functions) ·
  [type parameters](#type-parameters) · [borrowing a slice](#borrowing-a-slice) ·
  [vectors](#vectors) · [threads](threads.md)
- Contracts: [clauses](#contracts) · [specification functions and lemmas](#specification-functions) ·
  [predicates given by rules](#predicates-given-by-rules) ·
  [the length of a slice](#the-length-of-a-slice) ·
  [ghost parameters](#parameters-for-contracts-only) · [stack](#stack-frames) · [contract files](#contract-files) · [code from another compiler](#code-from-another-compiler) ·
  [the words of a claim](#the-words-of-a-claim)
- Programs: [system calls](#system-calls) · [their contracts](#the-calls-and-their-contracts) ·
  [the library](#the-library) · [what is assumed](#what-is-assumed-about-the-system)
- [Limits](#limits) · [tests while a program runs](#a-program-without-a-proof) · [speed](#speed)

## Files

```pel
use files;
use system;

const LIMIT: usize = 100;

spec fn small(x: usize) -> bool { x < LIMIT }

fn half(x: usize) -> usize
    ensures result == x / 2
{
    return x / 2;
}

pub fn answer(x: usize) -> usize
    requires small(x) == true
    ensures result < 50
{
    return half(x);
}
```

A file holds declarations in any order: `use`, `const`, `enum`, `struct`, `layout`, `spec fn`,
`lemma`, `fn` and `pub fn`. `pel check` proves every `pub fn` with everything that it uses. `//`
starts a comment.

`use NAME;` makes the declarations of `NAME.pel` available. Pel looks beside the file first,
then in [the library](#the-library). `use system;` gives the calls to the system. Constants of a
used file are visible only to the file that names it in a `use`.

A name means the declaration of its own file first, then one of a file it uses directly. If two
used files have the name, the public function wins. Otherwise the name is refused, and the file
says which one it means: `use pool: step, LIMIT;` takes these two names from `pool.pel`. Files
cannot use each other in a circle.

A message names the file and its own line, as in `line 120 of store.pel: cannot prove subtraction`.

## Types

| Type | Values |
| --- | --- |
| `usize`, `u64` | 64 bits without a sign |
| `u8`, `u16`, `u32` | smaller numbers; arithmetic with them uses 64 bits |
| `i64`, and `i8`, `i16`, `i32` | [signed numbers](#signed-integers) |
| `bool` | `true` and `false`, not numbers |
| `error` | 0 or the number of an error, the last result of a [function that can fail](#passing-an-error-on) |
| `enum Side { Left, Right }` | one of the names, `Side::Left`; names carry no values |
| `struct` | [named fields](#structs) |
| `&[T]`, `&mut [T]` | a slice of numbers or structs that may be read, or also written |
| `&[T; 32]`, `&mut [T; 32]` | a slice of [exactly 32 elements](#a-length-in-the-type), one register |
| `&[T; n]`, `&mut [T; n]` | a slice of [as many elements as the parameter `n` says](#a-length-in-the-type), one register |
| `[u8; 64]` | an array on [the stack](#stack-frames) or a [constant table](#constant-tables) |
| `u8x16`, `u16x8`, `u32x4`, `u64x2` | [vectors](#vectors) |

Numbers are written as `1000`, `1_000` or `0x3E8`.

There is no allocation and no pointer. A function works on the slices that it gets. Slices that
are only read may overlap. A `&mut` slice overlaps no other argument.

## Statements

| Statement | Meaning |
| --- | --- |
| `let x = 1;`, `let x: u8 = 1;` | a new name; a name can be bound again |
| `let mut x = 0;` then `x = x + 1;` or `x += 1;` | a variable |
| `let (a, b) = f(x);` | several results; `_` skips one |
| `s[i] = x;` | write an element |
| `if c { ... } else if d { ... } else { ... }` | a choice |
| `for i in a..b { ... }` | `i` from `a` up to `b - 1` |
| `while c { ... }` | must come closer to its end in every round, see [loops](#loops) |
| `loop { ... }` | only [with system calls](#loops-files-and-commands) |
| `break;`, `continue;`, `return x;` | as in Rust; `x` as the last line of a function returns it too |
| `assert C;` | something that the proof must show here; it costs nothing at run time |
| `snapshot before = s;` | a name for the present contents of a slice, for contracts |

Operands evaluate from left to right. `&&` and `||` skip the right side when it does not decide.

## Operators

Numbers support `+ - * / % & | ^ << >>` with the precedence of Rust.
Addition, subtraction and multiplication require a representable result, step by step from the left:
`n + c - 125` needs room for `n + c`, and `n + (c - 125)` needs only `125 <= c`. A proof does not know
an upper limit for the length of a slice, so write `s.len() - i > 2` and not `i + 2 < s.len()`.
Division and remainder require a nonzero divisor. Shifts require a
distance below 64, and `<<` drops the bits above 64.
`a.wrapping_add(b)`, `a.wrapping_sub(b)` and `a.wrapping_mul(b)` keep the low
64 bits of the result. `a.add_high(b)` is the carry of `a + b`, 0 or 1, so a sum
of 128 bits is `low.wrapping_add(x)` and `high + low.add_high(x)`.
`!x` flips all 64 bits, also for a small type: `!x as u8` keeps eight of them.
`x.swap_bytes()` reverses the eight bytes. A contract can use the same operators,
[also for numbers above 2^64](#specification-functions).
[space](../core/examples/space.pel) classifies white space with a bit mask. `//` starts
a comment.

`x.leading_zeros()` counts zero bits from the high end of a 64-bit word.
`x.trailing_zeros()` counts from the low end. Both return a `usize` and
give 64 for zero. Smaller unsigned values are zero-extended, so the byte
1 has 63 leading zeros. The same rules apply in contracts. For example,
`x.trailing_zeros() >= 8` implies that the low byte of `x` is zero.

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

[ChaCha20](../core/examples/chacha.pel) and [XXH32](../core/examples/xxhash.pel) use it. XXH32 runs
at 11.9 GB/s instead of 8.2 on an M4 Pro (64 KiB).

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
function returns a word. [signed](../core/tests/signed.pel) has such a sum.

The proof sees a signed value as its 64-bit word. The claim compares words with
`up`, which adds 2^63 modulo 2^64 and so turns signed order into the order of
natural numbers. A constant beside `up` is already shifted this way. In C an
exported function takes and returns `int64_t` for every signed type, also for
`i32`, because C leaves the upper half of a register undefined for `int32_t`.
The caller fills all 64 bits, and a contract page says so. For a C function
that takes an `int32_t`, write `x: u32` and `(x as i32)` to use the 32 bits
that C fills. See [arguments and results in C](#arguments-and-results-in-c).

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
invariant of each loop that changes it. It also keeps that a variable of an
enum holds one of its names.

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

### A length in the type

`key: &[u8; 32]` is a slice of 32 elements. The number can be a constant. It takes one register,
the pointer, and `key.len()` is the number 32 and costs nothing:

```
fn last(key: &[u8; 32], n: usize) -> usize
    requires n < 100
    ensures result == key[31] + n
{
    return key[31] + n;
}
```

- The caller promises 32 elements that may be read, for `&mut` also written. As for each slice,
  no alignment is promised, and a `&mut` slice overlaps no other argument.
- In Pel a call takes any slice of which the proof knows this length: `last(s[8..40], 1)`, or `s`
  with `requires s.len() == 32`. Where `&[u8]` is expected, `key` may be given too.
- `&[u8; 32]` and `&[u8]` with `requires key.len() == 32` are two contracts: with the second one
  the caller passes the length in a register, and all later arguments move by one.
- A length of 0 is refused. A `spec fn` takes slices only without a number; `key` can be given to it.
- `&mut [State; 1]` is a pointer to one struct, `struct State *` in C.

The number can also be a parameter, before or behind the slice, and several slices can share it. That is how C passes
one length for two pointers:

```
fn copy(dst: &mut [u8; n], src: &[u8; n], n: usize) -> usize
    ensures result == n, forall i in 0..n: dst[i] == src[i]
{
    for i in 0..n
        invariant forall j in 0..i: dst[j] == src[j]
    {
        dst[i] = src[i];
    }
    return n;
}
```

- `dst.len()` is `n`. A call has to prove that each slice has as many elements as the number it passes: `copy(d[0..4], s[2..6], 4)`.
- The length can be a formula with one parameter, such as `2 * n` or `n + 1`: `hex: &mut [u8; 2 * n]`.
- `n` is a `usize`, `u8`, `u16`, `u32` or `u64`. It can be 0. Not yet: a signed number, a difference, and two parameters in one formula.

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
functions.

Pel passes each field separately, in declaration order. A nested struct
contributes its fields in turn. A number takes one argument word and a
slice takes two. Passing a small C struct by value can use a different
calling convention.

A slice can hold structs whose fields are all numbers. `a[i].kind` reads one
field, `a[i].kind = 3` writes one, and `a[i]` stands for the whole struct.
`a.len()` counts structs. The layout is that of a C struct: fields in order,
each aligned to its size. A write leaves the padding unchanged.
[nodes](../core/examples/nodes.pel) keeps equal nodes only once in a slice of
structs and proves that a new node differs from all earlier ones.

### Structs with borrowed fields

A struct can group slices with related values. Here the caller supplies
the storage. Passing `job` passes the two slices and the offset without
copying any bytes from the buffers.

```
struct Buffers { src: &[u8], dst: &mut [u8] }
struct Job { data: Buffers, at: usize }

fn transfer(job: Job) -> usize
    requires job.at < job.data.src.len(), job.at < job.data.dst.len()
    ensures result == job.data.src[job.at], job.data.dst[job.at] == result
{
    job.data.dst[job.at] = job.data.src[job.at];
    return job.data.dst[job.at];
}

pub fn first(src: &[u8], dst: &mut [u8]) -> usize
    stack 512
    requires src.len() > 0, dst.len() > 0
    ensures result == src[0], dst[0] == result
{
    let data = Buffers { src, dst };
    return transfer(Job { data, at: 0 });
}
```

Use a parameter, a struct literal or an immutable `let` binding. A
writable slice keeps its permission through an immutable binding. The
binding fixes which slice the field names. The ordinary [borrowing
rules](#borrowing-a-slice) apply through the last use. A helper can
return a view from a named field such as `from job.data.dst`.

A [private helper](#borrowing-a-slice) can also return a borrowed
struct. Keep it in an immutable binding or select a field directly,
as in `note_fields(s).value.len()`. A borrowed struct can have up to 64
leaf fields and 32 levels. It cannot be an element of a slice or an
array. The [timed store](programs/timed_store.md) uses nested structs
to share a page cache and scratch space.

## Arrays in registers

`[x; 4]` is an array of four equal values and `[a, b, c]` one of three. It holds
1 to 64 numbers, `bool` values, enums, vectors, structs or arrays, and lives in
registers like a struct with the fields 0, 1, 2:

```
let mut sum = [[u32x4::splat(0); 4]; 4];
while k < n
    invariant k <= n,
        forall r in 0..4, q in 0..4, c in 0..4: sum[r][q][c] == dot(a, b, r, 4 * q + c, k) % 4294967296
{
    inline for r in 0..4 {
        inline for q in 0..4 { sum[r][q] = sum[r][q].wrapping_add(row(b, k, q).wrapping_mul(a[r * n + k])); }
    }
    k = k + 1;
}
```

A register has no address, so an index must be known when compiling: a constant or the
counter of an `inline for`. For an index that is known only at run time keep the elements
in memory, as a local `let mut t: [u64; 4];` or a slice. A type is written
`[[u32x4; 4]; 4]`, also for a field of a struct and for a parameter of an inline helper.

`inline for r in 0..4 { ... }` writes its body once for each value of `r`, so the size of
the code stands in the source. The bounds are constants with at most 64 turns, and the body
takes no clauses and no `break`, `continue` or `return` at its end. It works for any body, with or
without an array.

In an invariant or an `assert` a `forall` can choose an element. It then stands for one
condition for each element, and its bounds are constants.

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

A byte string can also be the argument for a shared slice of bytes, as in
`write_all(ERRORS, b"cannot read\n")`. The compiler puts all such texts of a
file into one hidden table and passes a part of it. Passing `b""` supplies a
slice of length zero, even when the same file uses other byte strings.

A table can have zero elements. For example, `const NIL: [u8; 0] = b"";`
lets a caller pass `NIL` or `NIL[0..0]`. Its length is zero and it takes
no data bytes in the image. Indexing an empty table is an error in both
code and specifications.

The table lies in the image after the code, so the claim about exact bytes
covers its values. The code finds it with `adr` and copies nothing. The claim
for such a function has one more assumption: the image is readable as data
(`readable_image` in [tables](../core/proof/tables.thy)). Functions without a table
keep the old claim.

A function forms the address of a table itself, where it reads it. So a table takes
no argument word, no room in a call and no register over a call, and a program can use
as many as it needs, as long as the whole image stays below 1 MB.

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
| `u8x16::join(a, b)` | the 8 bytes of the number `a`, then those of `b`, lowest byte first; for every type |
| `s.read_u32x4(i)`, `s.write_u32x4(i, v)` | 16 bytes from element `i` on, at any alignment; also on byte slices |
| `v[k]` | one lane as a number, `k` is a constant |
| `wrapping_add`, `wrapping_sub`, `wrapping_mul` | lane by lane, modulo the size of a lane |
| `&`, `\|`, `^`, `v << k`, `v >> k` | lane by lane, `k` is a constant |
| `min`, `max` | lane by lane |
| `eq`, `lt`, `le`, `gt`, `ge` | a mask: all bits of a lane are 1 where it is true, else 0 |
| `a.evens(b)`, `a.odds(b)` | the lanes 0, 2, 4 .. or 1, 3, 5 .. of `a`, then those of `b` |
| `a.zip_low(b)`, `a.zip_high(b)` | `a[0]`, `b[0]`, `a[1]`, `b[1]` .. from the lower or the upper half of both |
| `v as u8x16` | the same 16 bytes as lanes of another size, for every type |
| `mask.select(a, b)` | bits of `a` where the mask is 1, else of `b` |
| `v.sum()`, `v.largest()` | the exact sum and the largest of all lanes, as a number |
| `v.sum_signed()` | the exact sum of the lanes of a `u32x4`, each taken as an `i32`, as an `i64` |
| `v.first()` | the index of the first lane that is not 0, or the number of lanes if all are 0 |

The second operand can be a number, then every lane uses it. `u64x2` has no
`wrapping_mul`, `min`, `max`, `sum` and `largest`, because the processor has none. A
multiplication followed by an addition becomes one instruction.

- **Most uses of vectors have a proof.** Proved for all lane sizes: reads and writes,
  `splat`, `join`, `v[k]`, `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `&`, `|`, `^`,
  shifts, comparisons, `min`, `max`, `select`, `sum` and `first`, also in loops that end
  early. Without a proof are `largest` and loops that exchange vectors from turn to turn.
  `compile` accepts these too, but every command that would claim a proof stops with "no
  proof is available yet for vectors", also if only a helper uses them. Without a proof
  nobody has checked that a read stays inside its slice.
- A proof about a loop with vectors is not always found. An invariant or an `assert` can
  name a lane, also with an index that `forall` counts:
  `invariant forall c in 0..4: w[c] == total(s, c, i) % 4294967296`. That is how a sum that
  stays in a vector from turn to turn gets a meaning.
- A specification cannot use vectors. State it about elements.
- Only an `inline fn` can take or return vectors. A struct can hold them.
- At most 24 vectors can be alive at once. The compiler reports an error instead of
  moving some to the stack.
- The processor must not be in streaming mode (`PSTATE.SM` is 0), as in every normal
  thread.

## Loops

A loop tests its guard from left to right. In `while i < s.len() && s[i] != 0`,
the read happens only when the index is in range. Putting the read first
requires a separate guarantee that it is safe on every test, including the
last one. The compiler may use a later bound to prove progress.

```pel
let mut i = 0;
let mut n = 0;
while i < s.len()
    invariant n <= i, i <= s.len()
{
    if s[i] == x { n = n + 1; }
    i = i + 1;
}
```

`invariant` states what is true before the first round and after each one. After the loop the
proof knows the invariants and that the condition is false, and nothing else about the variables
that the loop changes. The compiler finds many simple bounds itself.

If a proof fails without an invariant, the compiler also looks for the invariants that follow from
the contract, and tries again:

- a clause of the contract up to the counter: `out[j] == s[j]` for all `j` below `i`,
- a variable that holds the value of a recursive `spec fn` so far: `h == hash(s, i)`,
- what a called function, a lemma or an `assert` in the function asks for,
- what the loop leaves as it was, such as `io.sent == old(io.sent)`.

`pel check FILE --found` prints what it found and the proof needs, in the form in which you could write
it. Only the prover decides whether it holds, as for your own invariants, and both work together. Write
the invariant yourself if it says more than the contract, such as `sent <= used`.

A write to one slice does not change what a `spec fn` says about another part of it, or about another
slice. The compiler takes from the definition which elements it reads, states that as a lemma, proves
it by induction and uses it where a proof needs it, so you do not write such a lemma. For
`means(p, n, s)` that reads `s` up to `size(p, n)`, `--found` prints:

```
line 34, means: found lemma means_keeps_s: requires forall j in 0..m: s[j] == s2[j]
    ensures size(p, n) <= m ==> means(p, n, s) == means(p, n, s2)
```

This works for definitions that count down to 0 over slices of `u8`. You write the lemma yourself if
the last element that is read cannot be named with the arguments of the definition.

A definition can also begin with a state, as in `state(start, s, n)` with `if n == 0 { start }`. If one
part of the input ends in a state and the next part begins with it, the state at the end is the one of
both parts together. The compiler states that as a lemma, `state_goes_on`, and proves it. The same holds
for a number that counts along such a state, as `kept(start, s, n)` with `if n == 0 { 0 } else {
kept(start, s, n - 1) + .. }`: the counts of the parts are added. The definition must read one slice of
`u8`, and the parts may lie in different slices if their bytes are the same.

The compiler also tries induction over the number that such a definition counts down: from a place
where the claim is known to the end, or from 0. So a lemma whose whole body is `induction n;` can have
an empty body, and often the lemma is not needed: if `plain(s, from)` holds and every later element is a
digit, then `plain(s, s.len())` holds. `--found` names such a claim: `found induction for plain(s,
s.len()) == true`. An induction that needs another lemma stays with you.

The search has a limit that does not depend on the speed of the computer. A refusal says if it
stopped there. `--find 10` looks ten times as long, and `--find 0` does not look at all.

After `break` the loop has two ends. The proof follows both, so after the loop it knows the invariants
and either that the condition is false or what held at the `break`. That works by itself for facts
about numbers and single elements, and for a `forall` that an `assert` states right before the
`break`. You can also state it behind the loop. The proof then looks at each end alone:

```pel
while at < s.len()
    invariant at <= s.len(), forall p in 0..at: wanted(s, p) == false
{
    if last(s, at) { break; }
    at = at + 1;
}
assert forall p in 0..s.len(): wanted(s, p) == false;
```

If that is hard to prove, `return` inside the loop is often easier than `break`.

A loop must end. The compiler sees this if one side of a condition such as `i < n` comes closer in
every round. This part of the condition stands before the first call. For another shape, add a
counter with a limit, or write a recursive function with [`decreases`](#stack-frames).

In a `for` loop, `ensures` states what one turn leaves:

```pel
for i in 0..n
    ensures out[i] == f(a[i])
{
    out[i] = g(a[i]);
}
```

After the loop `forall j in 0..n: out[j] == f(a[j])` is known. A later turn must not change what an
earlier one left. The clause takes no `forall`, and the loop cannot leave with `break`.

A loop can write to a slice. Each write makes a new version of memory, and a clause names the
version at its place. An invariant states which elements a loop has written and which it left alone:

```pel
while i < src.len()
    invariant i <= src.len(),
        forall j in 0..i: dst[j] == src[j],
        forall j in i..dst.len(): dst[j] == old(dst[j])
```

## Functions

`pub fn` is a function for others: a program, or a function of a library. `pel check` proves each one.
`fn` is a private helper. A function can call any other by name, but two functions cannot call each
other in turn. Every function has a result.

Under each function `pel check` names the helpers that it checked with it. A private function that no
public function calls is not checked, and a note names it. `pel check FILE NAME` checks a function or a lemma alone.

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

Public and private Pel functions can return up to eight words. The first
word goes in `x0`, the next in `x1` and so on through `x7`. Count the fields
of a struct in declaration order and the elements of an array in index
order. A slice takes two words. Only [private helpers](#borrowing-a-slice)
can return a borrowed slice.

For example, a result of type `(usize, usize, error)` puts `result.0` in
`x0`, `result.1` in `x1` and `result.2` in `x2`. A proof from the Pel source
binds the postconditions to those registers. [Contract files](#contract-files)
and [cleared functions](#clearing-what-a-call-leaves-behind) allow at most
two result words.

The compiler proves each function once. A call relies only on the
contract of the called function, and the caller proves what it
requires. An argument can be a part of a slice, such as `out[10..end]`.
After a call that writes, the bytes outside that part are unchanged.
One call can take several parts of a writable slice, as in
`fill(s[0..n], s[n..])`. The caller proves that a written part does not
overlap another part.

For a private call the first twelve argument words go in `x0` through
`x11` and the next eight in `d0` through `d7`. The caller reserves stack
space for any further words. Its callees share that outgoing space across
successive calls. Count it in the [stack bound](#stack-frames).

An ordinary private helper has room for up to 256 words, counting its
inputs and two slots per fixed stack array. Stack size and register
pressure can impose tighter limits. A helper that takes more than twenty
words, or needs a local array beyond the first twelve slots, uses an
extended frame. You can build and run such a program. Pel declines
machine-code proofs of images using these frames.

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
for a value that only waits while other functions run. [packet](../core/examples/packet.pel) builds a message with two
helpers and proves its length, its checksum and its copy of the input.

### Type parameters

A helper can take a type as an argument. Put the type in brackets both
where you define the helper and where you call it.

```
fn first[T](s: &[T]) -> T
    requires s.len() > 0
    ensures result == s[0]
{
    return s[0];
}

pub fn first_offset(offsets: &[u32]) -> u32
    requires offsets.len() > 0
    ensures result == offsets[0]
{
    return first[u32](offsets);
}
```

Here the compiler checks `first` with `T` set to `u32`. A second call
with `u32` shares the same helper. A call with `u8` gets its own code
and proof. Each instance has to make sense for its type. For example,
a helper that adds two elements needs a type that supports addition.

A private `fn`, `inline fn` or `spec fn` may take one or more type
parameters. Use a built-in type, a named struct or enum, or a type
parameter of the caller. Define a helper before you use it. A recursive
call must use the same type arguments. Export a concrete `pub fn` so
that a recipient can check a contract with known argument sizes.

### Borrowing a slice

A private helper can return a slice of one of its inputs. The view
keeps the element type and borrows the storage without copying it.

```
fn tail[T](s: &[T]) -> &[T]
    requires s.len() > 0
    ensures result is s[1..]
{
    return s[1..];
}

pub fn second(s: &[u32]) -> u32
    requires s.len() >= 2
    ensures result == s[1]
{
    let rest = tail[u32](s);
    return rest[0];
}
```

`result is s[lo..hi]` specifies the source and the exact range. An
omitted start means zero and an omitted end means `s.len()`. Write
`result is s` for the whole input. Use `result.len()` for the length
in elements. Comparing byte slices with `==` checks their contents.

If several inputs match, name the source, as in
`fn pick(a: &[u8], b: &[u8]) -> &[u8] from b`. The helper returns two
offsets relative to that input. Every return has to establish that
the offsets are ordered and in bounds, even if the contract leaves
the exact range open. A helper cannot lend a local array. Public entry
points and `inline fn` cannot return slices.

A helper can return several views in a tuple or a struct. Each view
uses two of the eight result words. The tuple
`(&mut [u32], usize, error)` has three results and takes four words.
Use `result.0` for the slice, `result.1` for the number and `result.2`
for the error. A contract can specify the range on success with
`result.2 == 0 ==> result.0 is s[used..used + count]`.

When the fields have names, use the same names in the contract and
the caller. Both views below borrow from the only input slice.

```
struct Halves { left: &mut [u8], right: &mut [u8] }

fn split(s: &mut [u8], at: usize) -> Halves
    requires at <= s.len()
    changes s[0..0]
    ensures result.left is s[..at], result.right is s[at..]
{
    return Halves { right: s[at..], left: s[..at] };
}

pub fn mark(s: &mut [u8], at: usize) -> usize
    stack 512
    requires at > 0, at < s.len()
    changes s[0], s[at]
    ensures s[0] == 35, s[at] == 41, result == 76
{
    let parts = split(s, at);
    parts.left[0] = 35;
    parts.right[0] = 41;
    return parts.left[0] + parts.right[0];
}
```

The empty [change range](changes.md) on `split` preserves the contents
of the whole slice. The caller can then write through either field. If
two results borrow from the same input and either permits writes, the
helper must establish that their ranges are disjoint.

Use `-> Halves from buf` to choose one input for the whole result.
When fields borrow from different inputs, use paths such as
`-> Pair from (prefix.first: a, rest: b)`. An omitted source needs
exactly one input with the right element type and permission. In a
tuple, put the source on the result it belongs to, as in
`(Pair from buf, error)`. Refer to a nested field as
`result.0.prefix.first`.

A helper that takes a writable slice can lend part of it for writing.

```
fn part[T](s: &mut [T], lo: usize, hi: usize) -> &mut [T]
    requires lo <= hi, hi <= s.len()
    ensures result is s[lo..hi],
        forall j in 0..s.len(): s[j] == old(s[j])
{
    return s[lo..hi];
}

pub fn replace(s: &mut [u32], n: usize, x: u32) -> u32
    requires n < s.len()
    ensures result == old(s[n]), s[n] == x,
        forall j in 0..n: s[j] == old(s[j]),
        forall j in n + 1..s.len(): s[j] == old(s[j])
{
    let mut slot = part[u32](s, n, n + 1);
    let before = slot[0];
    slot[0] = x;
    return before;
}
```

Use `let mut` for a writable view and `let` for a shared view. You can
also borrow directly with `let mut slot = s[n..n + 1];`. A shared view
can only lend shared views. A snapshot of a view uses its own indices.

While a writable view is live, access those elements through the view.
Shared views may overlap each other. Two writable views of the same
buffer are allowed if the caller proves that their ranges are disjoint.
The borrow lasts through the last statement in its block that reads,
writes or passes the view. A loop or a conditional counts as one
statement in that block. A view passed on to another binding keeps
the relevant range borrowed.

Asking for the length and writing proof annotations do not extend a
borrow. The length is fixed when you create the view. A snapshot
records the contents of that range at the point of the snapshot,
including changes made through the original slice.

[read_note](../core/examples/read_note.pel) borrows the key and value of
the first record in a buffer. It checks the field lengths and copies
the value only if the key matches and the output has room. It leaves
the tag, checksum and any later records to the caller.

### Calls inside expressions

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

### Comparisons as values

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

## Contracts

```pel
fn copy(to: &mut [u8], from: &[u8]) -> usize
    requires from.len() <= to.len()
    ensures result == from.len(),
        forall j in 0..from.len(): to[j] == from[j],
        forall j in from.len()..to.len(): to[j] == old(to[j])
```

| Clause or word | Meaning |
| --- | --- |
| `requires A, B` | what the caller promises; a caller in Pel must prove it |
| `ensures A, B` | what holds at every `return` |
| `changes out[i], buf[lo..hi]` | [the rest of each named slice](changes.md) keeps its entry contents |
| `releases out[a..b]` | these elements [may hold anything](#released-elements) after the return |
| `result`, `result.0`, `result.1` | the result, or one of several |
| `old(x)` | the value at entry, also `old(s[j])` |
| `forall j in a..b: C` | `C` for each `j` from `a` up to `b - 1`; true for an empty range |
| `A ==> B` | if `A` then `B` |
| `a == b` for slices of bytes | same length and same bytes, also for parts such as `s[p..p + key.len()] == key`. The bounds of a part are not checked in a contract; write `5 <= s.len()` beside `s[0..5] == k` |
| `s.find(x)` | The first index of `x`, or `s.len()` if absent. Unavailable inside a `spec fn`. |
| `s[lo..hi].find(x)` | The first match in the half-open range, relative to `lo`, or `hi - lo` if absent. |
| `stack N` | up to `N` bytes of [stack](#stack-frames) |
| `macos x: char` | only for [code of other compilers](#narrow-arguments-on-macos): the C type of a narrow argument |
| `same or apart h, g` | only for [code of other compilers](#slices-that-may-be-the-same-memory): the caller may pass one memory for both |
| `address(s)` | only for [code of other compilers](#a-place-as-a-number), in `ensures`: the address of `s`, a number |
| `decreases E` | a number that gets smaller in each call of a recursive private function |

When a function changes a slice, `old(bytes.find(from))` describes the first
match at entry. The search uses both the original bytes and the original key.
In [replace_first](../core/examples/replace_first.pel), overwriting the match
can change the value of `bytes.find(from)` at return. A vectorized scan must
still select the first match and stay in the slice.

The numbers in a contract have no upper limit, so `a + b <= 100` says what it seems to say.
`a - b` counts as 0 if `b` is larger. Test `b <= a` first.

**What a proof says.** For every call that keeps `requires`: the code reads only inside its slices
and its own tables, writes only inside the `&mut` slices and its stack bound, keeps the registers
that the calling convention protects, returns, and keeps `ensures`. A part of a `&mut` slice that
no clause mentions may hold anything afterwards. For a program the claim is
[another one](#system-calls).

When proving a function, `pel check` also checks the private helpers it calls.
`pel verify` checks that the submitted bytes satisfy the selected function's public contract.
Changing a private helper's contract in your local source can leave that claim unchanged.
To check the helper in your source, run `pel check FILE HELPER`.

`pel check` and `pel verify` print the claim, expanding `changes` into the bounds and
postconditions it adds. Below it
stand the definitions of all names in it, as the compiler resolved them, each from another file with
the name of that file. If two files give different things the same name, the one from the other file
is shown as `name_in_file`, also if the function needs only one of them. A contract page and
a C header can therefore change when a used file gets a definition with a name that another file
has: the name of a `spec fn` is part of the theorem, so the old page refuses the new proof, and
`struct Pair` becomes `struct Pair_in_sizes`. A contract that the compiler cannot read ends in an
error, never in a shorter claim.

### The length of a slice

**Every slice is shorter than 2^63 bytes.** This is a condition of every claim, as if it stood in
each `requires`. So for `end <= xs.len()` the sum `end + 1` cannot overflow, and neither can
`a.len() + b.len()`. The sum of three lengths can. **For a longer slice the claim says nothing, not
even that the call is safe.**

- A caller in Pel proves it at each call. For a slice, a part of one or an array there is nothing to
  write.
- A caller in C must keep to it. Compilers and `malloc` make no longer object, and Rust promises the
  same for its slices, so only a wrong length breaks it.
- A program built with `pel build` keeps to it: a room has at most 2^40 bytes, and the start code
  stops the program if the end of its arguments lies before their start. The start code is trusted,
  not proved.
- In `reference.thy` and in the policy of a declaration it reads `r 1 < 9223372036854775808` for a
  `&[u8]` and `r 1 * 8 < 9223372036854775808` for a `&[u64]`. A policy written by hand must have the
  condition too. Without it the policy asks for more than the claim says, and no proof of it is
  possible.

### Released elements

```rust
pub fn copy_until(out: &mut [u8], s: &[u8], x: u8) -> usize
    requires out.len() >= s.len()
    ensures result <= s.len(), forall i in 0..result: out[i] == s[i]
    releases out[result..s.len()]
```

After the return, the elements in `releases` may hold anything. The caller must write them before
it uses them. The compiler may write there although your code does not, for example a block of 16
bytes before it knows where the loop stops. A condition can stand in front:
`releases result == FAILED ==> out[0..out.len()]`. The clause stands behind `ensures`, takes parts
of `&mut` slices of numbers, and must not name an element that `ensures` speaks about.

**Secrets.** A released element can show data that the function has read, also data that your code
never copies. If the function reads secrets, leave the clause out, also in every helper that it
calls. A `cleared` function cannot have the clause.

**Without the clause.** If a contract says nothing about an element, the compiled code leaves in it
what your code leaves in it. This is a promise of the compiler and it is tested; it is not part of
the theorem. It is for the code of `pel build`, not for every image that `pel verify` accepts. To have it proved, say it in `ensures`. `pel check` names such elements under
"Not said" if it can.

The promise ends at two places. A helper with the clause may leave anything in its released
elements, and they can be elements of the function that calls it. `pel check` then says of each
element that the contract does not name that it may hold anything. And whoever has only a contract
file does not see the code, so nothing is promised about such elements; `pel verify` says so.

### Preconditions

A `requires` clause has the same form as an `ensures` clause. It can use
`forall`, `==>`, `&&`, `||`, `!` and specification functions. A clause has at
most one `forall`, at its start or after a `==>`: `a == 1 ==> forall j in 0..n:
s[j] == 0`. A `forall` can count several names: `forall r in 0..4, c in 0..n:
out[r * w + c] == 0`. Only one of them may have bounds that are not constants. The others are
written out, one condition for each value, and all of them stand for at most 256. The compiler finds an input that meets the preconditions of the selected
function and proves that it does. A precondition of the selected
function can name a recursive specification function if some input meets
it without a recursive step.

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
bytes is below 2^63.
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
as `ghosts_chosen`, and a caller in C must know that such a
value exists. An [example](#an-example-for-requires) can name ghosts too. It shows that one
start and one value fit together, not that every start has a value.

Each ghost must stand in an `ensures`. Not possible yet: a call from Pel, `with io`,
threads, `inline`, an interface file, ghost results, and a proof if other parameters are
narrower than `usize` or take more than eight words.

## Specification functions

Pel reserves `equal_slices`, `first_difference` and `first_difference_place`
for the definition and proof of byte slice equality. Choose other names
for specification functions, lemmas, rules and constant tables.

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
`if n == 0` and calls itself with `n - 1`. Reading past a slice
gives an unspecified value.

An `if a { b } else { c }` can also stand inside an expression, as in `n + if s[i] == 0 { 1 } else { 0 }`.
A `spec fn` with more than 64 cases can lose its value when another slice is written; each `==>`
doubles the cases, so split it into several functions.

The body of a `bool` is a condition with `&&`, `||`, `!`, `==>` and
`if a { b } else { c }`. Clauses take the same. All of them can stand in
parentheses.

A `spec fn` can return a struct, for example what a program knows after `n` bytes. The fields are
defined together, so each can use all fields of the step before:

```
struct State { inside: bool, count: usize }

spec fn after(s: &[u8], n: usize) -> State {
    if n == 0 { State { inside: false, count: 0 } }
    else {
        let t = after(s, n - 1);
        if s[n - 1] == b' ' { State { inside: false, ..t } }
        else { State { inside: true, count: if t.inside { t.count } else { t.count + 1 } } }
    }
}
```

`after(s, n).count` is one field, and `t == after(s, i)` says that every field is equal. The fields
are `usize`, `bool`, enums and structs of these; a struct inside counts with its own fields. `u8`
and other narrow types are refused, here and as the result of a `spec fn`, because the numbers of a
definition have no limit. All cases of all fields together are at most 64. In the
theorem it is one function with the number of the field as its last argument, from 0 in the order
of the declaration.

A declaration carries the specification functions it uses, so a recipient can accept another
implementation of the same contract. [checksum](../core/examples/checksum.pel) sums a slice, and
[quoted](../core/examples/quoted.pel) follows a state machine with escapes.

`assert` accepts the same clauses as an invariant, also several with commas between them:
`assert i <= n, forall j in 0..i: a[j] == 0;`. Each one is proved with those before it. After
an `if` or a loop, it states what every path into that point must establish. A `const` names
a number.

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
proved. `pel check` names such lemmas, because a false one would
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

The compiler proves that a specification function gives the same value
for two views with equal bytes in the part it reads. A read that depends on
a test, such as `if q >= 3 { s[q - 3] } else { 0 }`, must stay inside the
slice only where the test holds.
[strip](../core/examples/strip.pel) uses this to relate a hash of its output to
its input. A lemma can compare two slices, and `forall v in 0..256:`
before a call applies it to each `v`. [sort](../core/examples/sort.pel) proves
that the bytes are in order and that each value occurs as often as
before.

The body of a lemma can state a step with `assert C;`: it is proved there and known behind
it. The body can also use `if` and `else` to call other lemmas in separate
cases.

The compiler can refuse valid programs that are outside its limits, and a proof can fail for a
true statement.

### Predicates given by rules

"There is a way along these links" or "this is a finite tree" has no definition by counting
down. The body of a `spec fn` that returns `bool` can be a list of rules instead:

```pel
spec fn reached(next: &[u32], from: usize, x: usize) -> bool {
    rule start(next: &[u32], from: usize)
        ensures reached(next, from, from) == true;
    rule follow(next: &[u32], from: usize, x: usize)
        requires reached(next, from, x) == true, x < next.len()
        ensures reached(next, from, next[x]) == true;
}
```

`reached` holds where the rules give it in finitely many steps, and nowhere else. It is the
smallest predicate that meets the rules. So with rules for a leaf and for a fork, a fork that
is its own child is no tree. [reached](../core/examples/reached.pel) follows links, and
[tree](../core/examples/tree.pel) checks that every node of a table is the root of a finite tree.

A rule is used like a lemma: `follow(next, from, x);`. **Nothing is assumed.** Each rule is a
theorem about the smallest predicate, and `reference.thy` shows what the predicate means:

```text
define rules_reached (any_reached:...) = rule_start any_reached /\ rule_follow any_reached /\ contents_reached any_reached;
define spec_reached a0 a1 a2 a3 a4 = (if (!any_reached. rules_reached any_reached ==> (any_reached a0 a1 a2 a3 a4) = 1) then 1 else 0);
```

**Read the rules as part of the claim.** A rule that allows too much is not an error, it makes
the predicate hold in more places, and the claim says less. A rule holds for all numbers, also
those above 2^64, and for every content of the slices, not only for states that the program
reaches. So a rule must ask for everything that it needs.

- The conclusion of a rule is the predicate itself. In `requires` the predicate can stand
  alone, under `forall` and behind a condition, as in
  `forall j in 0..i: kind(a, j) == FACT ==> derived(a, j) == true`. The compiler refuses a rule
  that asks that the predicate does not hold, and names the line.
- A slice is an argument like a number: what counts is its content and its length. The compiler
  adds the rule `contents_...`, which says so. A write outside the slice changes nothing.
- A rule can take two slices, so it can lead from one state of the memory to the next. After a
  write inside the slice the program needs such a rule.
- **A rule that names a place in a slice has to ask that the place lies inside.** What lies
  outside is not part of the contents, so a fact about it stays true while the program
  changes it, and another rule can carry the changed place back inside. An early version of
  `derived` in [derive.pel](../core/examples/derive.pel) let a theorem be copied without
  asking for the bounds of the two stores. Three small functions copied a theorem outside,
  changed its statement there and copied it back, and it still counted as derived
  ([derived_outside.pel](../core/tests/derived_outside.pel)). Now the rule asks for
  `(i + 1) * 8 <= o.len()` and `m[e] * 8 <= a.len()`.
- Not possible yet: a proof by induction over the rules, such as "everything that is reached
  is below `n`"; two predicates that need each other; and the predicate in `requires` of the
  selected function.

## Stack frames

`stack N` after the result type lets the selected function and its helpers
use up to `N` bytes below the stack pointer. `N` is a multiple of 16.
Without this clause the image uses no stack.
[`pel build --library --infer-stack`](library.md#exporting-a-helper-that-needs-stack-space)
can write a standalone entry with its own explicit bound for an acyclic
function. The original source retains its meaning.

The bound is part of the public contract. The caller must provide an aligned
stack pointer and `N` readable and writable bytes below it that do not
overlap any slice. The image may leave any values in those bytes. The contract
covers all other memory as before. A [contract file](#contract-files) may allow more
than its implementation uses.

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
  must repeat the facts that are still needed. An array holds at most
  32768 bytes and one frame 36864. All of a frame but its largest array must fit into
  4080 bytes. Each array must lie within the first twelve words of its function,
  after its parameters. Slices and arrays take two words each.
- Two functions cannot call each other in turn.

[descent](../core/examples/descent.pel) checks a JSON text by recursive descent. The
proof covers memory safety, termination and stack use. The contract does not
say which texts are valid. A native test compares its answers with
[json](../core/examples/json.pel).

[cover](../core/examples/cover.pel) walks a table of terms with two recursive
functions. Its contract gives the exact answer: every type variable of one
term occurs in another. It follows at most 200 levels.

## Contract files

A contract file (`.peli`) is the page that somebody keeps who gets the code: the head of
one function, ended by `;`, and the `spec fn`, `const`, `enum`, `struct` and `layout` that it
names. `pel check FILE FUNCTION --write-contract NAME.peli` writes one out of a source.
`pel check FILE FUNCTION --contract NAME.peli` proves a function against one.

```
const LETTERS: [u8; 4] = b"abcd";

fn letter(n: usize) -> usize
    requires n < 4
    ensures result == LETTERS[n];
```

- The page speaks to the caller. It says nothing about how the code does its work, so each
  code that keeps it is accepted: with a table or without, with vectors, helpers or stack.
- **Stack.** Without a word about it, the caller provides 4096 bytes below an aligned
  stack pointer, and the code may use them. Code that needs more is refused until the page
  says `stack N`. Code that needs less, or none, is always accepted. What the code leaves in
  these bytes is not said, so secrets may stay there. `stack 0` means that the code has no
  right to any byte below the stack pointer.
- **Registers.** The code may change `x0` to `x17`, the flags, `v0` to `v7` and `v16` to `v31`.
  At the return `x19` to `x30`, the stack pointer and all 16 bytes of each of `v8` to `v15` hold
  what they held at the first instruction of the function. The code never names `x18`; macOS may
  change it at any time. The result is in `x0`, a second one in `x1`.
- **Signals.** The contract also holds if signal handlers run on the same stack
  [during the call](#what-the-system-may-change-during-a-call). `pel verify` takes a package of
  [other tools](../core/check/README.md) only with `stack 0`.
- The caller must be able to read the machine code itself, because its tables lie there.
- At most two result words. A constant must not have the name of a parameter or of the result.
- The name of the function and the names of the parameters do not matter. The order of the
  clauses and the text of each `spec fn` do.
- `pel verify` also takes a proof that [other tools](../core/check/README.md) wrote, for machine
  code of any compiler.
- Not possible yet: `with io`, `together`, `cleared`.
- A caller that is [proved apart](../core/README.md#calling-another-function) accepts only
  code without stack and tables, unless its contract names the exact bound.

### What the system may change during a call

Between two instructions the system may run other code, such as a signal handler or another
process. The claim takes these things as fixed:

| | macOS | Linux |
| --- | --- | --- |
| flags, `x16`, `x17`, `v7`, `v31`, `FPCR` | fixed, tested | fixed, tested |
| the other registers without `x18` | trusted, not tested | trusted, not tested |
| `x18` | **changes at any time**, tested, so no proof can use it | fixed, tested |
| memory below the stack pointer | a handler changes it from 136 bytes below on, tested | from 8 bytes below on, tested |

The tests ran on an M4 Pro and on Linux 7.0, with more than 11,000 signals and a handler that
changes these registers itself. They show what happened there, they are no proof.

In the model an instruction that names `x18` has no meaning, so code that uses it has no proof.
Two other things go wrong when a handler runs on the same stack:

- Code that moves the stack pointer above its start value, or into a slice, for a while: a
  signal handler then writes over memory of the caller or over the slice.
- Code that reads bytes below the stack pointer, or moves it down again to read what it left
  there: a handler may have changed them.

**So the claim covers signals.** It does for every contract file, and for every function with a
`stack` clause. Its word is `covered`, with the `N` of `stack N`, 4096 without a clause in a
contract file, and 0 for `stack 0`:

- Before each instruction all bytes from any address `lo` up to the stack pointer of that moment
  may get new values. The values are chosen before the call.
- The stack pointer is never above its first value and never more than `N` bytes below it.
- The caller gives the code no right to bytes from `lo` up to the `N` bytes. So no slice lies
  there. `lo` is at least `N` bytes below the first stack pointer.
- Whatever the values are, the code comes to its return address, and the contract holds there.
- Memory between `lo` and the first stack pointer is left out of the result, because a handler
  may have written there last.

This contains the call without any handler: the theorem `covered_quiet` in
[page.thy](../core/proof/calm/page.thy) says so.

It takes the fixed things in the table above as given. Three kinds of functions do not have this
claim yet, and `pel` names it under *Not said*: `cleared`, `with io` and threads. What `cleared`
promises cannot hold for the bytes of a handler. A function without a `stack` clause that is
proved without a contract file does not have it either: its code uses no stack, but its claim
does not speak of signals.

With `stack 0` no word of the code may be an instruction that moves the stack pointer. The proof
needs it, and `pel verify` says so before it reads the proof. In a package of other tools it also
refuses each word that names `x18`. Both look at tables too, where such a word does no harm. A
table of random numbers often has one: then leave `stack 0` out. The checkers have the option
`--still` for it.

Besides that:

- The caller promises that no handler and no thread changes the slices, the code or the right
  to use them during the call.
- No handler changes the registers that the system saved for the interrupted code (`ucontext`).
- *It always returns* means: if each handler returns. One that calls `longjmp` or ends the
  process stops the call.
- A handler on the same stack needs its own room below the bytes of the contract.

## Code from another compiler

`pel check` can prove the machine code that a C or Rust compiler made. You write the same function
in Pel, with its contract, and name the object file:

```sh
cc -O2 -fno-vectorize -fno-slp-vectorize -fno-unroll-loops -c search.c
pel check search.pel lower_bound --code search.o --contract search.peli --out proof
pel verify proof search.peli --program app
```

The proof says that the bytes in `search.o` keep the contract. To find the proof, `pel` follows
the machine code and the Pel source together. Whoever gets the proof needs neither the source
nor trust in the compiler that made the code. `FILE.o` can also be a
library (`.a`) or a finished program with a table of names. Without the name of a function every public one
of the source is looked up in it and proved, so one line checks a whole library in your build. The claim is always the one of a [contract file](#contract-files), also
without `--contract`. For Rust, mark the function `#[no_mangle] pub extern "C"`.

A walk from a C file to the check of the recipient, with the messages: [proving your C function](c.md).

Rust tests each index and calls a function that never returns if it is too large. Such calls stand behind the last
return. They are not proved: a call that keeps `requires` never gets there, and the claim is about the bytes before them.
`pel verify --program` then says how many bytes of the function are not proved. With `--json` that is `behind`, next to
`name`: a script that finds `behind` has not got a function that is exactly the proved code.
`panic = "abort"` does not change that, and `get_unchecked` is not needed.

**From the contract alone.** Code without loops, or with loops of a fixed number of turns, needs no Pel body. Write only the contract file and check the object file
against it:

```sh
pel check most.peli --code search.o --out proof
pel verify proof most.peli
```

If the file has several contracts, each function is checked by itself, and names after the file choose some of them.
`--out` takes a file with one contract.

The number of turns is fixed if the code counts to a number, as in `for (i = 0; i < 16; i++)`, not to a length that the caller
passes. Each turn is checked by itself, up to 256 jumps in all, so a loop may also leave early. Any other loop still needs the
Pel source, and `pel check` says so. Vectors in a loop are not read yet.

The usual ways to read and write numbers in bytes are followed in both orders, also where the compiler makes one load with
`rev` of them. So is a comparison without a branch, as in `d |= a[i] ^ b[i]` and then `d == 0` or `(d - 1) >> 8`. The contract
may name the bytes one by one: `result == s[3] + 256 * s[2] + 65536 * s[1] + 16777216 * s[0]`. A small set of numbers kept in the bits
of one number is followed too, written as `(1 << k) & SET` or as `(SET >> k) & 1`.

**What the two must have in common.** The code branches where the source branches, writes memory in
the same order, and turns its loops as often. It may use a pointer that moves instead of an
index, count down instead of up, test at the end of a loop, do the first turn before the loop, choose without a branch, and use every
usual form of integer instructions.

Vector instructions are read outside of loops: loads and stores of 8 and 16 bytes, also with a pointer that moves, the
usual instructions on integer lanes of 8 and 16 bytes, constants such as `movi`, loads of several registers at once
(`ld1`, `ld2`, `ld4`), sums and products into lanes of twice the size, and sums into lanes of half the size (`addhn`).
`ld3` and stores of several registers are not read yet. By default a written slice must be apart from
every other slice, so a test for overlap at the start needs no counterpart in the source.
See also [slices that may be the same memory](#slices-that-may-be-the-same-memory).

If your compiler gets `-g`, a message begins with the line of the C or Rust source, as compilers write it
(`text.c:41: error: ...`), so editors and build servers find it. Finished programs of macOS do not hold these lines.
A file for link time optimisation (`-flto`) is refused: its machine code is only made by the linker. Give the finished
program instead.

`pel check` ends with 0 if everything is proved, with 1 if something is not, and with 2 if nothing could be checked,
because of a missing file, an unknown name or code for another processor. The other commands do the same.

Not yet, and `pel check` says at which byte it stopped:

- vectors in a loop, and loops that do several turns at once
- floating point, `ld3` and stores of several vectors at once
- calls, registers from `x18` on and references to constants that the linker has yet to place

The code may keep values on its stack, up to 4096 bytes, or as many as `stack N` allows. It lowers `sp` with its first
word, raises it before each return, and reads and writes numbers of 32 or 64 bits there.

### Arguments and results in C

Returning three to eight words in registers is a Pel calling convention.
For a function with that many result words, `pel build --library` writes
an object without a C header. If a header already exists beside the
requested object, the build refuses to replace either file. For a C caller,
use a wrapper that writes the extra values to a buffer supplied by the caller.

Check the contract against your C prototype. `pel check --code` uses the types in the contract.
It accepts at most eight argument words. A slice such as `&[u8]` stands for two arguments,
a pointer and a length. A C array parameter is a pointer. Write `&[u8; 32]` for a pointer to
32 bytes, for example.

For a struct or array passed by value or returned as a result, the compiler resolves array
lengths and counts each field and element, including nested ones. Each `bool` and each enum
counts as one number. The value must be one number or two numbers of which at least one
is 64 bits wide. The same rule applies to a pair of results. A vector cannot be an argument
or a result. An argument passed by value cannot contain an
`i8`, `i16` or `i32`, because C can leave the upper bits of the register unspecified.

`pel verify` checks the proof against your copy of the contract or source. A proof for a Pel
function can use a different calling convention from C. In that case the text can show where
Pel expects each value. The JSON receipt omits those notes. Even with `--program`, you must
check that the caller follows the same convention and meets the preconditions.

### Constants beside the code

A compiler puts tables, and constants for vectors, beside the code. An object file does not say yet where they are, so
link it first, by itself, into a library:

```
cc -shared -o table.so table.o
pel check hex.peli --code table.so --out hex
pel verify hex hex.peli --program table.so
```

The tool finds the bytes that the code reads, and prints them with the claim. The claim holds only where they keep their
place beside the code and nothing writes them. So `pel verify` needs the file with `--program` and looks there: same
place, same bytes, in a part that the system loads without the right to write. Constants in a part that the loader
changes, as addresses in a table, are refused. The files for Linux were only read on macOS so far, nobody has run this on Linux.

### Slices that may be the same memory

A contract asks that a `&mut` slice overlaps no other slice. C code is often called with one memory for both, as in
`fe_add(h, h, g)`. For that, write a line between the result and `requires`:

```
fn fe_add(h: &mut [u32; 10], f: &[u32; 10], g: &[u32; 10]) -> usize
    same or apart h, f
    same or apart h, g
    ensures forall i in 0..10: h[i] == (old(f[i]) + old(g[i])) & 4294967295;
```

The claim then holds for both cases: `h` and `f` are the same memory, or they do not overlap. A part of `h` that is also
a part of `f` stays excluded. In `ensures`, write `old(f[i])`: after the call `f[i]` may be the new value, so a plain
`f[i]` is refused.

One of the two is written, the other only read, both have the same element type and the same length in the type. Two such
lines are the most. Today this works for code without a loop. `pel check --code` prints a note where the line could stand.

### A place as a number

A C function may hand back a pointer or store one. In `ensures`, `address(s)` is the pointer that the caller gave for `s`,
as a number of type `u64`:

```
fn skip(s: &[u8], i: usize) -> u64
    requires i <= s.len()
    ensures result == address(s) + i;

fn init(p: &mut [Span; 1], s: &[u8]) -> usize
    ensures p[0].begin == address(s), p[0].end == address(s) + s.len();
```

A result that may be null is `result == 0`. The addresses of two slices can only be compared with `==` and `!=`, since C
does not say which one comes first. A pointer that the function only stores or compares, and never follows, needs no
slice: write `p: u64`.

### Narrow arguments on macOS

A C compiler for macOS extends an argument of 8 or 16 bits to 32 bits before the call, and the called code may use that.
On Linux it may not. `pel check --code` first looks for a proof that holds everywhere. If there is none and the object
file is one for macOS, it takes the rule into the claim and prints it:

```
for macOS only: the caller has extended c, a C 'char', to 32 bits with zeros or with copies of its sign, as compilers for macOS do
```

A contract file needs a word for it, between the result and `requires`:

```
fn is_line_end(c: u8) -> bool
    macos c: char
    ensures result == true ==> c == 10 || c == 13, result == false ==> c != 10 && c != 13;
```

`char` and `signed char` stand for `u8`, `short` for `u16`: the proof holds for zeros and for copies of the sign.
With `unsigned char`, `unsigned short` and `bool` it holds for zeros. Take the type of the C function: a caller for a
`char` does not pass zeros. Without a line `pel check` tries `char` and `short` first and then the unsigned types, and says which it used.
`pel check --write-contract` writes the line itself.

The same file serves the code for Linux. There the line means nothing, and the claim does not contain it. `pel verify`
prints the sentence when the proof needs it, and then refuses a `--program` that is not for macOS.

## Clearing what a call leaves behind

A function that works with a key leaves copies behind: in registers, and in the
part of the stack that it used. With `cleared` after the stack bound, the code writes
zeros to all of them before it returns:

```
pub fn hmac_sha256(out: &mut [u8], key: &[u8], text: &[u8]) -> Hkdf
    stack 896 cleared
```

This is a sentence of the public contract, and the proof covers it. At the return, if no
signal handler ran on this stack,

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
  writes a core dump,
- signals. A handler writes a copy of the registers below the stack pointer, possibly
  deeper than `N` bytes, and also after the zeros were written,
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
functions of [chacha](../core/examples/chacha.pel), [curve](../core/examples/curve.pel),
[ed25519](../core/examples/ed25519.pel) and [tls](../core/examples/tls.pel) are marked, but have no
proof yet. For them a check follows the secrets through the machine code and finds
none left.

### Help that is not needed

Asserts, invariants and lemmas pile up while you look for a proof. This finds what can go:

```sh
pel check largest.pel --unneeded
```

It takes out one piece at a time: an `assert`, a clause of an `invariant`, a `snapshot`, a call of a
lemma, an `induction`, a clause of a lemma or of a private function that others call. It then proves
what depends on it. In the end it proves the file without all the listed pieces together, for the same
machine code. The file itself is not changed.

Public functions and functions that nobody calls keep their contracts: these are the claim of the file.
The output names them first, for example `kept as the claim: validate, 3 ensures`. If there is no such
contract, it says that there is nothing to keep; the proof then shows only that the code is safe.

- It stops after 60 seconds, or after `--seconds N`, and prints what is known by then. A program of 300
  lines can need two or three minutes for everything. `--jobs N` limits how many proofs run at once.
- A piece that is not listed may still be superfluous: a trial that takes much longer than the
  proof itself counts as failed.
- A line that the proof does not need can still help a reader. And without it a later proof can take longer.
- It can also help you find a mistake. If a function breaks and the contract of its helper is gone, the first
  message may name the helper, although the helper is right.

## The words of a claim

`pel check FILE FUNCTION --out FOLDER` writes `reference.thy`, the exact statement that is proved, in
the notation of the checker. `request image` is the whole claim. These words come from
[target.thy](../core/proof/target.thy):

| Word | Meaning |
| --- | --- |
| `r 0`, `r 1`, ... | the registers at entry; a slice is an address and a number of elements |
| `h x` | the byte at address `x` |
| `R x`, `W x` | the code may read, or write, address `x` |
| `permits R base n` | the `n` bytes from `base` on may be read; with `W` written |
| `ordinary base n h` | these addresses do not pass the end of the address space, and hold bytes |
| `separate p n q m` | the two ranges have no byte in common |
| `admitted` | the conditions at entry: your `requires` and the lines above |
| `expected` | what holds at the end: your `ensures` |
| `observed t k r v m` | in state `t` the function has returned with result `v` and memory `m`, and registers from `x<k>` on are unchanged, except those that every call may change |
| `conforms admitted expected image` | for every memory and all registers: if `image` is loaded, not writable, and `admitted` holds, the code runs only its own instructions, reads only in `R`, writes only in `W`, and reaches a state for which `expected` holds |
| `conforms_io` | the same for a program: every call is an allowed one, and between two calls it always gets on |
| `WORD`, `UPDATE f a b` | 2^64; `f` with the value `b` at `a` |

`--python` lets a second checker look at the same proof. It is written in Python, shares no code with
the first one and is slower. `pel check` then names both.

A sender's file is not needed to know the claim: `pel verify` builds it again from your own copy of
the contract or the source.

## System calls

A function that acts on the system says so with `with io`:

```pel
fn load(file: usize, room: &mut [u8]) -> (usize, error) with io
```

A function without `with io` cannot call one that has it. So pure functions
stay pure, and a reader sees the difference in the signature.

`pel check` proves such programs on Linux and on macOS. The proof covers the
bytes of the program, with the call instructions in them. It says, for every
sequence of answers that the contracts of the calls allow:

- The program makes only calls that the system file lists, with arguments that
  satisfy their `requires`. If it names `io` and makes no call at all, its claim
  still allows one: the shortest that the file declares, `close`.
- It always reaches its next call or its end. It never faults or runs forever
  between two calls.
- When it returns, its own `ensures` holds.

A `stack` bound works as for other functions: the program uses at most that many
bytes below its entry stack pointer.

It does not say that the program ends if the kernel answers forever, for
example with interruptions.

`pel check` also proves that the contracts of the calls fit together: every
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
it, or drops the result of an `io` function. This covers the system calls themselves. If a function of Pel
such as `write_all` returns the error, only a contract shows that a caller looks at it. The caller must handle short
reads, short writes and interrupted calls. [json_check](../core/examples/json_check.pel)
shows such loops.

### The calls and their contracts

[system/linux.pel](../core/system/linux.pel) and [system/macos.pel](../core/system/macos.pel) hold the
exact contracts, one page each. Every call gives `(value, error)`. If the error is not 0, the value
is 0.

| Call | Value | Its contract also says |
| --- | --- | --- |
| `open_read(path)`, `open_write(path)`, `create(path)` | descriptor below 2^32 | the path ends with a zero byte; `open_write` does not create, `create` needs a new name |
| `open_named(path)` | the same as `open_read`, and `io` notes the name | see [which files were read](#which-files-were-read) |
| `read(file, buf)` | bytes read, at most `buf.len()` | the bytes behind them stay; 0 without an error is the end if `buf` has room |
| `write(file, buf)` | bytes written, at most `buf.len()` | |
| `read_at(file, buf, at)`, `write_at(file, buf, at)` | the same, at place `at` | |
| `file_size(file)` | size in bytes | |
| `cut(file, size)`, `sync(file)`, `sync_data(file)`, `lock(file)`, `close(file)` | | `io.dirty` for the first three |
| `rename(from, to)`, `remove(path)` | | paths end with a zero byte |
| `socket()`, `bind`, `listen`, `accept`, `receive`, `send`, `wait`, `events` | | see the files, and [serve.pel](../core/examples/serve.pel) for their use |
| `real_time(out)`, `random(out)` | | |

`INPUT`, `OUTPUT` and `ERRORS` are the descriptors 0, 1 and 2. `INTERRUPTED`, `AGAIN` and `MISSING`
are numbers of errors. A path from the command line already ends with its zero byte:
`args[from..to + 1]`.

### Temporary page allocations

Use `pages` when a buffer's size depends on the input. The slice belongs to
the function that requests it. Its elements start at zero. Here each ID
has one byte. The function returns the index of the first repeated ID, or
`ids.len()` if every ID is unique. An ID outside the table gives error 22.

```pel
fn first_repeat(ids: &[u32], limit: usize) -> (usize, error) with io {
    let mut seen: [u8] = pages(limit)?;
    for i in 0..ids.len() {
        let id = ids[i];
        if id >= limit { return (0, 22); }
        if seen[id] != 0 { return (i, 0); }
        seen[id] = 1;
    }
    return (ids.len(), 0);
}
```

Group the declarations at the start of a nonrecursive helper, after any
fixed stack arrays. The argument counts elements. Use a constant, a `usize`
parameter, or the length of an input slice or earlier page allocation.
The element type must be an integer. The helper returns `error` or
`(usize, error)`. A helper can request up to twenty temporary slices,
separately from the input and local array limits. The program entry
needs `with io` and a stack bound.

The helper reserves three stack words for its return address and results,
one for each input word and one for each temporary slice address. The
compiler also counts spills and fixed arrays in the stack bound. For example,
six input words and seven temporary slices use 128 bytes before spills and
arrays. The mapped data itself lives outside the stack.

A nonempty slice uses a private anonymous mapping. An empty slice makes
no system call. The helper can lend the slice to another function. It
cannot return it. On return, including an early return through `?`, Pel
tries to release each mapping in reverse order. If an allocation fails,
Pel releases the earlier ones and skips the body. The first error wins.
If allocation or release alone fails, the numeric result is zero and the
other result is the system error. A request for at least 2^63 bytes fails
with error 12 without calling the system to map that slice.

[Sorting lines](programs/sort_lines.md) uses buffers sized by the file
and its line count. `pel build` supports `pages` on Linux and macOS.

To check an allocation in its linked helper, build with `--locate NAME`
and use [`pel check --pages NAME --program FILE`](../core/README.md#checking-a-page-allocation-in-the-executable).
The result distinguishes checked blocks from an entry-to-return proof
conditional on a body contract. Add `--definition` to check the body
too. This requires a single status result and a body whose result can
be derived from the incoming words without accessing the mapped data.
The check applies to the named helper. Verification of the enclosing
program remains open.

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

On success, `let x = first(s)?;` binds the results that precede the error.
If the error is nonzero, the function starts to return it. Other
results are zero for numbers, `false` for a `bool`, the first name of
an `enum` and the empty range `[..0]` of the declared input for a
borrowed slice. In this example the statement stands for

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

### Leaving a block

`defer` schedules a call for the end of the current block. For example,
a function that has opened a file can arrange to close it before the
first read.

```pel
defer close_wanted(file)?;
let size = read_some(file, room)?;
```

The arguments are evaluated when execution reaches `defer`. A number is
saved with its current value. A slice keeps its place and length. The
deferred call sees its contents at the time of the call. The usual rules
for overlapping slices apply.

Calls run in reverse order of registration. A `return` evaluates its
results first, then runs the calls in each block it leaves, starting with
the innermost one. The same rule applies to an early return through `?`.
A `break` or `continue` leaves the blocks inside the loop. Each iteration
starts with a new set of calls.

Use `defer f(args);` for a helper whose results can be discarded.
Use `defer f(args)?;` when the last result is an `error`. The enclosing
function must then also end its results with `error`. All scheduled calls
still run if one fails. An error already being returned takes precedence.
Otherwise the first failure returns its error with the usual defaults for
the other results. A failure on the way out of an inner block also runs
the calls in the outer blocks before returning.

[cat](../core/examples/cat.pel) uses this rule to close each input on
success and on read or write failure. It makes no guarantee that a close
reported as failed actually released the file.

### Owning a resource

An owner is responsible for a resource until it passes that responsibility
on. The compiler checks each path out of a block, including an early exit
through `?`. The names below come from [streams](../core/lib/streams.pel).

```pel
let file = input_file(path)?;
defer close_input(file)?;
let size = read_block(file, room)?;
```

A successful `input_file` returns an `own InputFile`. The caller can use the
file until the deferred close runs. If opening the file fails, there is
nothing to close. If reading fails, the close still runs.

| Parameter | What happens at a call |
| --- | --- |
| `borrow T` | The caller keeps the resource. A returned slice that uses the borrow cannot outlive it. |
| `own T` | The callee must dispose of the resource or pass it on. |
| `consume T` | This call ends the caller's responsibility, even when the call reports an error. |

An owner has an immutable binding. `let next = file;` moves the file, so
the old name and any views that depend on it can no longer be used.
Passing a resource to two consumers in one call is an error. Branches that
meet again must agree on which owners remain. Each iteration must leave
the owners from outside its loop as it found them.

Use a named struct with word, boolean or enum fields. An `own T` result
gives the caller an owner. When the last result is an error, use `?` or
bind the error and leave on failure immediately with
`if code != 0 { ... }`. Only the successful path has an owner. A call
can lend views and transfer an owner together. For example, after
`let (message, token) = acquire(s, at)?;` the caller can read the
message and must account for the token. See the [complete example](../core/tests/borrowed_token.pel).

The qualifiers add no fields to a value. A program can still copy a
numeric field, and a function that returns an owner can construct one
from ordinary numbers. The compiler checks how bindings are used.
The contract of a resource operation must say what the operation does.
For instance, a `consume` parameter alone says nothing about the effect
of a failed close.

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

[json_check](../core/examples/json_check.pel) has a complete contract of this kind:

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
which file was read. The next section shows how a contract can say it.

### Which files were read

A second part of the history says which files a program opened and whether it read them to the end:

```pel
system io {
    names: [u8], named: usize, reader: usize,
}
```

- `io.names` is what the caller wishes: the names of the files, each with its zero byte, one after the
  other. No call changes it.
- `io.named` counts the bytes of the names that were opened with `open_named`.
- `io.reader` is 0 if no file is being read, `file + 1` while `file` is read, and `file + 1 + READER_DONE` after a
  `read` found its end. `close` then makes it 0 again.
- In every other case `io.reader` becomes `READER_LOST`, and nothing leads back: another name than the
  wished one, a file opened before the last one was read to its end and closed, a `read` from another file, a `read` that
  failed, `file_size` on this file, because it moves to the end, or `close` before the end.

So a contract can say: if the result is 0 and the wish is the arguments, then all of them were opened in this order, each
was read to its end, and `io.input` holds these bytes and no others. [cat](../core/examples/cat.pel) does:

```pel
    ensures result == 0 && names_missed(io.names, 0, args[after_name(args, args.len())..args.len()], args.len() - after_name(args, args.len())) == 0
            ==> io.reader == 0 && io.named == args.len() - after_name(args, args.len()),
```

`names_missed` is 0 if the names are the wished ones, and `after_name` is the place behind the name of the program.
The first line is a condition only on the wish. It does not limit what the kernel answers.

[named.pel](../core/lib/named.pel) has the loops and lemmas for it: `open_wanted`, `close_wanted`, `load_wanted`,
`name_end` and `name_wanted`. `read_all`, `read_some` and `write_all` of `files` keep `io.reader` right.

A program has this part of the history only if the contract of its public function names one of the
three. Otherwise each clause, `assert` and call of a lemma that names one is left out, and its proof does not change.
This also holds for your own invariants and `assert` lines: without the names in the contract Pel does not check them and does
not say so. Any other statement that names one, such as a call with a ghost argument, is refused.

Not said: which file the kernel finds under a name, whether somebody changes it meanwhile (the program itself can:
after `open_named` a `create` with the same name empties the file, and the next `read` finds its end), and where in `io.input`
one file ends and the next begins. `read_at` and `receive` bring in bytes that `io` does not count.

### Loops, files and commands

`loop { ... }` repeats until `break` or `return`. It has no measure, so every
round must make a system call. The compiler refuses a round that can make none.
It fits calls that can be interrupted without end, and servers. A `while` loop
whose every round makes a system call needs no other progress either.

[system/linux.pel](../core/system/linux.pel) and [system/macos.pel](../core/system/macos.pel)
declare the same functions for both kernels. A program says `use system;`.
The builder supplies the right file and writes a command:

```sh
pel build core/examples/json_check.pel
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

Linux also accepts a command with just one `&mut [u8]` parameter. Give its
name and byte count explicitly with `--room NAME=BYTES`, from 1 through
4294967295. The loader supplies a separate zero-filled writable segment.
The function gets the slice and no command line. The builder checks the
entry requirements against that length and initial contents. This form
does not support runtime checks.

Save this one-read command as `relay.pel`. It returns 1 for a read error,
2 for a write error and 3 for a short write.

```pel
use system;

pub fn relay(packet: &mut [u8]) -> usize with io
    requires packet.len() > 0
{
    let (n, error) = read(INPUT, packet);
    if error != 0 { return 1; }
    let (m, failed) = write(OUTPUT, packet[0..n]);
    if failed != 0 { return 2; }
    if m != n { return 3; }
    return 0;
}
```

```sh
pel build relay.pel relay --system linux --room packet=4096 -o relay
pel check relay.pel relay --process --program relay --out proof
pel verify proof relay.pel relay --process --program relay --python
```

On Linux ARM64, `printf hello | ./relay` writes `hello` if both calls
complete the requested transfers. [The process proof](../core/author/events.md#linux-program-entry)
covers the executable from its entry to the request to exit. It assumes
the specified ELF loading and returning calls under the selected
system rules. It includes error and short-transfer paths.

A program that handles its input piece by piece says in the invariant of its `loop` how far it is. This
one writes what it reads, and its contract says so:

```pel
use files;
use system;

pub fn passes(args: &[u8], room: &mut [u8]) -> usize with io
    requires room.len() == 4096, io.got == 0, io.sent == 0
    ensures result == 0 ==> io.ended == 1 && io.sent == io.got,
        forall j in 0..io.got: result == 0 ==> io.output[j] == io.input[j]
{
    loop
        invariant io.sent == io.got,
            io.got > 0 ==> io.got <= io.input.len() && io.got <= io.output.len(),
            forall j in 0..io.got: io.output[j] == io.input[j]
    {
        let (n, error) = read_some(INPUT, room);
        if error != 0 { return 1; }
        if n == 0 { return 0; }
        if write_all(OUTPUT, room[0..n]) != 0 { return 2; }
    }
}
```

`io.input[0..io.got]` is everything read so far, and `io.output[0..io.sent]` everything written.

Often a program must also remember something from one piece to the next. [uncomment](../core/examples/uncomment.pel)
leaves out everything from `#` to the end of the line, and such a comment can go over the end of a piece. Its
steps fit every filter of this kind:

- **The state as a definition.** `within(start, s, n)` says whether the place after `n` bytes lies in a comment, if
  the bytes begin in the state `start`. The function for one piece takes `start` and returns the state at its end.
- **Where a byte goes.** `kept(start, s, j)` counts the bytes before `j` that stay, so `out[kept(start, s, j)] == s[j]`
  is the place of byte `j`.
- **A piece goes on where the whole input is.** The state and the count over the piece, added to those over the input
  before it, are those over all the input. The compiler finds and proves this itself.
- **What was written is still right.** After `write_all` the lemma `written` carries the statement about the piece over
  to `io.input` and `io.output`.

The loop then needs only the state, the count and the statement about all bytes so far as invariants. If you say
the invariant about `out` with a name, such as `placed(..)`, instead of the whole expression, it is easier to prove.

### What is assumed about the system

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

## The library

The functions in [core/lib](../core/lib) have contracts. Your program proves
the ones it calls along with its own code.

| `use arena;` | Borrow space in a slice supplied by the caller. Counts are in elements. |
| --- | --- |
| `reserve[T](s, used, count)` | Returns a writable slice, the next position and an error. Requires `used <= s.len()`. |
| `take[T](s, count)` | Returns a writable prefix and an error. |

`reserve` lends `s[used..used + count]` and advances the position by
`count`. If the request exceeds the remaining space, it returns an empty
range at `used`, the original position and error 1. A request for zero
elements succeeds even at the end. If the prefix would be too long,
`take` returns the empty prefix and error 1. Both helpers leave the
contents untouched. Pass the new position to the next reservation.

```
let (mut slot, next) = reserve[u32](items, used, 1)?;
slot[0] = value;
return (next, 0);
```

The `?` here returns `(0, error)` on failure. To keep the previous
position, bind the error and return `(next, error)` explicitly.
[Appending a log record](../core/examples/append_note.pel) uses this
form. It reserves the header, key and value together, before the first
write. If the record does not fit, the position and all bytes stay the same.

| `use slab;` | Allocate fixed-size blocks in caller-supplied storage. |
| --- | --- |
| `acquire(state)` | Takes the first free slot. Returns an `own Ticket` and error 0, or a slot equal to `state.len()`, stamp 0 and error 1. |
| `live(state, slot, stamp)` | Checks the slot and its generation. Use `current(state, ticket)` in contracts. |
| `loan[T](space, state, width, ticket)` | Lends the slot as a writable slice and returns error 0. An invalid ticket gets an empty prefix and error 1. |
| `release(state, ticket)` | Consumes the ticket and advances its generation. Returns error 1 on a stale or invalid ticket. |
| `publish(ticket)` | Consumes the local owner and returns the slot and stamp for storage outside the function. The slot remains allocated. |

Start with one zeroed `u64` per slot in `state`. Choose a positive `width`
in elements. The blocks must fit in `space`. Keep the same storage,
width and state together. Only change the state through `acquire` and
`release`. Releasing a slot leaves its contents in place.
Initialize a block before reading it.

```
let ticket = acquire(state)?;
defer release(state, ticket)?;
let mut block = loan[u32](space, state, width, ticket)?;
block[0] = value;
```

A `Ticket` is a pair of ordinary integers, `slot` and `stamp`. The stamp
changes on reuse. A slot retires after its last generation so an old
ticket cannot become live again. Failed operations leave both slices
unchanged. The check only compares a ticket with the supplied state.
Different pools can issue equal tickets. Anyone with the two integers
and access to the state can reconstruct the ticket at a boundary that
accepts an owner, so keep them private when that matters.

[Record slots](../core/examples/record_slots.pel) stores a key, value
and timestamp in a block. `insert_note` returns the slot and stamp,
or the number of slots and stamp 0 if the record does not fit or all
slots are busy or retired. A failed insert leaves every byte and
generation unchanged. `find_note` checks the ticket before reading
the block and returns `Different` for a stale ticket or another key.
`discard_note` releases the slot. It does not erase the bytes.

```sh
pel check core/examples/record_slots.pel
```

| `use sequence;` | The first `size` elements of `items` are in use. Pass the new size to the next call. |
| --- | --- |
| `push[T](items, size, value)` | Appends a value and returns the new size. If full, leaves the slice and size unchanged. |
| `pop[T](items, size)` | Returns the smaller size and the last value. Requires a nonempty sequence. |
| `compact[T](items, from, end)` | Moves `items[from..end]` to the front, returns `end - from` and leaves the rest of the slice unchanged. Requires `from <= end <= items.len()`. |
| `swap_remove[T](items, size, at)` | Replaces the element at `at` with the last one. Returns the smaller size and the removed value. Requires `at < size`. |

[Log indexing](../core/examples/log_index.pel) appends offsets and record
kinds to two slices of different widths. It stops at the first bad frame
or when either slice fills up.

| `use files;` | |
| --- | --- |
| `argument(args, n)` | the borders `(from, to)` of argument `n`, counted from 1; `to` is `args.len()` if there is none. 0 is the name of the program |
| `zeros(s, n)` | for contracts: how many of the first `n` bytes are 0. Argument `n` begins where this is `n` |
| `read_all(file, room)` | `(size, error)`, reads to the end or until `room` is full |
| `read_some(file, room)` | `(size, error)`, one read, repeated only if interrupted; 0 without an error is the end of the file |
| `write_all(file, text)` | `error`; `STUCK` if the kernel takes no more bytes |
| `read_from(file, room, at)`, `write_to(file, text, at)` | `error`, exactly the whole slice at place `at` |
| `open_input(path)`, `open_both(path)` | `(file, error)` for reading, or reading and writing |
| `cut_file`, `sync_file`, `sync_bytes`, `sync_folder` | `error`, repeated if interrupted |

| `use named;` | for programs that say [which files they read](#which-files-were-read) |
| --- | --- |
| `open_wanted(path)`, `close_wanted(file)` | `(file, error)` and `error`: open the next wished file, and close it after its end |
| `load_wanted(path, room)` | `(size, error)`: opens the next wished file, reads all of it and closes it; `TOO_LARGE` if `room` cannot hold it |
| `first_name(args)`, `name_end(args, from)` | the place behind the name of the program, and the zero byte of the name that begins at `from` |
| `after_name(args, n)` | for contracts: the place behind the first name |

| `use numbers;` | |
| --- | --- |
| `read_number(s)` | `(size, value, fits)`: the digits at the start of `s`, their value, and `false` if it is above 2^64 - 1 |
| `put_number(out, at, n)` | writes `n` in decimal, needs 20 bytes of room, gives the place behind it, `at + digits(n)` |
| `decimal(s, n)`, `digits(n)` | for contracts: `s` is the decimal text of `n`, without zeros before it; how long this text is |
| `value_of(s, n)`, `numeric(s, n)`, `digit(c)` | for contracts: the number that the first `n` bytes write; whether they are all digits; whether `c` is one |

| `use args;` | |
| --- | --- |
| `arguments(args)` | how many arguments there are, with the name of the program |
| `number_argument(args, k)` | `(value, good)`: argument `k` as a number, and `false` if it is missing, no number or above 2^64 - 1 |
| `argument_is_number(args, k)`, `argument_value(args, k)` | for contracts: whether `good` is `true`, and the value |

A program that prints two numbers can say so without a lemma:

```
use files;
use numbers;
use system;

spec fn printed(s: &[u8], n: usize, a: usize, b: usize) -> bool {
    n <= s.len() && n == digits(a) + digits(b) + 2
        && decimal(s[0..digits(a)], a) && s[digits(a)] == b' '
        && decimal(s[digits(a) + 1..n - 1], b) && s[n - 1] == b'\n'
}

fn report(room: &mut [u8], a: usize, b: usize) -> error with io
    requires room.len() == 4096, io.sent == 0
    ensures result == 0 ==> printed(io.output, io.sent, a, b) == true
{
    let gap = put_number(room, 0, a);
    room[gap] = b' ';
    let end = put_number(room, gap + 1, b);
    room[end] = b'\n';
    return write_all(OUTPUT, room[0..end + 1]);
}
```

| `use bytes;` | |
| --- | --- |
| `copy(to, from)`, `fill(to, value)` | the number of bytes written; 45 and 60 GB/s for long slices (M4 Pro), about half of `memcpy` and `memset` |
| `same(a, b)`, `starts_with(s, head)` | `bool`: whether `a == b`, and whether `s` begins with `head`. In code, `==` does not compare slices |
| `find(s, value)` | the first place, or `s.len()` |

### Reading delimited records

`use delimited;` to read lines or other byte records into one writable
buffer. Start with `let mut saved = read_ahead();`. Each call lends a
batch of complete records. The next call keeps any unfinished record
and reads more bytes after it.

```pel
let (rows, rest, ending, error) = read_records(INPUT, room, saved, b'\n', Limit::Record);
```

Handle `error` first. On success, `Ending::More` gives at least one
terminated record. `Ending::Final` means EOF and may include a last
record without a delimiter. An empty batch at EOF contains no records.

Walk the batch with `let (row, after) = next_record(rows, at, b'\n');`
while `at < rows.len()`. A row includes its delimiter when present.
Set `at = after;` after each row. Finish using all views before reusing
the buffer. On `More`, pass `rest` as the next saved state with the
same file, buffer and delimiter. `fits_buffer(saved, room.len())` states
the bounds for the saved range.

| Limit | When a record fills the buffer without a delimiter |
| --- | --- |
| `Limit::Record` | Read one more byte. Accept the record at EOF. Any extra byte makes the record too long. |
| `Limit::Payload` | Reserve one byte for the delimiter. Report the oversized record immediately. |

Stop on `Ending::TooLong` or an I/O error. The reader may have consumed
part of the offending record. The buffer must hold at least one byte.
Each read requests at most 64 KiB.

[Distinct](programs/distinct.md) keeps the original ending.
[Tally](programs/tally.md) counts the bytes before it.
[The library](../core/lib/delimited.pel) specifies how the pending bytes
and new input form a batch.

## Limits

| | At most |
| --- | ---: |
| input words of a public function, counting two per slice | 20 |
| words returned by a public Pel function | 8 |
| result words in a contract file or a `cleared` function | 2 |
| private input and local array slots, counting two per array | 256 |
| input words in a private call with a proof | 20 |
| words returned by a private helper | 8 |
| words that a `spec fn` or lemma takes | 12 |
| ways through the `if`s of one lemma | 4096; put some of them into a lemma of their own |
| buffers of a program, beside the command line | 5 |
| vectors alive at once | 24 |
| stack frame of one function, including spills and fixed arrays | 36,864 bytes |
| space before the last fixed array in that frame | 4,080 bytes |
| machine code of one function with its helpers | 1 MiB |
| blocks inside blocks | 48 |
| source | 16 MiB |

A proof has a limit of steps too. It then says so and does not call the program wrong.

## A program without a proof

Add [`--obligations FILE`](build-obligations.md) to an executable build
to record the selected functions, their callers, the input and executable
hashes and the obligations that remain open. Use fresh names for both files.

A program that is not proved yet can test its own rules while it runs:

```sh
pel build core/examples/regex_tool.pel lines --checks --out lines
```

Each index, range, sum, difference, product, division, shift, narrow value and
pair of slices in a call is tested before it is used. The first broken rule
ends the program with status 134 and names the line:

```
line 731: a sum overflows
line 290: the precondition in line 182 of digits.pel is false
line 48: the postcondition in line 41 is false
```

The conditions of `requires`, `ensures`, assertions and invariants are tested too if
they consist of numbers that the program has at hand. The build lists the others: those
with `forall`, a specification function or an element that is not read before, each
lemma, each call where the depth of a recursion is not known, and each `stack` bound
that the program exceeds, because the tests need more stack. It also lists each function
that promises to be `cleared`. A recursive call tests its `decreases`, but nothing tests
that loops end. A `bool` or an enum from C is tested at the entry, and so are the
conditions of a part that a thread starts.

This finds mistakes, it proves nothing. A program with these tests needs 1.1 to 3.1
times the processor time and is about 3 to 4 times as large. The command without
`--checks` gives the same program as before.

A program without a proof can keep the tests in daily use where a wrong read or
write would be worse than a stop. A failed test ends the whole program, so a
server closes all its connections and needs something that starts it again.

`--checks-needed` leaves out each test that the search for proofs can show to hold:

```sh
pel build core/examples/regex_tool.pel lines --checks-needed --out lines
```

It uses only what was tested before or shown from such facts. A condition that has no
test, or a lemma, never removes a test. One source gives the same program on every
machine. Nobody checks the search, so a fault in it would remove a test without a word.

| Program, processor time against no tests | `--checks-needed` | `--checks` |
| --- | --- | --- |
| LZ4, packing | 1.0 | 1.1 |
| LZ4, unpacking | 1.0 | 1.9 |
| Zstandard, unpacking | 1.2 | 1.3 |
| Regular expressions, words | 1.2 | 1.5 |
| Query 1, one scan | 1.7 | 3.1 |
| Cache server, GET, HSET and SET | 1.00, 1.05 and 1.07 | 1.10, 1.30 and 1.24 |

`target/release/pel-core left SOURCE` lists the tests that remain in each function, the
condition that is still open, and what would settle it, such as an `invariant` with the
limit of a variable.

`pel build --library --checks` does the same for a function that another language calls. Link it with
[checks.c](../core/checks.c), which prints the message.

### Checking one function in an executable

Suppose `app.pel` has a public program `run` that calls a public function
`successor`. Keep the function under its own name in the executable, prove it
separately and check that proof against the file you will run.

```sh
pel build app.pel run --isolate successor --out app
pel check app.pel successor --out proof
pel verify proof app.pel successor --program app --json
```

The build checks no proof. For an exact match, look for `accepted` set to
`true`, `program.name` equal to `successor` and no `program.behind`. The
proved bytes must occur once in the file. If only the bytes match,
`program.name` can be `null`. The proof covers the named code under its entry conditions.
It leaves open whether the program ever calls it, whether callers meet those
conditions and what the rest of the executable does.

Repeat `--isolate NAME` for distinct functions reachable by calls from the
program. No selected function may call another selected function, even through
a helper. Each needs a concrete, non-inline Pel body. The program entry,
recursive functions, system calls and functions taking `&mut Threads` cannot
be selected. Ordinary `pel check --out` requires `pub fn`. To check a
private function against the result and memory changes derived from its
body, use [`--definition`](../core/README.md#checking-the-result-of-a-written-function).
For a function that makes system calls, [`--events`](../core/author/events.md)
checks the order, arguments, allowed replies, memory changes and result.
`--program` binds the named function to its position in an executable.
To include the Linux launcher, use [`--process`](../core/author/events.md#linux-program-entry)
on an entry with one fixed byte room, or build with
[`--fixed-start`](../core/author/events.md#reading-the-initial-command-line)
for a command line and up to three fixed byte rooms. Both modes require a return for
every allowed sequence of replies. For a stream of unbounded length,
add [`--prefixes`](../core/author/events.md#streams-with-no-fixed-end)
to both commands. This checks progress to the next request or return
after every finite prefix, with no guarantee of eventual termination.
It omits private model history clauses and rejects public claims
about those fields.

To check the steps of the written body, select [`--execution`](../core/README.md#checking-loops-against-the-source).
The returned words and final memory must be reachable under the local
execution rules. These include evaluated operations even when their
results are unused. For each reached [helper call](../core/README.md#what-a-call-means),
the rules bind its arguments, its memory before and after the call, its
returned values and its contract. Some inlined calls can also be proved.
Name the function in its defining file. This also lets `pel build --library`
produce a separate object for a private helper without changing which
names other Pel modules can import.

To select functions from a program and its imports, supply the same public
entry used for the build. Use the names of the isolated functions as they
appear in that program.

```sh
pel check app.pel one two --entry run --definition --program app --out proofs
pel verify proofs app.pel one two --entry run --definition --program app --python
```

Both commands derive the required definitions from local source. Each
proof covers one named function under its own entry conditions. The
checker replays the proof on the bytes found at that symbol. A group
stores a separate bundle under `symbols/NAME` for each member. A single
function uses the usual bundle layout. A separate `--object`, `--image`
or `--write-contract` applies to one function at a time. With multiple
functions, `--json` returns a `definitions` array. Only a successful
check of every member publishes a group.

For live feedback, use `pel check` with `--watch --json` and omit
`--out`, `--write-contract` and `--seconds`. Each result describes
one snapshot of the inputs. The field `proof_reused` reports reuse of
unchanged code and its definition. Even on reuse the checker binds the
result to the current executable. `program_status` remains `open`
because those proofs leave the rest of the program unchecked.

An isolated function returns at most eight words. It takes at most 20 input
words, or 12 if it declares `with io`. Count two per slice. From the ninth word on,
scalar arguments must be `usize` or `u64`. The caller may need a larger
[stack bound](#stack-frames) to pass those words on the stack and save
registers. That extra calling code lies outside the named region.

For an executable, use a public program taking command-line arguments.
Builds with `fn main()`, `--contract`, `--fastest`, `--checks`
or `--checks-needed` cannot use `--isolate`. For a scalar library, see
[checking a caller and its helpers](#checking-a-scalar-caller-and-its-helpers-together).

Use `--locate NAME` to label the code of a helper that the compiler
already keeps in the program. The helper retains its internal calling
convention. If the compiler has inlined every call and removed the body,
there is no such region and the build reports an error. A label alone
gives no proof about the helper or its callers.

For a helper that acquires pages, `--pages` checks the allocation and
release sites at their actual offsets. For example, save the
[example program](../core/tests/page_frames.py) in `SOURCE` as `ticket.pel`
and run the following commands.

```sh
pel build ticket.pel dispatch --system linux --locate ticket --out ticket
pel check ticket.pel dispatch --pages ticket --program ticket --out page-proof
pel verify page-proof ticket.pel dispatch --pages ticket --program ticket --python --json
```

The reply identifies the selected sites under `layout.mappings`. The check
leaves the rest of the helper, its callers and the program open.

### Build and check while editing

Build and check isolated helpers in one session as you edit.

```sh
pel build app.pel run --isolate successor --out app --watch --prove --json
```

The executable is ready as soon as the build succeeds. Proofs run in
the background. A later edit can start a new build while a check is
in progress. Pel drops superseded replies and keeps the last successful
executable after a build error.

With `--json`, each line is a `build` or `definitions` event. Match
`revision` and `snapshot` within a session. A successful build also
reports the SHA-256 digest of the executable. A definitions event for
that revision has the same digest. Look for `accepted` and the linked
receipt of each function. `proof_work` describes the work before the
placement check and is empty when the last proof was reused. The receipt
reports the placement check itself. A failed build has no matching
definitions event.

Only `--isolate` requests a definition here. A `--locate` label adds
no proof. The surrounding program remains open. To keep a proof bundle,
run `pel check` on the saved program and source.

To check a fixed proof against each new build, start the verifier in a
second terminal once you have the executable and proof.

```sh
pel build app.pel run --isolate successor --out app --watch
pel verify proof app.pel successor --program app --watch --json
```

The builder watches the program and its imports. It keeps reusable functions
in memory and replaces the executable only after a successful build. Save
`--obligations` separately in a single build. A rebuild checks no proof.

The verifier pins a copy of the proof at startup. On a change to the source,
its imports or the executable it checks the current selection and requires
an exact named match in the new file. Previously checked proof steps may be
reused in the same process. Each reply identifies its inputs and the scope
of the claim. Restart the verifier to use a different proof. If a build
failed, the executable still belongs to the last successful build.

### Checking calls through the return

Use `--calls` with one isolated scalar helper to check the call instructions,
any adapter, the helper against its generated definition and the return to
each continuation. For example, run these commands from the repository root.

```sh
source=core/examples/disk_server.pel
pel build "$source" disk_server --isolate tcp_cells --isolate scan_kind \
    --isolate collection_kind --locate start_server -o server
pel check "$source" tcp_cells --definition --entry disk_server \
    --program server --calls --out calls
pel verify calls "$source" tcp_cells --definition --entry disk_server \
    --program server --calls --python --json
```

Both commands independently rebuild the program body from local source,
check its placement against the executable and select calls from the
compiler's instruction records. No list of offsets or prior proof of
the helper is needed. The `calls` array identifies the callers and file
offsets. The `adapter` object reports the frame, stack words and saved x15.
The receipt covers every byte from the start of the compiled body through
the end of the named helper. The launcher and the rest of the executable
are outside this interval.

At each reported branch, the theorem assumes loaded protected code, an
aligned stack pointer, word-sized inputs and read and write permission
for any adapter frame below the stack pointer. It proves argument delivery
and return to the next instruction with the helper's unique scalar result
in x0. The helper must preserve memory. The adapter may change its scratch
frame. Reaching those branches, establishing their inputs and executing
the surrounding program remain open. The list makes no claim about other
ways to call the helper.

The definition generator must support the helper, including its parameter
limit. Additional entry conditions must follow from the branch assumptions.
The checked interval must be smaller than one MiB. This mode needs an exact
rebuild and has no `--watch` option. See the [call proof guide](../core/author/invoke.md)
for the detailed assumptions and the separate workflow for explicit offsets.

### Checking a scalar caller and its helpers together

To check the result all the way from a caller's entry to its return, build
one library symbol with separate code for each helper. For example, save
this as `pair.pel`.

```pel
fn half(n: usize) -> usize {
    return n / 2;
}

pub fn combine(n: usize) -> usize stack 64 {
    let x = half(n);
    let y = half(x);
    return x + y;
}
```

```sh
pel build pair.pel combine --library --isolate half -o pair.o
pel check pair.pel combine --definition --isolate half --object pair.o --out proof
pel verify proof pair.pel combine --definition --isolate half --object pair.o --python
```

The object exports `combine`. Its code includes both calls, the instructions
after each call and one copy of `half` compiled as a separate function.
The proof establishes that for every word `n`, `combine` returns
`n / 2 + (n / 2) / 2` with integer division and no overflow. It covers the
values kept across calls and proves that each call satisfies the helper's
entry conditions. It also covers restoration of the stack pointer, return
to the original link address and preservation of memory outside the
[declared stack frame](#stack-frames). In this example the caller must
provide an aligned stack pointer and 64 readable and writable bytes below
it. The usual code placement and protection conditions apply.

Use `--program PATH` after linking `pair.o` into a native executable to
check the bytes at the exported `combine` symbol. The proof starts there.
Execution before that entry or after its return remains open. The helper
has no separate exported name. With `--json`, `caller.bytes` and
`caller.sha256` describe the caller alone. Each entry of `caller.helpers`
gives the helper's offset `at`, length, digest and `calls`. All these byte
offsets are relative to the start of `combine`. The proved image includes
the caller and all its helpers. The `program.padding` field reports any
macOS alignment padding after those bytes separately.

Repeat `--isolate NAME` for every helper reached directly or through
another helper. Multiple callers inside the symbol can use one copy of a
helper. For example, in the Pel checkout, `why_define` calls `number_at`
both directly and through `pick`.

```sh
file=core/examples/refusal.pel
pel build "$file" why_define --library --isolate pick --isolate number_at -o why_define.o
pel check "$file" why_define --definition --isolate pick --isolate number_at \
    --object why_define.o --out why_proof
pel verify why_proof "$file" why_define --definition --isolate pick --isolate number_at \
    --object why_define.o --python
```

In the JSON report, `kind` is `leaf` for a helper such as `number_at` with
no further calls. The proof commands also compare its bytes with a fresh
standalone build. A helper such as `pick` has `kind` set to `internal`.
It uses the private calling convention within the symbol. Each helper's
`sites` lists the immediate `caller` and byte offset `at` of each call.
A shared helper has one instruction proof in the symbol, and the proof
checks the arguments and conditions at each call.

Use nonrecursive functions taking up to eight input words. A word argument
uses one register and a read-only slice uses two, for its pointer and
length. Each result is a word or a Boolean. The caller must provide
readable slices and satisfy the source preconditions. For example,
`why_define` requires at least `LOG` elements in `s` and `o < NONE`.
The helper bodies must be available and cannot be marked `inline`.
This mode needs a supported generated definition and excludes writable
buffers, local arrays, tables, I/O and call adapters. Omit `--entry`,
`--calls` and `--watch`. The separate rules for isolating named functions
in executable builds still apply there.

The build checks no proof. Both proof commands recompile the selected
source and check placement of every helper and direct call. Changing a
helper can leave all its callers' instructions unchanged while changing
the result. Recheck the whole symbol after the edit.

## Speed

These tools change the code and not the contract. Use them where a measurement shows a need.

### Loops in blocks

The compiler turns a loop over slices into vector code when it can show what this needs, mostly from
your contract. `--facts` tells for each loop what was used, or why the loop goes one by one:

```sh
pel build --library largest.pel --facts
```

| Fact | What it says |
|---|---|
| `readable` | the slice can be read to the end of the loop |
| `writable` | the slice can be written to the end of the loop |
| `order` | the loop starts before its end |
| `range` | a value fits into an element |
| `released` | `releases` allows any value there |

`--without readable` makes the program without the use of a fact, so you can measure what the fact
is worth. `--without vectors` leaves every loop and every `if` as you wrote it. `pel check` takes the
option too.

Only kinds of loops that have a proof are used. If the proof of one function still fails, `pel check`
proves the function with code that follows the source line by line, and says so. `pel check` and `pel build` print the
SHA-256 of the machine code. `pel build` compares it with the last check of the same source with the
same tools on this computer, and says `not the image that was checked` if it differs. That is a note
to help you, not a proof: for a proof, use `pel verify`.

A loop can also look each byte up in a table of bytes:

```
out[i] = HEX[s[i] & 15];
```

The table is a constant or a slice that the loop does not write. It has at least 16, 32 or 64 bytes,
and a mask or the contract keeps the index below that number. On long inputs such a loop runs at about
60 GB/s, and C compiled with `clang -O3` at 5 GB/s (Apple M4 Pro). Below 16 bytes it is slower than
that C. Values from tables can be added, multiplied and joined, as long as each result fits into a byte:

```
out[i] = (BACK[s[i] & 15] << 4) | BACK[s[i] >> 4];
```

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
