# Pel for people who know Rust

In Pel you write a function and its contract together. Here the contract
says that a count fits in the length of the input.

```rust
fn count(s: &[u8], x: u8) -> usize {
    let mut n = 0;
    for &b in s {
        if b == x { n += 1; }
    }
    n
}
```

```pel
pub fn count(s: &[u8], x: u8) -> usize
    ensures result <= s.len()
{
    let mut n = 0;
    for i in 0..s.len()
        invariant n <= i
    {
        if s[i] == x { n = n + 1; }
    }
    return n;
}
```

## The same

`let`, `let mut`, new names for old ones, `const`, `struct` with `..old`, `if`, `while`, `loop`,
`break`, `continue`, `return`, `n += 1`, a last expression as the result, `a..b`, `as`,
`wrapping_add`, `s.len()`, `b'x'`, `b"text"`, `u8` to `u64`, `i8` to `i64`, `bool`, `usize`, and
`//` for comments.

## Written differently

| Rust | Pel |
| --- | --- |
| `for b in s` | `for i in 0..s.len()` and `s[i]` |
| `0..=9`, `(0..9).rev()` | `0..10`, a `while` loop that counts down |
| `let a = if c { 1 } else { 2 };` | `let mut a = 2; if c { a = 1; }`, or [`choose`](reference.md#a-choice-without-a-branch) |
| `f(&s[1..3])`, `f(&mut s[1..3])` | `f(s[1..3])` |
| `first::<u32>(s)` | [`first[u32](s)`](reference.md#type-parameters) |
| `let part = &mut s[1..3];` | [`let mut part = s[1..3];`](reference.md#borrowing-a-slice) |
| `match side { .. }` | `if side == Side::Left { .. } else { .. }` |
| `Option<usize>` | two results, `(usize, bool)`, or a number that means none |
| `Result<usize, E>` and `?` | `(usize, error)`, see [passing an error on](reference.md#passing-an-error-on) |
| `fn f(..)` without a result | every function returns something, `return 0;` |
| `fn f(x: &mut usize)` | return the new value, or take `&mut [u64; 1]` and use `x[0]` |
| `fn f(s: &mut State)` | `s: &mut [State; 1]` and `s[0].count` |
| `fn f(mut x: usize)` | `let mut y = x;` |
| `[0u8; 64]` in a function | `let mut buf: [u8; 64];` with [`stack`](reference.md#stack-frames); it is not cleared |
| `"text"`, `println!` | `b"text"`, `write_all(OUTPUT, b"text")` |
| `mod`, `use a::b` | `use b;` for the file `b.pel` |

`assert` is not a macro: `assert a < b;` is proved and costs nothing in the program.

## Not there

Traits, methods of your own, closures, iterators, pattern matching, enums with values,
macros, `String`, `Vec`, `Box`, references to one value, `u128`, floating point numbers,
labels on loops, `/* .. */`. Private helpers can take type parameters and return
borrowed slices. Public functions have concrete argument and result types.

## What Rust tests, Pel proves

| | Rust | Pel |
| --- | --- | --- |
| `a + b` too large | a panic, or the low bits in a release build | refused until you prove that it fits |
| `a - b` below 0 | the same | refused until you prove `b <= a` |
| `s[i]` outside | a panic | refused until you prove `i < s.len()` |
| `a / 0` | a panic | refused until you prove that it is not 0 |
| a loop that never ends | allowed | refused; `loop` needs a system call in every round |
| a promise in a comment | nobody reads it | `ensures` is proved |

So the usual first message is `cannot prove addition`. The answer is a condition in `requires` or
`invariant`, a test with `if`, or `wrapping_add` if losing the upper bits is what you want.
