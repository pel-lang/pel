# Calling Pel from other languages

`pel build` makes programs. With `--library` it makes an object file and a header
from one public function instead. Every language that can call a C function can use
them.

Take `largest.pel` from the [start page](start.md#a-function-that-says-what-it-does):

```sh
pel build --library largest.pel
```

This writes `largest.o` and `largest.h`. They have the name of the function, not of the
file. The contract stands in the header as a comment, with the constants and `spec fn`
that it uses.

## C

Write this to `main.c`:

```c
#include <stdio.h>
#include "largest.h"

int main(void) {
    uint32_t xs[] = {3, 9, 4};
    printf("%zu\n", largest(xs, 3));
}
```

```sh
cc main.c largest.o -o main
./main
```

It prints `1`.

## Exporting a helper that needs stack space

A helper may use a local array inside a program whose entry already sets a
[stack bound](reference.md#stack-frames). To call the helper directly, give
its new entry a bound of its own. From the repository root, try

```sh
pel build --library core/examples/dump.pel dump_check --infer-stack -o dump_check.o
```

This command writes `dump_check.o`, `dump_check.h` and `dump_check.stack.pel`.
Use fresh paths for all three. The last file contains the selected function
and its dependencies with their source locations. Only the selected entry
is public. The original files stay unchanged.

The compiler first tries the ordinary build. It keeps an existing `stack N`
and leaves a function that needs no space below the stack pointer as it was.
For an entry that needs space, it counts the final frames after inlining and
register allocation. Each frame includes its local arrays, spills and space
for outgoing arguments. The compiler adds the largest requirement of any
callee, including any larger bound that the author gave it. It inserts the
result as `stack N` and requires ordinary compilation under that bound to
give the same instructions. Another allocation may fit a smaller bound.

For this example the header and the standalone entry say `stack 128`.
The caller must supply 128 readable and writable bytes below a stack
pointer aligned to 16 bytes. No slice may overlap them. They can hold
arbitrary data on return. Arguments from the ninth word on need separate
space starting at the stack pointer.

Building leaves proof obligations open. Review the new entry and its
stack requirement. To check the named object against a local declaration,
run

```sh
pel check dump_check.stack.pel dump_check --write-contract dump_check.peli --out proof
pel verify proof dump_check.peli --object dump_check.o --python
```

The declaration covers the stack and memory conditions. It has no
postcondition specifying the checksum value. A recipient chooses the
declaration locally. Add `--program FILE` to require the same function in
a linked executable. The rest of the executable remains open.

Inference is for ordinary library builds with an acyclic call graph.
Recursive calls, `together` and `pages` need explicit bounds. Existing frame,
argument and header limits still apply.

## The fastest code that has a proof

A contract says nothing about how the code works, so Pel can try several codes and keep the
fastest one. The best code depends on the inputs, so you choose them. Write this to `inputs.json`:

```json
[{"xs": [3, 9, 4]},
 {"xs": {"repeat": [3, 9, 4, 1], "times": 1000}}]
```

```sh
pel build --library largest.pel --fastest inputs.json
```

It compiles the file in a few ways, measures all codes on this machine, and proves them from
the fastest on. The first one whose proof the checker accepts is written to `largest.o`, with
`largest.h`, the [contract](reference.md#contract-files) `largest.peli` and its proof `largest.proof`.
With `--variant FILE` a function of the same name in another file, for example one with vectors
written by hand, takes part too. It is proved against the contract of the first file. A code
that is less than 5 % faster does not count as faster.

Each input gives a value for every parameter:

- A slice is a text, a list of numbers, a `file`, or a `repeat`ed one. `{"room": 4096}` is for
  a `&mut` slice whose first contents do not matter. Other `&mut` slices get their contents
  back before each call, and this counts as time.
- An input that breaks `requires` is refused before anything is measured.
- All inputs have the same weight.
- `largest.chosen` keeps the choice. While sources and inputs stay the same, the next build uses
  it and measures nothing. Remove it to measure again.
- The proof does not say that the code is fast, and a wrong measurement never makes a wrong
  answer. Do not use this for code that works with secrets: its time may depend on them.

## Rust

Write this to `main.rs`:

```rust
extern "C" {
    fn largest(xs: *const u32, len: usize) -> usize;
}

fn main() {
    let xs = [3u32, 9, 4];
    println!("{}", unsafe { largest(xs.as_ptr(), xs.len()) });
}
```

```sh
rustc main.rs -C link-arg=largest.o -o main
./main
```

## Several results

A public function returns at most two words. `-> (usize, bool)` becomes a struct with the
fields `first` and `second`. With a struct of your own the fields have names:

```pel
struct Range { start: usize, size: usize }

pub fn digits(s: &[u8]) -> Range
    ensures result.start + result.size <= s.len()
```

```c
struct digits_result { uint64_t start; uint64_t size; };
struct digits_result digits(const uint8_t *s, size_t s_len);
```

For *found, where and how long* two words are enough: say in `ensures` which value of one of
them means *not found*. For more, take a `&mut` slice and write the results into it:

```pel
pub fn split(s: &[u8], out: &mut [u64]) -> bool
    requires out.len() == 3
```

`&[u8; 32]` becomes `const uint8_t key[32]`, a pointer without a length. `&mut [Range; 1]` becomes
`struct Range r[1]`, a pointer to one struct.

A struct as a parameter becomes one argument for each field, and a slice of structs a pointer
to a C struct with the same fields.

## What the caller promises

Nobody checks `requires` at this border. `largest(xs, 0)` breaks the contract, and
then nothing is proved. The caller also promises that

- every pointer and length describes memory that may be read, for `&mut` also
  written, and that does not pass the end of the address space,
- every slice is shorter than 2^63 bytes,
- a `&mut` slice overlaps no other slice,
- the stack has room for `N` bytes below the stack pointer if the function says `stack N`.
  A call with more than eight argument words also needs space for the remaining words
  starting at the stack pointer, even when the function has no stack frame.

To see that a proof belongs to the object file, look for the proved code in the
finished program: `pel verify BUNDLE FILE --program PROGRAM`.

## The calling convention

The first result is in `x0`, the second in `x1`. A slice is two arguments, address and length, never one
struct. A function takes up to twenty words, or twelve with `io`. The names of an `enum` count from 0 in their order, and
`false` and `true` are 0 and 1. A function keeps the registers that the platform protects.

Use the generated header. For signed numbers passed by value it declares `int64_t`,
even for `i8`, `i16` and `i32`. The caller supplies all 64 bits. Signed results
also use `int64_t`.

For a narrow unsigned argument the entry code clears the upper bits that C may
leave undefined. The contract describes the low bits. A `bool` or an enum uses
the low 8 bits, which must hold a valid value. A narrow unsigned result is
extended with zeros to all of x0. On macOS the caller must extend an argument
of 8 or 16 bits to 32 bits, and C compilers use that. Our code does not need it.
Code of other compilers may: see [`macos`](reference.md#narrow-arguments-on-macos). A separately proved caller and a public function with
`io` take their numbers as `usize`.

C passes the first eight words in registers and the others on its stack. The entry
code loads them from there, one or two instructions for each word. This includes
functions with `io`. For example, after eight numbers a slice occupies the first
two words on the stack. The proof covers the loads and uses those words as the
address and length.

- From the ninth word on a number must be `usize` or `u64`. macOS and Linux place
  narrow numbers differently.
- A slice is two arguments, address and length, never one struct. The caller needs the
  prototype: without it C passes other values.
- **The claim has three more conditions:** the stack pointer is a multiple of 16, the
  words are bytes in the address space, and the function may read exactly these
  `8 * (words - 8)` bytes. The values are those in memory at the call.
- No proof yet if one of the first eight words is a narrow number. A separately proved
  caller cannot call such a function.

Functions taking `&mut Threads` use the [thread launcher](threads.md). The launcher
passes up to twelve words in registers and supplies the thread entry points.
Build a program for these functions. The library command declines them.
