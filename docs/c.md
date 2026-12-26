# Proving your C function

You have a C function and your own compiler. This page shows how to prove what its machine code does, so that
somebody else can check it without your source and without trust in the compiler. Everything here comes from a
real run (Apple clang 17, `-O2`, M4 Pro).

This example uses one ARM64 function that calls no other function. It takes a pointer and a length.
Pel also handles [pointers to a fixed number of elements or to a struct](#pointers-without-a-length),
some stack frames, vector instructions outside loops and constants in linked files.
See [the limits](reference.md#code-from-another-compiler) and [what stops today](#what-stops-today).

You need [Pel](install.md) and a C compiler.

## 1. The function

`name.c` finds the end of a name in a path: the place of the first `/`, or the length.

```c
#include <stddef.h>
#include <stdint.h>

size_t name_end(const uint8_t *s, size_t n) {
    size_t i = 0;
    while (i < n && s[i] != '/') i++;
    return i;
}
```

```sh
cc -O2 -g -c name.c
```

`-g` changes nothing in the code. It only lets `pel` name the line of your C file.

## 2. The same function in Pel, with a contract

Write `name.pel`. A slice `&[u8]` stands for the two arguments `s` and `n`. The lines after `ensures` are the
contract. They say what a caller can rely on when it passes a valid slice. The Pel body helps find the proof.
For a `void` function write `-> usize` and `return 0;`, and say nothing about `result`: then nothing is promised
about it, and the code may leave anything in its place.

```pel
pub fn name_end(s: &[u8]) -> usize
    ensures result <= s.len(),
        forall i in 0..result: s[i] != b'/',
        result < s.len() ==> s[result] == b'/'
{
    let mut i = 0;
    while i < s.len() && s[i] != b'/' { i += 1; }
    return i;
}
```

## 3. The proof

```sh
pel check name.pel name_end --write-contract name.peli
pel check name.pel name_end --code name.o --contract name.peli --out proof
```

The first command checks the Pel version and writes the page for the recipient, `name.peli`:

```
fn name_end(s: &[u8]) -> usize
    ensures result <= s.len(),
        forall i in 0..result: s[i] != b'/',
        result < s.len() ==> s[result] == b'/';
```

The second one proves the 52 bytes that your compiler made:

```
name_end: proved, 52 bytes of machine code from name.o (1.8 s)
  image 393fe4a48773012f75a3d37aff4ada7f86bee17b94b7c93f36944d934725bd40
  name_end(s: &[u8]) -> usize
  For every call with valid slices:
    - it reads only s and its own code with its tables and writes nothing, with up to 4096 bytes of stack
    - it always returns, and then:
        result <= s.len()
        forall i in 0..result: s[i] != b'/'
        result < s.len() ==> s[result] == b'/'
    - the same holds if signal handlers run on this stack at any time during the call, if each returns and changes neither the slices nor the saved registers, and if no slice lies below the stack pointer
  Not said: anything beyond these lines
A slice is valid if the caller gives a pointer and the number of elements behind it that may be read, for &mut also written. It has less than 2^63 bytes.
wrote proof, check it with: pel verify proof name.peli
```

## 4. The recipient

Your recipient needs the page `name.peli`, the folder `proof` and the program or object file that contains the
function. Here a small `main.c` calls it:

```c
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

size_t name_end(const uint8_t *s, size_t n);

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    printf("%zu\n", name_end((const uint8_t *)argv[1], strlen(argv[1])));
}
```

```sh
cc main.c name.o -o app
./app usr/bin
pel verify proof name.peli --program app
```

The program prints `3`. `pel verify` checks the whole proof again and looks for the proved bytes in `app`.
Here it also finds the function by name.

```
accepted: proof/body.bin, 52 bytes, SHA-256 393fe4a48773012f75a3d37aff4ada7f86bee17b94b7c93f36944d934725bd40
  ... the same claim as above ...
the function 'name_end' in app is exactly this code, at byte 1248
  the rest of the file, with the code that starts the program, is not proved
```

Read the last lines. When the tool can only locate the bytes, it says that it cannot name the
function. In that case `--json` gives `null` for `program.name`. The proof covers the function under
the chosen contract. You still have to check that the C caller passes the arguments as that contract
expects and meets its preconditions.

## Pointers without a length

| C | Pel |
| --- | --- |
| `const uint8_t *s, size_t n` | `s: &[u8]` |
| `uint8_t *dst, const uint8_t *src, size_t n` | `dst: &mut [u8; n], src: &[u8; n], n: usize`, also with `n` in front |
| `const uint8_t key[32]`, always 32 elements | `key: &[u8; 32]` |
| `struct Window *w` | `w: &mut [Window; 1]`, and `w[0].limit` for `w->limit` |
| `void f(..)` | `fn f(..) -> usize` with `return 0;`. Say nothing about `result` in `ensures`: then nothing is promised about it, and the code may leave anything there |

```pel
struct Window { base: u64, place: u64, limit: u64, end: u64 }

pub fn left(w: &[Window; 1]) -> usize
    requires w[0].place <= w[0].end
    ensures result == w[0].end - w[0].place
{
    return w[0].end - w[0].place;
}
```

- The fields stand in order, each aligned to its size, as in C on macOS and Linux. This is wrong for `packed`, for
  `aligned`, for bit fields and for a union: take `&mut [u8; 48]` and a [`layout`](reference.md#layouts) there.
- A pointer that is only stored or compared is a number, `p: u64`. A pointer that is handed back or stored is `address(s)`, see [the reference](reference.md#a-place-as-a-number).
- A field that is a pointer in C is a number here, `u64`. The contract promises nothing about the memory behind it.
  Code that follows it is refused: `the code follows 'w[0].base' as a pointer, and here it is a number`.
- The header of `pel build --library` declares its own `struct Window` with `uint64_t base`. It does not compile in one
  file with the `struct Window` of your C code.

## What the answer promises

- **For every input**, not for tests: every length and every content of `s`.
- **About these bytes.** Not about the C text, and no trust in the compiler. Change one instruction and the proof
  does not hold for it.
- The function reads only the slice and its own code, writes nothing, returns, and keeps the contract.
- **It is only as good as the page.** Read it: what it does not say is not promised. If you leave out the last line
  of `ensures`, a function that always returns 0 keeps it.
- The caller has to pass a pointer and a length that belong together. The rest of the program is not proved.
- `pel check --code` [refuses some types](reference.md#arguments-and-results-in-c) that C passes differently.
  The tool cannot see the C prototype. For example, it cannot tell that you wrote `u64` for a C `int`
  or included an argument after `...` on macOS.
- Trusted are the [model of the processor and the small checker](../core/README.md#trust-boundary).

With `i <= n` in place of `i < n` the function can read one byte too many. This version fails the check.

```
name_end: not proved
  wrong.c:6: error: wrong.o cannot be followed along the source: the branch at byte 16 does not test what the source tests there
```

`pel` cannot always tell a wrong function from one that it cannot follow yet. Both are refused.

## In your own build

`--code` also takes the library that your build makes. Without a name, every public function of the Pel file is
looked up in it:

```sh
pel check text.pel --code build/libtext.a
```

It ends with 0 if all are proved, with 1 if one is not, and with 2 if nothing could be checked. So one line makes it a
test, here for CMake:

```cmake
add_test(NAME proofs COMMAND pel check ${CMAKE_SOURCE_DIR}/text.pel --code $<TARGET_FILE:text>)
```

What was searched is stored. So for code that did not change only the proof is checked again, which takes a few
seconds.

## What stops today

The message names the byte in the function, and with `-g` the line of the C file. `objdump -d name.o` shows the instruction there.

| `pel check` says | What it means | What helps |
| --- | --- | --- |
| `uses something outside of its own code at byte ..` | in an object file: a call, a constant table, a global variable, or a constant for vectors | for constants, [link the file](reference.md#constants-beside-the-code); for a call, put a small helper into the function (`static inline`) |
| `uses a vector or float register` | the compiler made a loop for several elements at once | `-fno-vectorize -fno-slp-vectorize` with clang, `-fno-tree-vectorize` with gcc |
| `uses the stack` | saved registers or a call; plain values on the stack are read | a smaller function |
| `needs an argument that the caller has extended to 32 bits` | code for macOS that uses a [rule of that system](reference.md#narrow-arguments-on-macos) | the line `macos c: char` in the contract file |
| `the branch at byte .. leaves the code, and the source does not exclude it` | a test, for example of an index, that can fail | add what is missing to `requires` |
| `takes an address outside of the code`, `which are no constant of this file`, `in a part of the file that can be written` | a finished program uses a variable, or a constant that its loader may change | only constants in a part that nothing writes can be used |
| `writes register 19 ..` | the compiler ran out of other registers | a smaller function |
| `writes register v8 ..` (to `v15`) | A C compiler has to keep only the lower 8 bytes of these registers, so it saves those and uses all 16. A proved function promises that all 16 stay, and such code cannot keep that | without vectors (flags above), or a smaller loop that needs fewer registers |
| `the branch at byte .. does not test what the source tests there`, `the choice at byte .. is not in the source at this place`, `a branch without a compare`, `a branch before the return`, `a jump before a branch` | the code goes another way than the source | another compiler, or another form of the loop: for `name_end` clang works and gcc 15 does not, for a loop that counts down it is the other way round |
| `the code has a loop whose number of turns is not fixed` | the contract file alone is not enough for this loop | write the function in Pel too |
| `the code follows 'w[0].base' as a pointer` | the function reads memory behind a pointer that lies in a struct | not possible yet |
| `an address without a slice` | the code makes a pointer before the start of a slice and adds to it | count upwards, or gcc |
| `does not do what the source says, or the prover has a gap` | the two differ, or the proof is too hard | [when a proof does not work](start.md#when-a-proof-does-not-work) |
| `line ..:` and a sentence about your Pel text | the Pel version itself has no proof yet | first make `pel check name.pel` work alone |

Of 40 codes that five compilers made of eight functions, 22 prove today: `-O2` without vectors, clang and gcc for
macOS and Linux, and two of the eight codes of Rust.

More: [contract files](reference.md#contract-files) ·
[code from another compiler](reference.md#code-from-another-compiler) ·
[proofs from other tools](../core/check/README.md)
