# Proving your C function

You have a C function and your own compiler. This page shows how to prove what its machine code does, so that
somebody else can check it without your source and without trust in the compiler. Everything here comes from a
real run (Apple clang 17, `-O2`, M4 Pro).

**First the limits.** One function at a time. It calls nothing, uses no vectors and no stack, and reads no
constant table. It takes numbers and slices: a pointer with its length. It runs on ARM64. Many functions of
this kind do not work yet either, see [what stops today](#what-stops-today).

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
cc -O2 -c name.c
```

## 2. The same function in Pel, with a contract

Write `name.pel`. A slice `&[u8]` stands for the two arguments `s` and `n`. The lines after `ensures` are the
contract: what every caller may rely on. The body does the same as the C code. It is only the way to the proof.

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

The program prints `3`. `pel verify` checks the whole proof again and looks for the proved bytes in `app`:

```
accepted: proof/body.bin, 52 bytes, SHA-256 393fe4a48773012f75a3d37aff4ada7f86bee17b94b7c93f36944d934725bd40
  ... the same claim as above ...
the function 'name_end' in app is exactly this code, at byte 1248
  the rest of the file, with the code that starts the program, is not proved
```

## What the answer promises

- **For every input**, not for tests: every length and every content of `s`.
- **About these bytes.** Not about the C text, and no trust in the compiler. Change one instruction and the proof
  does not hold for it.
- The function reads only the slice and its own code, writes nothing, returns, and keeps the contract.
- **It is only as good as the page.** Read it: what it does not say is not promised. If you leave out the last line
  of `ensures`, a function that always returns 0 keeps it.
- The caller has to pass a pointer and a length that belong together. The rest of the program is not proved.
- Trusted are the [model of the processor and the small checker](../core/README.md#trust-boundary).

If the C code is wrong, there is no proof. With `i <= n` in place of `i < n` the function can read one byte too
many, and the answer is:

```
name_end: not proved
  wrong.o cannot be followed along the source: the branch at byte 16 does not test what the source tests there
```

`pel` cannot always tell a wrong function from one that it cannot follow yet. Both are refused.

## What stops today

The message names the byte in the function. `objdump -d name.o` shows the instruction there.

| `pel check` says | What it means | What helps |
| --- | --- | --- |
| `uses something outside of its own code at byte ..` | a call, a constant table, a global variable, or a constant for vectors | put a small helper into the function (`static inline`), try the flags below |
| `uses a vector or float register` | the compiler made a loop for several elements at once | `-fno-vectorize -fno-slp-vectorize` with clang, `-fno-tree-vectorize` with gcc |
| `uses the stack` | too many values for the registers, or a call | a smaller function |
| `the branch at byte .. leaves the code, and the source does not exclude it` | a test, for example of an index, that can fail | add what is missing to `requires` |
| `takes an address outside of the code` | the same as in the first row, in a finished program | the same |
| `writes register 19 ..` | the compiler ran out of other registers | a smaller function |
| `the branch at byte .. does not test what the source tests there`, `the choice at byte .. is not in the source at this place`, `a branch without a compare`, `a branch before the return`, `a jump before a branch` | the code goes another way than the source | another compiler, or another form of the loop: for `name_end` clang works and gcc 15 does not, for a loop that counts down it is the other way round |
| `an address without a slice` | the code makes a pointer before the start of a slice and adds to it | count upwards, or gcc |
| `does not do what the source says, or the prover has a gap` | the two differ, or the proof is too hard | [when a proof does not work](start.md#when-a-proof-does-not-work) |
| `line ..:` and a sentence about your Pel text | the Pel version itself has no proof yet | first make `pel check name.pel` work alone |

Of 40 codes that five compilers made of eight functions, 22 prove today: `-O2` without vectors, clang and gcc for
macOS and Linux, and two of the eight codes of Rust.

More: [contract files](reference.md#contract-files) ·
[code from another compiler](reference.md#code-from-another-compiler) ·
[proofs from other tools](../core/check/README.md)
