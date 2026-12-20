# Pel

Pel is an experimental systems programming language that produces native code
and machine-checkable proofs.

## Design goals

- **Extreme optimization.** Use [bounds from contracts](examples/decisions/index.pel) to eliminate redundant operations.
- **Machine-code correctness.** Prove that the instructions you ship satisfy your contract.
- **Independent verification.** [Check a binary](docs/delivery.md) without trusting the compiler.

## A contract in practice

The [upcase](examples/upcase/main.pel) program converts ASCII lowercase letters
to uppercase. This clause relates every lowercase input byte to its output byte.

```pel
forall j in 0..input.len(): lower(input[j]) ==> out[j] + 32 == input[j],
```

The rest of the contract fixes the length, preserves other bytes and leaves
the unused output buffer untouched. Change the subtraction in the implementation
from `32` to `31` and the proof fails.

## Try it

This walkthrough uses macOS on Apple silicon, the command line tools, Rust,
Go and Python 3.10 or newer. Start at the repository root. Choose a new
installation directory and keep the same shell for the following steps.

```sh
tools="$PWD/build/pel-tools"
sh hol/install.sh "$tools"
export PATH="$tools/bin:$PATH"
cd "$(mktemp -d)"
cp -R "$tools/share/pel/examples/upcase" hello
pel build hello
printf 'Hello, Pel!\n' | hello/build/hello
pel report hello
```

Expect `HELLO, PEL!`. The first build proves and caches the machine model.
The report shows which parts of each executable the proof covers. The local
run uses the macOS executable. Its startup code is outside the proof.

## Check the Linux executable

[Review the contract and check the bundle](docs/delivery.md) to verify the
Linux ARM64 program from its first instruction. You need a standalone
verifier, a policy you reviewed and kept, and the bundle. The compiler and
source can stay on the producer's machine.

This preview focuses on batch programs with input shorter than 1 MiB.
The language, model and bundle formats can change. Review the
[assumptions and limits](docs/executables.md) before relying on a result.

## Explore the language

- [Write a byte-reversal program and prove its loop invariant](docs/tutorial.md)
- [Read the language guide](docs/language.md)
- [Browse the examples](examples)

## Project

Bug reports are welcome. See [how to report an issue](CONTRIBUTING.md).
Pel uses the [MIT license](LICENSE). See [third-party notices](docs/notices.md)
for the examples and proof tools.
