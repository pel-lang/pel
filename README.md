# Pel

[Pel](https://pel-lang.org) is a systems programming language for building fast, verified software.

[Guide](docs/tutorial.md) · [Reference](docs/reference.md) · [Examples](examples/README.md)

## Design philosophy

1. [Contracts](docs/reference.md#functions-and-contracts) define what a program must do.
2. [Implementations](https://pel-lang.org/notes#optimization) are free to change in pursuit of performance.
3. [Proofs](docs/executables.md) establish that the machine code satisfies the contract.

## Research questions

- Can contracts yield faster code than conventional compilers produce?
- Can we verify machine code [regardless of how it was generated](https://github.com/pel-lang/pel/blob/main/core/check/README.md)?
- Can verification keep up with development?

## Installation

The [macOS installer](docs/install.md) requires Apple silicon and macOS 13 or later.
For Linux ARM64, see the [preview instructions](docs/install.md#linux-arm64).

```sh
curl -fsSL https://pel.sh/install | sh
export PATH="$HOME/.pel/current/bin:$PATH"
```

## Getting started

Build and run [`upcase`](examples/upcase/main.pel) in a fresh directory.

```sh
tools="$HOME/.pel/current"
cd "$(mktemp -d)"
cp -R "$tools/share/pel/examples/upcase" hello
pel build hello
case "$(uname -s)" in
  Darwin) printf 'Hello, Pel!\n' | hello/build/hello ;;
  Linux)  printf 'Hello, Pel!\n' | hello/build/hello.linux ;;
esac
pel report hello
```

The program prints `HELLO, PEL!`. The report shows what Pel proved for each target.

[Project structure](docs/language.md) · [Independent verification](docs/delivery.md)

## Related work

Pel builds on [proof-carrying code](https://homes.cs.washington.edu/~mernst/teaching/6.893/readings/necula-popl97.pdf)
(Necula, 1997) and [certifying compilers](https://people.eecs.berkeley.edu/~necula/Papers/certcomp_pldi98.pdf)
(Necula and Lee, 1998). Its verifier can check
[compiled and handwritten code](https://pel-lang.org/notes#copy)
against the same contract.

---

[Further reading](https://pel-lang.org/references) · [Contributing](CONTRIBUTING.md) · [MIT](LICENSE) · [Notices](docs/notices.md)
