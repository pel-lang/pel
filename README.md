# Pel

[Pel](https://pel-lang.org) is a systems programming language for building fast, verified software.

[Start here](docs/start.md) · [Tutorial](docs/tutorial.md) · [Reference](docs/reference.md) · [Programs](docs/programs/README.md)

## Design philosophy

1. Your code defines the program’s behavior.
2. [Contracts](docs/start.md#a-function-that-says-what-it-does) guide the [compiler’s search](docs/programming.md#what-a-contract-permits) for faster, equivalent implementations.
3. [Proofs](core/README.md) establish that the machine code satisfies the contract.

## Research questions

- Can contracts yield faster code than conventional compilers produce?
- Can we verify machine code [regardless of how it was generated](https://github.com/pel-lang/pel/blob/main/core/check/README.md)?
- Can verification keep up with development?

## Installation

Build from source on Apple silicon or ARM64 Linux with [Rust, Go, Python and a C toolchain](docs/install.md).

```sh
git clone https://github.com/pel-lang/pel
cd pel
sh core/build.sh
export PATH="$PWD/bin:$PATH"
```

The releases v0.1.x and the installer at pel.sh are an earlier design with another
language, with its source at commit [ae1c5f58](https://github.com/pel-lang/pel/tree/ae1c5f58).

## Getting started

Try a [file reader](examples/cat/main.pel) or a [line filter](examples/reverse_lines/main.pel).

```sh
pel run examples/cat -- README.md
printf 'one\ntwo\n' | pel run examples/reverse_lines
```

[Write a program](docs/programming.md) with modules, generic collections and scoped
resources. You can run it with open obligations and [check a function in the linked
executable](docs/programming.md#checking-a-linked-function).
A recipient can [replay the proof](docs/replay.md) without the compiler or prover.

The [key-value server](examples/kv/README.md) combines TCP, a byte map and
file snapshots. Try it with a Python client or `redis-cli`, then
[export a snapshot](examples/kv_dump/README.md) as a stream of RESP2 requests.

[Relief](examples/relief/README.md) ranks peaks and basins in parallel.
It includes a sample elevation grid.

For a whole-program proof, try [json_check](core/examples/json_check.pel).

```sh
pel build core/examples/json_check.pel
echo '{"a": [1, 2]}' | ./json_check
pel check core/examples/json_check.pel
```

The program prints `valid`. Its machine code stays inside its memory, makes only
the declared system calls and prints `valid` only for texts its definition of JSON
accepts. `pel check` reports the scope of the proof.

The [start page](docs/start.md) goes from here to a first program of your own.

Pel is an experiment. The language still changes, and the
[limits](core/README.md#trust-boundary) of what is proved are part of its documents.

## Related work

Pel builds on [proof-carrying code](https://homes.cs.washington.edu/~mernst/teaching/6.893/readings/necula-popl97.pdf)
(Necula, 1997) and [certifying compilers](https://people.eecs.berkeley.edu/~necula/Papers/certcomp_pldi98.pdf)
(Necula and Lee, 1998). Its verifier can check
[compiled and handwritten code](https://pel-lang.org/notes#copy)
against the same contract.

---

[Further reading](https://pel-lang.org/references) · [Contributing](CONTRIBUTING.md) · [MIT](LICENSE) · [Notices](docs/notices.md)
