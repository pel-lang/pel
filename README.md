# Pel

[Pel](https://pel-lang.org) is an experimental systems programming language
with [proof-carrying binaries](docs/executables.md). The compiler uses
function contracts to guide [optimization](https://pel-lang.org/#optimization).

[Language guide](docs/language.md) · [Tutorial](docs/tutorial.md) ·
[Reference](docs/reference.md) · [Examples](examples/README.md)

## Installation

The published v0.1.1 [preview](docs/install.md) runs on Apple silicon with
macOS 13 or later. For Linux ARM64, use the [preview artifacts](docs/install.md#linux-arm64).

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

The program prints `HELLO, PEL!`. The report shows what Pel proved for
each target. You can [verify the Linux ARM64 binary](docs/delivery.md)
without the compiler.

## Related work

Pel builds on [proof-carrying code](https://homes.cs.washington.edu/~mernst/teaching/6.893/readings/necula-popl97.pdf)
(Necula, 1997) and [certifying compilers](https://people.eecs.berkeley.edu/~necula/Papers/certcomp_pldi98.pdf)
(Necula and Lee, 1998). Its verifier can check
[compiled and handwritten code](https://pel-lang.org/#copy)
against the same contract.

[STOKE](https://arxiv.org/abs/1211.0557) searches for faster x86-64 code.
For LLVM IR, [Souper](https://arxiv.org/abs/1711.04422) synthesizes optimizations
and [Alive2](https://users.cs.utah.edu/~regehr/alive2-pldi21.pdf) performs bounded
[translation validation](https://link.springer.com/chapter/10.1007/BFb0054170).

---

[Contributing](CONTRIBUTING.md) · [MIT](LICENSE) · [Notices](docs/notices.md)
