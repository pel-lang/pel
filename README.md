# Pel

[Pel](https://pel-lang.org) is an experimental systems programming language
with [proof-carrying binaries](docs/executables.md). The compiler uses
function contracts to guide [optimization](https://pel-lang.org/#optimization).

[Language guide](docs/language.md) · [Tutorial](docs/tutorial.md) ·
[Reference](docs/reference.md) · [Examples](examples/README.md)

## Installation

The [preview](docs/install.md) runs on Apple silicon with macOS 13 or later.
The [installer](https://pel.sh/install) checks the download against a pinned
SHA-256 hash. This build is not notarized.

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
printf 'Hello, Pel!\n' | hello/build/hello
pel report hello
```

The program prints `HELLO, PEL!`. The report shows what Pel proved for
each target. You can [verify the Linux ARM64 binary](docs/delivery.md)
without the compiler.

---

[Contributing](CONTRIBUTING.md) · [MIT](LICENSE) · [Notices](docs/notices.md)
