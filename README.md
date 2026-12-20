# Pel

[Pel](https://pel-lang.org) is an experimental systems programming language
with proof-carrying binaries.

The goal is to let the compiler optimize aggressively without asking you
to trust it.

A function’s contract describes its inputs, its return value, and the
memory it may change. Pel uses these facts to remove unnecessary
instructions, then proves that the machine code satisfies the contract.
You can [check the proof independently](#check-the-binary).

## Contracts and optimization

```pel
pub fn index(x: usize, limit: usize) -> (r: usize)
    requires limit <= 256
    ensures x < limit ==> r == x % 256,
            x >= limit ==> r == 0
{
    if x < limit {
        return x % 256;
    }
    return 0;
}
```

In [this function](examples/decisions/index.pel), the caller promises
`limit <= 256`. Inside the `if`, the largest possible `x` is 255. With
`PEL_OPT=guided`, Pel drops `% 256` and returns `x` directly. The whole
function compiles to [three ARM64 instructions](https://pel-lang.org/#arm64).

[Raise the bound to 257](examples/decisions/index_edge.pel) and that
optimization would be wrong in exactly one case. When `x = 256` and
`limit = 257`, the result must be zero.

## Try it

The [preview](docs/install.md) runs on Apple silicon with macOS 13 or later.
The [installer](https://pel.sh/install) checks a pinned SHA-256 digest.
This build is not notarized.

```sh
curl -fsSL https://pel.sh/install | sh
export PATH="$HOME/.pel/current/bin:$PATH"
```

Build [`upcase`](examples/upcase/main.pel) in a fresh directory.

```sh
tools="$HOME/.pel/current"
cd "$(mktemp -d)"
cp -R "$tools/share/pel/examples/upcase" hello
pel build hello
printf 'Hello, Pel!\n' | hello/build/hello
pel report hello
```

The program prints `HELLO, PEL!`. The report shows
[what Pel proved](docs/executables.md) for each target. The preview
covers batch programs with inputs under 1 MiB.

## Check the binary

The standalone verifier, `pel-verify`, checks the exact bytes of the Linux
ARM64 executable against a policy you keep separately. It runs without
the source code or the compiler.

[Verify the example](docs/delivery.md) in the same shell, then try changing
one bit in the executable. Creating the policy requires Python 3.10 or later.

---

[Language guide](docs/language.md) · [Tutorial](docs/tutorial.md) ·
[Examples](examples) · [Report a bug](CONTRIBUTING.md) ·
[MIT](LICENSE) · [Notices](docs/notices.md)
