# Pel

[Pel](https://pel-lang.org) is an experimental systems programming language
with [proof-carrying binaries](#check-the-binary). The compiler uses
function contracts to guide optimization.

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

The precondition `limit <= 256` guarantees that `x` is at most 255
inside the `if`. With `PEL_OPT=guided`, Pel drops `% 256` and compiles
[the function](examples/decisions/index.pel) to three ARM64 instructions.

With [a bound of 257](examples/decisions/index_edge.pel), the same function
body compiles to [seven instructions](https://pel-lang.org/#arm64).
When `x = 256` and `limit = 257`, the function must return zero.

## Two ways to copy bytes

The [Pel loop](examples/exact_copy/copy.pel) copies one byte at a time.
The [handwritten ARM64 loop](examples/wordcopy) copies eight at a time,
then copies any remaining bytes individually.

Each Linux binary has its own proof. `pel-verify` checks both against
[the same policy](https://github.com/pel-lang/pel/blob/v0.1.1/hol/ga.py#L737-L749).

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
[Examples](examples) · [Contributing](CONTRIBUTING.md) ·
[MIT](LICENSE) · [Notices](docs/notices.md)
