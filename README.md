# Pel

Pel is an experimental systems programming language. Its compiler uses
function contracts to optimize native code and produces machine-checkable
proofs that the resulting instructions satisfy those contracts.

This preview focuses on batch programs with inputs shorter than 1 MiB.
For these programs, recipients can verify the Linux ARM64 executable
without obtaining the source code or trusting the compiler.

## Contracts and optimization

In [`index`](examples/decisions/index.pel), `requires` states what the caller
must establish and `ensures` specifies the return value `r`.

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

In the first branch, `x < limit` and `limit <= 256` imply `x % 256 == x`.
With `PEL_OPT=guided`, Pel eliminates the remainder operation. In
[`index_edge`](examples/decisions/index_edge.pel), the weaker precondition
`limit <= 257` rules out this optimization. For `x = 256` and `limit = 257`,
the function must return zero.

## Independent verification

Pel bundles the executable with its proofs. The recipient keeps a separate
policy specifying the approved contract, machine model, axioms and resource
bounds. The standalone verifier, `pel-verify`, checks the proofs against
that policy and the exact bytes of the executable. Different implementations
can satisfy the same policy, each with its own proof.

The recipient must trust the verifier and the approved axioms, review the
contract and check that the [execution model](docs/executables.md) matches
the target system.

## Try it

Install the macOS preview on Apple silicon.
The installer checks a pinned SHA-256 digest. Apple has not notarized
this preview. See [installation](docs/install.md) for source builds,
updates and removal.

```sh
curl -fsSL https://pel.sh/install | sh
export PATH="$HOME/.pel/current/bin:$PATH"
```

Build and run a program that converts ASCII text to uppercase.

```sh
tools="$HOME/.pel/current"
cd "$(mktemp -d)"
cp -R "$tools/share/pel/examples/upcase" hello
pel build hello
printf 'Hello, Pel!\n' | hello/build/hello
pel report hello
```

The [`upcase` example](examples/upcase/main.pel) prints `HELLO, PEL!`.
`pel report` lists the claims proved for each target. On macOS the proof
covers the compiled function. On Linux ARM64 it also covers the entry code
and the program's calls to `read`, `write` and `exit`.

Continue in the same shell to [verify the Linux executable independently](docs/delivery.md).
Creating the policy requires Python 3.10 or later.

## Documentation

- [Language guide](docs/language.md)
- [Tutorial on loop invariants](docs/tutorial.md)
- [Examples](examples)
- [Testing and reporting issues](CONTRIBUTING.md)

## License

Pel is available under the [MIT license](LICENSE). See the
[third-party notices](docs/notices.md) for the examples and proof tools.
