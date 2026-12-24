# Contributing to Pel

[Bug reports](https://github.com/pel-lang/pel/issues) and
[pull requests](https://github.com/pel-lang/pel/pulls) are welcome.
For code changes, tell us why you made the change and how you tested it.

If the verifier appears to accept an invalid proof or the wrong executable,
keep the bundle, policy and verification receipt. Ask for a private contact
in an issue without posting the reproducer or sensitive details.

For other bugs, include a small example, your Pel version, host and target,
the commands you ran, and the expected and actual results. For failed proofs,
include the output of `pel check FILE --verbose`. Remove private paths and data
before posting.

## During development

[Build Pel](docs/install.md), then start with the affected program and a case
that should fail.

```sh
cargo test --workspace --release --locked
python3 -IB core/tests/command.py
python3 -IB core/tests/verification.py Verification.test_library
```

`python3 -IB core/tests/parallel.py` runs all core tests. That takes hours on a
small machine the first time. Later runs take proofs from the cache.

A change to the compiler needs both: the proofs, and programs that run. A failing
case must fail for the reason that you mean. A timeout or a parser error tells
little about a proof.

## Pull requests

CI runs only the Rust tests. The maintainers run all tests on Linux ARM64 and on
macOS before they merge.
