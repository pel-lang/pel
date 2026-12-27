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

[Build Pel](docs/install.md). Start with a program that uses the change.
Include a failure case and check why it failed.

```sh
pel check --types examples/cat
cargo test -p pel-compiler --locked
python3 -IB core/tests/applications.py
```

For a change to machine-code claims, check the actual bytes with an independent
verifier. Include a case where the code or declaration differs and the verifier
must refuse the proof. Describe any open obligations in the pull request.

CI runs the Rust workspace tests, builds and runs Pel programs, and checks a
linked component on ARM64 Linux. The full core suite is available with
`python3 -IB core/tests/parallel.py` and can take hours on a cold cache.
