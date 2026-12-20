# Contributing to Pel

[Bug reports](https://github.com/pel-lang/pel/issues) and
[pull requests](https://github.com/pel-lang/pel/pulls) are welcome.
For code changes, tell us why you made the change and how you tested it.

If the verifier appears to accept an invalid proof or the wrong executable,
keep the bundle, policy and verification receipt. Ask for a private contact
in an issue without posting the reproducer or sensitive details.

For other bugs, include a small example, your Pel version, host and target,
the commands you ran, and the expected and actual results. For failed proofs,
include the relevant `failed_goals` from `pel build DIR --json`. Remove
private paths and data before posting.

## Local checks

On Apple silicon, install the [build tools](docs/install.md#build-from-source)
and run these commands from the repository root.

```sh
cargo test --workspace --release --locked
python3 -IB hol/ga.py preview
```

The preview checks verify two Linux executables against the same policy
on macOS. They also test rejection of incorrect code and modified binaries.
