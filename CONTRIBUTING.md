# Reporting an issue

We welcome [bug reports and documentation feedback](https://github.com/pel-lang/pel/issues).
During the preview we are not accepting pull requests.

Include the commit or release, the host and target, the smallest example you
can share, the commands you ran, and the expected and actual results.
For a failed proof, include the relevant `failed_goals` from
`pel build DIR --json` and any invariants or hints the example needs.
Remove private paths and data before posting.

If a verifier appears to accept an invalid proof or a different executable,
keep the original bundle, policy and verification receipt. Request a private
contact in an issue and leave out the reproducer and any sensitive details.

## Running the preview checks

On Apple silicon with the [build tools](docs/install.md#build-from-source) installed, run
these commands at the repository root.

```sh
cargo test --workspace --release --locked
python3 -IB hol/ga.py preview
```

The second command installs Pel in a temporary directory, runs the example
and checks two implementations against one policy. It also checks that an
incorrect implementation and a modified executable are rejected. The Linux
ELF is verified on macOS. Running it in a Linux guest is optional.
