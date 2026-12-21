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

## During development

On Apple silicon, install the [build tools](docs/install.md#build-from-source).
Start with the affected program and a case that should fail. For example,
to check an edit to a Linux command, run these from the repository root.

```sh
sh hol/tools.sh --iterate
project=examples/echoarg
bin=target/iterate
"$bin/pel" build "$project"
python3 -IB hol/roundtrip.py "$project" "$project/build"
python3 -IB hol/checkall.py --go "$bin/pel-check" --py all "$project/build" \
  --image "$project/build/program.holproof" program_machine "$project/build/program.bin" \
  --image "$project/build/traces.holproof" linux_machine "$project/build/linux.bin"
```

Rebuild the tools after changing the compiler, prover or checkers. When editing
Pel source, reuse the tools and build directory. The last two commands read the
contract back from the generated logic and replay both the program and its
Linux entry code. Check that the rejection concerns the intended obligation.
A timeout or a parser error tells you little about a proposed proof.

## Pull requests

CI runs the compiler and prover tests alongside a job that builds the tools,
verifies the delivered images and checks the macOS package. To reproduce the
core checks, run the following commands.

```sh
cargo test --workspace --release --locked
sh hol/tools.sh
python3 -IB hol/systems.py --phase utilities --cache build/ga-cache --jobs 2 --clause-times
python3 -IB hol/ga.py preview
```

The utilities check replays four command proofs in Go and Python and tests
modified contracts, images and policies. On a host without a Linux kernel,
these checks stop at the verified image. For changes to OS behavior, include
the relevant guest results with the PR. For changes to code generation or
incremental builds, include a comparison and the inputs you used.

## Release candidates

Maintainers run `hol/release.py --scale` on a fixed source snapshot with
the Linux builder and receiver, full replay coverage and isolated benchmarks.
Quick runs and CI timings are useful for diagnosis. Only complete measurements
on the release candidate count toward release budgets.

On a shared machine, use `--work DIR --timing-steps 0` to pause before the
first timed stage. Continue with the same paths and options, adding `--resume`
and setting `--timing-steps 1` for one fresh measurement at a time. A pause
returns status 75 and leaves `passed` false. Confirmations count separately.
Omit the limit to finish in one run. Keep development in another checkout.
