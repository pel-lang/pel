# Reader benchmark

On Apple silicon, run from the repository root on an idle machine.

```sh
sh core/build.sh
python3 -IB benchmarks/readers/run.py build/readers
```

Choose a fresh output directory. Add `--quick` to run a smoke test. A full
run uses three cold compiler launches per build type and twelve rounds in
rotating order. The harness calls each implementation on 256 deterministic
inputs per case, compares the answers and warms up before timing. All Pel
functions come from [source](../../core/examples). Each linked image is
checked against its proof before timing.

The harness measures time per call in nanoseconds. In `readings.json`,
divide `units` by `ns` for billions of calls or scanned bytes per second.
`cpu` is process CPU time in nanoseconds per batch. The `runs` entries
report wall time, CPU time and sampled peak memory for each process group.
`sizes` gives function text spans in bytes, including any alignment up to
the next symbol in C and Rust objects. Inspect `asm.txt` for final instructions.

C and Rust each compile a single file to an object. Sum the six `raw`
entries for Pel compilation to flat images. The separate `pel-proof` run
compiles the same functions in a fresh session, builds the shared model,
replays the proofs and exports the bundles. Linking is outside both timings.
All implementations may assume a valid index for `lookup`. Search includes
starts beyond the end of the input. The two search lengths use the same code.
