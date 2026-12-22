# Reader and slice benchmarks

On Apple silicon, run from the repository root on an idle machine.

```sh
sh core/build.sh
python3 -IB benchmarks/readers/run.py build/readers
python3 -IB benchmarks/readers/run.py build/readers-scalar --scalar
```

The second run disables block transfers and packed byte comparisons
throughout the Pel call chain. Both runs prove their own linked images
against the same source contracts. Explicit integer reads keep their
specified width in both runs. The `scalar` field records the chosen mode.

Choose a fresh output directory. Add `--quick` to run a smoke test. A full
run uses three cold compiler launches per build type and twelve rounds in
rotating order. The harness calls each implementation on 256 deterministic
inputs per case, compares the answers and output bytes and warms up before timing. All Pel
functions come from [source](../../core/examples). Each linked image is
checked against its proof before timing.

The harness measures time per call in nanoseconds. In `readings.json`,
divide `units` by `ns` for billions of calls or bytes per second.
`keys` and `block` count positions examined. `match`, `header` and `record`
count calls. Copies count bytes written.
`cpu` is process CPU time in nanoseconds per batch. The `runs` entries
report wall time, CPU time and sampled peak memory for each process group.
`sizes` gives function text spans in bytes, including any alignment up to
the next symbol in C and Rust objects. Pel sizes count instruction bytes.
`placement` gives linked symbol addresses, including the effects of alignment.
Inspect `asm.txt` for final instructions.

C and Rust each compile a single file to an object. Sum the twelve `raw`
entries for Pel compilation to flat images. The separate `pel-proof` run
compiles the same functions in a fresh session, builds the shared model,
replays the proofs and exports the bundles. Linking is outside both timings.
All implementations may assume a valid index for `lookup`. Search includes
starts beyond the end of the input. The two search lengths use the same code.

The `header` case checks a ten-byte prefix. The `block` case searches
for a seven-byte delimiter among near matches. The `record` case reads
an unaligned little-endian length field and checks that the entire
record fits. Inputs include truncated fields and oversized payloads.

The `keys` case compares equal, unequal and truncated slices up to 255 bytes.
The `match` case compares full keys for equality. The `guarded` case mixes
successful copies with insufficient capacity and lengths above 255. Both
use compiled Pel callers. The Pel symbol spans and build times include
their callees. C and Rust may inline a callee or use a library routine.

The `values` and `bulk` cases copy up to 255 bytes and 512 to 4096 bytes,
respectively. The destination has space for the source and never overlaps it.
C uses `memcpy` and Rust uses `copy_nonoverlapping`. Both may call a system
routine. The timing includes its cost. Object sizes exclude external routines.
