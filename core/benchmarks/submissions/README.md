# Proof replay

Measure the cost of checking several implementations of the same statement.
Build the standalone verifier with `sh core/check/build.sh`. Supply a local
profile, its approved identifier, and one or more submission directories.
The [submission guide](../../check/README.md) prepares these inputs.

```sh
python3 -IB core/benchmarks/submissions/run.py "$work/claim" "$pin" \
  "$work/compiled" "$work/library/hand" "$work/direct" --out "$work/timings"
```

Use `--python` to measure the independent Python verifier. Add `--batch`
to compare fresh processes with a session that reads the local profile
on every request. The default session pins a single profile at startup.

Run on an idle machine. The default runs four rounds, alternating which
mode starts first. Add `--quick` for a single round. Each mode processes
the packages in the given order and immediately repeats each one. Fresh
checks start a new verifier each time. Resident checks share a single
process for the round. Supply successive versions of a proof to measure
how much work survives an edit.

The clock includes hashing the request, sending it, receiving the result
and checking the claim, image and evidence identifiers. Pinned startup
is timed separately. Batch mode has no initial handshake, so its first
request includes the first profile check. The harness compares complete receipts across modes
and rounds. No submitted code runs. Both modes use proofs that already
exist, so these timings exclude compilation and proof generation.

The output directory must be new. Each run records individual requests,
receipts and reused proof steps. `summary.json` reports median and p95
latencies for the first and repeated checks, the fraction of steps reused
including the profile, and wall time, CPU time and sampled peak memory
for each run including its Python driver. A short series can confirm
agreement but gives a poor estimate of the latency distribution.
