# Time a verified edit

Build the tools with `sh core/build.sh` in each checkout. Run this script from
the checkout under test. The optional baseline must support the same examples
and receipt format. Choose a new output directory.

```sh
python3 -IB core/benchmarks/feedback/run.py --baseline ../previous --out build/edits
```

On an idle machine the harness alternates four fresh sessions in baseline,
current, current, baseline order. Omit `--baseline` for two sessions on the
current build. Use `--quick` for three edits per case and one session per
build to check the setup.

Each session starts with a cold request, then makes 24 changes each to a
function body, a postcondition, a search literal, a journal format, a record
size limit, a caller two levels above a copy routine, a field delimiter and
a delimiter under a fold result.
The record edit changes both the early return condition and its public
guarantee. The field edit changes the search and its contract while keeping
the comparison routine fixed. The `result` edit changes a caller that
returns the decimal value of its first field and keeps the parser fixed.
The series also repeats requests,
renames a bound variable, and tries to submit a scanner for the wrong format.

A sample covers a full request through independent machine-code replay. A
format change includes deriving fresh source from the relation. A caller
edit includes constructing and checking the linked image. Each process reads
identical example bytes. The harness compares all receipt fields except
timings across sessions and checks the inputs and tool binaries for changes.
A different proof or unexpected cache hit fails the comparison.

`summary.json` records the median and nearest-rank p95, cache counts, replayed
steps, wall time, process-tree CPU time and sampled peak resident memory.
Each session also records individual requests and receipts. The first request
excludes session startup. The process totals include startup and teardown.
These workloads cover small programs and short call chains.

## Check a linked component after each save

Build each checkout as above. Run on the target machine with a new output
directory. Use `--quick` for three edits per workload and one round per
build. The optional `--baseline` uses the same order as above.

```sh
python3 -IB core/benchmarks/feedback/linked.py --out build/linked --quick
```

Each workload starts `bin/pel check --component offset --watch --json` on a
program that prints one byte. The imported function must return a value
between `x` and `x + 64` for `x <= 1000`. A full round makes 32 saves per
workload under that fixed contract.

- `body` changes the addition from 1 through 32. Each edit must produce
  distinct instructions, a fresh proof and a different executable.
- `unchanged` varies whitespace to trigger a save with identical code.
  The proof must be reused and the executable must stay identical.
- `caller` changes the argument. The checker must accept the same proof
  against a different executable each time.
- `invalid` adds 65 through 96. Each refusal must identify the failing
  postcondition and contain no receipt.

The harness checks the saved inputs and compares each accepted reply with
a separate build and execution for that offset and argument. These checks
run outside the measurements. Only the linked function gets a receipt.
The caller and program remain open.

Each JSON line records the edit, input digest, elapsed time and reply.
`summary.json` reports median and nearest-rank p95 from atomic save through
the JSON response. It lists the initial check with startup separately.
Per-workload wall time, process-tree CPU time and sampled peak memory
include the driver, initial check and shutdown. The harness disables
the shared proof cache. Repeated runs of one build must have identical
receipts after excluding timings. Across builds it compares the model,
source obligations, policy, machine code, linked program and refusals.
Two producers can give different proofs of the same claim.
