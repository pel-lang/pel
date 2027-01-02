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

## Edit an application with more than 100 functions

Run from this checkout. Use a fresh output directory each time. The optional
`--tree DIR` and `--baseline DIR` select built trees. Both use the same
example sources from this checkout. The toolbox includes this checkout's
slice helpers as a local module so that both compilers see the same
generic comparisons. Each uses its own remaining standard library.

```sh
python3 -IB core/benchmarks/feedback/watch.py --out build/watch --quick
python3 -IB core/benchmarks/feedback/watch.py --out build/requests --requests --quick
```

The default runs `pel check DIR after delimiter field mask --exact-result
--watch --json`. The second command needs tools with `check --requests`.
It sends an explicit request after each save and repeats it without
changing any file. An identical save produces no reply in watch mode. That
series measures a whitespace change with unchanged code as a separate
proxy. Only the requests series measures identical inputs.

The [toolbox](toolbox) dispatches to eight real examples and two binary
filters. The harness adapts the entry names and argument indexing so all
commands work in one executable. Each fresh build must have at least 100
distinct Pel functions reachable from `main` in the call graph, excluding
external bindings and counting generic specializations together. Functions
later inlined still count. The report also counts the specialized bodies.

Omit `--quick` for two sessions per build in the order above. Each session
includes 31 new single-function changes, 31 repeats or whitespace saves,
eight returns to earlier text, a cold start, an imported constant change,
a caller edit, a declaration change and two false claims with repairs.
The 31 edits change the choice among duplicate starts, record separators,
guarded byte reads, packed field offsets and byte order, and bitwise
updates to a prefix of a mutable slice. Each must produce a previously
unseen declaration, policy, machine image and executable for that session.

The clock starts at process launch for the cold sample. Later samples
start just before atomic replacement or the explicit unchanged request
and end at the complete JSON reply. Shared proofs and saved model reuse
are disabled. The driver waits for the watcher to be ready before saving
again. `--quick` uses seven new edits and one session per build. It skips
the idle check, as does `--idle 0` for local development.

Outside the timed run, each distinct edition is built separately and its
four commands are checked against Python results. The driver checks the
complete expected declarations, the named object and executable bytes,
the linked receipt and which proof inputs changed. A false postcondition
must be refused without a receipt for that function. The other three
functions must still verify. Only these functions under their stated
conditions get checked receipts. The rest of the application stays open.

One native check illustrates that limit. At offset zero the original
`location` command returns line 1, column 1 on the test index. After the
edit to `after`, a lower bound of zero satisfies its new contract. The
caller still subtracts one to find the preceding line. The test requires
that command to fail with no output on this input.

Per-session JSON lines retain the source digests, elapsed time and raw
replies. `summary.json` records median and nearest-rank p95 by case, wall
and CPU time and sampled peak process-tree memory. Session totals include
startup, the driver and shutdown, including a final 25 ms check for
extra watcher output before Ctrl-C. `fresh` combines only the new edits.
Proof reuse and whole-receipt reuse are distinct. Placement counters
measure the final receiver pass. It can reuse proofs checked earlier in
the same request, so zero replayed steps can accompany a new proof.
Requests also report compiler reuse for builds. For comparisons, each
build must match its own fresh executable and repeat its claims. Different
builds can emit different instructions.
