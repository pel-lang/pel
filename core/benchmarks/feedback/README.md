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
