# Compare three command-line programs

Run from the root of a Pel checkout or extracted source archive. Build the
tools once with `sh core/build.sh`. Use Python 3.10 or newer, Clang, Rust
1.83 or newer and the system `size` tool. Linux also needs GCC and GNU time
at `/usr/bin/time`. The runner uses the Python and Rust standard libraries.

For measurements, use a quiet Linux AArch64 machine. Reserve one CPU and
pin the runner to it. Replace 2 with an available, isolated CPU number.
Affinity alone cannot prevent other work on that CPU.

```sh
taskset -c 2 python3 -IB core/benchmarks/programs/run.py --out build/programs
```

For a correctness check on Apple silicon or Linux AArch64, run

```sh
python3 -IB core/benchmarks/programs/run.py --quick --out build/programs-check
```

Use a new or empty output directory on an executable filesystem. Both
commands compile the actual Pel examples with the default optimizer and
build the reference programs locally. Quick mode skips clocks and proofs.
It uses Clang and Rust on macOS and adds GCC on Linux.

## Check the inlined instructions

Use the results of either default run. This step reads the original
executables and leaves the measurement folder untouched.

```sh
python3 -IB core/benchmarks/programs/check_sites.py build/programs-check --out build/sites
```

The script compares each executable with its digest in `builds.json`,
locates instruction ranges and checks each proposal with the Go and Python
readers. It uses separate declarations from the example directories.

| Program | Claim at the selected instruction range |
| --- | --- |
| location | [Find the first greater offset](../../../examples/location/after.peli) in an ordered slice. |
| records | [Advance past the first newline](../../../examples/records/pop.peli) represented by a nonzero mask and clear its bit. |
| size_diff | [Compute the absolute difference](../../../examples/size_diff/difference.peli) of two sizes. |

Review the symbol, register assignment, offset and length of each match.
The claim assumes entry at that point with the specified inputs.
It leaves open how control reaches the range, the use of the result,
other implementations and the rest of the program. The number of matches
does not indicate how frequently they run.

The output retains a proof for each match. Matches for one declaration
share a checker session. Each reader replays the final proof and checks
the executable for every match. The `summary.json` file reports discovery,
proof and replay costs per program and reused steps per range. A failed
check leaves the timing run available.

## Compare calls to the checked functions

The default comparison leaves inlining to the compiler. To measure a
second build that keeps calls to the three selected functions, run the
following command after the default Linux run. Use a fresh directory.

```sh
taskset -c 2 python3 -IB core/benchmarks/programs/run.py --keep-calls \
    --expect build/programs/inputs.json --out build/programs-calls
```

This passes `--keep-call after` for location, `--keep-call delimiter`
for records and `--keep-call difference` for size_diff to both
`pel build` and `pel check`. The C and Rust compiler flags, input files,
workload order and sample counts stay the same. Both modes use the
ordinary size_diff objects as report inputs, even when the executable
doing the comparison keeps calls. Repeat any `--inputs` options in the
same order. Use `--quick --keep-calls` for an untimed check.

The location example exposes a guarded `after` entry for external
callers. With `--keep-call after`, the compiler can reuse the ordering
checks on the same read-only line starts when every live caller has
already performed them. Internal calls then target `pel_body_after`.
The benchmark requires that symbol for the kept build and `after` for
the default build. The other two symbols remain `delimiter` and
`difference` in both modes.

With `--keep-calls` the runner compares the source inputs and declarations
from `pel define` with and without the option. Only the function name in
the location declaration may differ. The rest of the declaration must
match byte for byte. Before running the workloads the runner checks
that the inspected object matches the build and the compiler reports
at least one direct branch to the selected symbol with no inlining flag.
A full run also requires the proof report to match the declaration,
object and branch count. Direct branches are static information about
the object. They do not prove that execution reaches the function or
that its callers are correct.

Keep the results separate. `pel_mode` is `default` or `keep-calls` in
the host, validation, sample, runtime and summary records. The build and
proof commands show the flags. The opt-in summary records each source
function, machine symbol and branch count in `calls`. Both modes can
use the same `inputs.json` on the same host and source tree.

## What runs

| Program | Input | Result |
| --- | --- | --- |
| [location](../../../examples/location) | `index` builds an index over the combined source text | File size and each line start |
| location | `scatter` asks for 131,072 byte positions including possible EOF | One-based lines and byte columns, in request order |
| location | `spans` asks for the start and exclusive end of 65,536 ASCII identifiers | The same format, with repeated offsets preserved |
| [records](../../../examples/records) | `theories` uses width 80 and `tools` uses 100 | Count, over-width count, maximum length and first maximum's offset |
| [size_diff](../../../examples/size_diff) | `program` compares the example's own objects built without and with search | All symbol sizes, ordered by descending absolute change with stable ties |
| size_diff | `large` compares two generated objects with 65,536 functions each | 73,728 rows including additions and removals |

The text comes from `compiler`, `core`, `hol`, `prover` and `tools`, excluding
this benchmark directory. The runner takes tracked files in a checkout,
or the corresponding files in a clean source archive. It concatenates
distinct file contents in path order within each group, theories (`.thy`)
first, then tools (`.py`, `.go`, `.h`, `.c`). The query generator samples
with replacement using a fixed seed. These are modeled requests.
Each lookup starts with the same independently generated index, checks
the index and every request, builds any auxiliary directory, then writes
the whole answer. Index construction is measured separately.

The common object format is little-endian ELF64 for AArch64. On Linux,
`program` uses the objects from `pel build --objects`. On macOS, the
compiler emits Linux objects for this input and all the executables run
natively. Pel also reads Mach-O. The reference readers cover ELF only.
The generated objects exercise more symbols and tied changes than the
small, real pair. Their construction and the extra build without search
are input preparation. Only one Pel executable per program is timed.

## Add a held-out input

Append `--inputs DIR` once per directory. Supply any complete pairs of
regular files below. The runner appends these cases to the built-in set
in directory argument order and derives the answers independently.

| Files in DIR | Contents |
| --- | --- |
| `source`, `offsets` | Source bytes and a sequence of little-endian unsigned 64-bit byte offsets up to and including EOF. Adds both an index and a lookup case. |
| `records`, `width` | Stream bytes and an unsigned decimal width in a text file. |
| `before.o`, `after.o` | Two AArch64 ELF relocatable objects in the common format. |

To freeze a set before measuring, run the quick command on Linux with the
extra inputs. Supply the same directories in the same order and add
`--expect build/programs-check/inputs.json` to the measurement command.
The runner rejects changed inputs, expected answers, variant lists,
benchmark code or example and library sources before warming the
programs. Keep the source tree and toolchain fixed.
The output directory contains copies of inputs and answers. Keep it
private if any input is private.

## Implementations and checks

C uses `-O3 -mcpu=native` with each compiler. Rust uses native CPU tuning,
optimization level 3, LTO, one code generation unit and aborting panics.

- For line indexing and records, ordinary scans compete with explicit
  NEON scans of 64 bytes at a time. Records use 64 KiB blocks. Each
  partial final record counts. LF belongs to the record it terminates.
- Lookup uses fixed-width binary search, eight searches interleaved, or
  eight searches with a directory of up to 32,768 buckets. Every bucket
  starts at the preceding line start or zero. The maximum bucket span
  bounds every search. Clamping the initial slot keeps that span inside
  the table. Each step shrinks the range to its upper or lower half,
  retaining the last start at or below the offset, including duplicate
  starts. A scalar search handles the tail. The two batched programs use
  the same NEON index builder, so only the plain batch build represents
  it for index timing.
- Size reports use an open-addressed map and stable radix passes in C
  and a `HashMap` and stable key sort in Rust. Repeated names accumulate
  in first-seen order.

All comparisons assume stable readable regular files, successful
allocation and a writable regular output file. The file and allocation
strategies may differ. C sizes the index command's input with `fstat`.
Rust uses `fs::read`. Pel uses `fstat` and the current file offset for a
bounded allocation hint, then reads to EOF. The comparison does not
establish equal behavior on memory exhaustion, changing files, stream
devices or partial output failures.

Before timing, every variant must match Python's expected exit status,
stderr and stdout on the workloads and controls. Controls cover empty
inputs, duplicate starts, truncated and out-of-range requests, records
crossing block boundaries, invalid widths, duplicate symbols, stable
ties, bad object data, missing files and usage errors. Every warmup and
measured execution gets the same byte-for-byte checks.

## Read the results

`host.json` records tool identities and source digests. `builds.json`
records commands, executable and object identities, file sizes and linked
machine text bytes. A measured build includes one fresh compile and link,
plus object export for Pel. Runtime linkage differs across languages.
Build observations are single samples. `inputs.json` describes the cases
and hashes their files and answers. `validation.json` records the checks.

The Linux run warms each program with a checked invocation under GNU
time to record peak RSS in KiB separately from the timing loop. The
runner interleaves workloads and rotates variants through every position
and ordered predecessor pair. Each input gets at least 12 rounds per
variant. Each process runs once per round. `samples.jsonl` keeps all
observations, including faults, context switches and output digests.

Wall time uses `CLOCK_MONOTONIC_RAW` from process launch through
`wait4`. Child CPU time sums user and system time. The interval includes
startup, warm file reads, validation, allocation, computation, output
writes and exit. Parent redirection setup and result checking are outside
it. There is no `fsync`. The raw `wait4` RSS can include launch overhead.
Use `peak_kib` from the separate run for comparisons.

`runtime.json` gives medians and rates in input bytes, offsets or
qualifying symbols per wall and CPU second. The fastest reference for
each case has the lowest median wall time. **Ratio** divides Pel's
median by that reference's median. Values below one favor Pel. The
overall ratio takes geometric means within each program and then across
the three programs. **Paired** takes the median of same-round time ratios.
The interval uses binomial order statistics for a two-sided confidence
level of at least 95% under independent rounds. It describes that pair.
It does not adjust for reference selection, multiple comparisons or
host drift. Repeat close results on a fresh host. A complete run also
writes `summary.json`. If a subsequent proof fails, the runtime data
remains available separately.

After timing, `pel check` rebuilds and checks the selected implementations
of `after` and `delimiter` with `--exact-result`, and `difference` against
its postconditions. `summary.json` includes the check command costs and
reports. The runner compares each receipt with the proposed declaration,
the measured executable, its object and the named function bytes.
A check covers the named symbol under its stated assumptions. For the
kept location build this covers `pel_body_after` and leaves the guarded
`after` entry open. Inlined copies, callers, file handling and the
complete programs remain open. Check time includes rebuilding and may
include reuse of model proofs.
