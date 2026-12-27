# Arithmetic under a contract

Two Pel functions compute `(pos + delta) % size` and
`(pos + delta) / size` for a runtime width. Both require `pos < size`,
`delta <= size` and `size <= 2^63`. The sum fits in one word and the
quotient is at most one.

Run on AArch64 macOS or Linux with a C compiler and Rust installed.
Build the Pel tools with `sh core/build.sh`. Choose a new output directory.

```sh
python3 -IB core/benchmarks/arithmetic/run.py --out build/arithmetic --verify
```

The default compares the Pel compiler with optimized C and Rust. The
`-select` variants spell out the comparison and subtraction in those
languages. Each implementation guards the domain. Use
`--assume-inputs` in a separate run to let all implementations rely on
the caller. Only valid inputs are measured. There is no handwritten
assembly in this comparison.

- `--quick` runs one build and one trial per case as a correctness check.
- `--baseline PATH` includes a second built Pel checkout. It must support
  the same `pel build --library` invocation.
- `--verify` asks Pel to prove each current Pel object after measurement.
  A fresh recipient replays the proof with both checkers against a local
  declaration and the executable used by the timer. The proof covers the
  selected function. It leaves the driver and other implementations open.

Each trial warms up once and times 32 passes of 65,536 calls. The driver
checks every output after each pass against a Python calculation. The
`mixed` and `limits` cases supply independent inputs. In `chain`, the
previous answer determines the next position. Throughput on independent
calls and latency on a chain can tell different stories.

A full run rotates the implementations through every slot once for builds
and twice for execution. The terminal shows medians. `summary.json` contains
compiler versions and identities, build commands, machine words, linked
file digests and per-run measurements. Build time covers a fresh object
through the public command line. Link and proof time are excluded. Runtime
`ns` and `cpu_ns` measure the inner loop per call. The process totals include
startup, input and comparison. Peak RSS includes the driver and its arrays.

Open the object in a disassembler to see how each implementation computes
the quotient or remainder. For example, inspect
`build/arithmetic/advance/pel/body0.o` with `otool -tvV` on macOS or
`objdump -d` on Linux. The byte count is the extent of the named symbol.
Out-of-line failure routines can occupy additional space.
