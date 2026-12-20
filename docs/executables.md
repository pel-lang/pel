# What the proof covers

Use `pel report hello` to see the targets and claims for a particular build.
This page describes the batch entry point used by the [tutorial](tutorial.md).

```pel
pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)
```

The input and output buffers occupy separate regions. The input must be
shorter than 1 MiB. The output buffer holds 1 MiB. The function returns the
length of the prefix to write.

## The compiled function

`program_machine_code` relates the instructions of `main` to its contract.
It assumes that the code is loaded at an aligned address, the arguments
satisfy `requires`, the slices have the required permissions and separation,
and the stack has enough room. The proof covers the return value, postconditions,
preserved registers and memory outside the permitted writes.

The macOS program exercises that function. Its loader and startup code
remain part of the assumptions for the local run.

## The Linux ARM64 executable

For the split-buffer example, `program_traces` covers the entry code as well
as `main`. The [entry proof](../pel/src/traces.thy) uses the
[trace model](../prover/theories/trace.thy) for reads, writes and exit.
The model allows short transfers and errors.

For every reachable trace, the bytes written so far must agree with a prefix
of an output allowed by the contract for the input. On a successful exit they
must form a complete allowed output. A partial write or an environment that
never completes a read can prevent successful completion. The theorem supplies
no wall-clock deadline.

## What the recipient must decide

- Does the reviewed contract describe the intended behavior? A specification
  that permits several outputs can admit several correct implementations.
- Does the model describe the deployed instruction set, loader, memory and
  system calls? The operating system and physical processor are outside the proof.
- Are the verifier, the approved axioms and the retained policy trustworthy?
  Check the policy and verifier identities independently of the candidate.

The [delivery walkthrough](delivery.md) checks a specific file. Run the
verified bytes under the stated assumptions. Changing the executable or
replacing the policy changes what needs to be checked.
