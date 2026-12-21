# What the proof covers

Use `pel report hello` to see the targets and claims for a particular build.
The [tutorial](tutorial.md) uses the batch entry point. The source build
also supports [Linux ARM64 commands](#command-results).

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

The macOS batch program exercises that function. Its loader and startup code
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

## Command results

For a [command](reference.md#commands), the Linux entry code copies the
argument strings into a 1 MiB region and gives `main` a separate 1 MiB
workspace. A command may read and write while it runs. The entry code
interprets the result `r` when `main` returns.

| Result | Action |
| --- | --- |
| `0` | Exit with status 0. |
| 1 through 1048576 | Write the first `r` workspace bytes to standard output and exit with status 0 on completion. |
| Above `1048576` | Exit with status `min(r - 1048576, 125)` without a final write. |

The final write may take several calls. Each successful call must make
progress. A zero-byte result or an error stops the flush with status 2.
The bytes already written form a strict prefix of the requested output.
These rules apply only to the flush after `main` returns.

Status 2 is ambiguous. It can also come from `return 1048578;` or an
oversized argument block. With an empty trace, status 2 alone gives no
guarantee that `main` returned or even ran.

`program_contract` covers the linked code. The [entry proof](../pel/src/commandtraces.thy)
of `program_traces` includes the [argument](../prover/theories/argv.thy)
and [output](../prover/theories/stream.thy) routines. `program_status`
relates exits to the contract under the same machine and entry assumptions.
It admits three cases for status 2 over the preceding trace. The trace
can be empty, contain an incomplete flush, or end at a return whose
encoded exit status is 2.

The [entry model](../prover/theories/argv.thy) assumes the proved code is
loaded at an aligned address and protected from writes. It requires a
16-byte aligned stack pointer, the stack space in the policy and two
separate 1 MiB read-write regions outside that stack frame. The argument
count, pointer table and zero-terminated strings must be readable and
protected from writes. Address calculations must fit in a machine word.

The [system call model](../prover/theories/trace.thy) tracks opens since
entry. This set starts empty even if the process inherits descriptors.
A successful open must return a number outside the tracked live set.
The model treats reads on 0 and writes on 1 as standard I/O. It does
not reserve these numbers or establish what any descriptor refers to.
Repeated successful status queries for an open keep the first 16 bytes
of identity data stable.

On a successful open, every byte of the path through its first zero
must be readable. The address of that zero must fit in a machine word.
The model does not record how far the system read on a failed open.

Read and write results may be short or zero. A raw error is a signed
value from −4095 through −1. The model assumes unchanged user memory on
error. Failed reads, writes, opens, status queries and truncations add no
event. A failed close records a failure and retires the descriptor from
the tracked set. Signals, other error conventions and changes to user
memory on failure fall outside these guarantees.

A command marked `may not return` can keep running. For the file examples,
`program_allowed` permits an ongoing trace of system events. The full
relation in `program_ensures`, including the close obligations, applies
when `main` returns. It gives no deadline for closing a descriptor.

### What file observations mean

The [I/O observations](reference.md#observing-io) describe a sequence of
events. When [filecmp](../examples/filecmp/main.pel) reports equality,
it has selected two distinct descriptors, even for identical paths.
The two sessions account for all successful opens, successful reads
and close attempts. Their observed bytes agree and each final read
returned zero bytes. The files may change between reads.

[Bytecount](../examples/bytecount/main.pel) reports the total number of
bytes observed across successful file reads. Its aggregate counts do
not associate each read with a particular path.

[Filecopy](../examples/filecopy/main.pel) checks the two observed file
identities before calling its [copy routine](../examples/filecopy/fd_replace.pel).
That routine returns before truncating or writing if the first read
fails. The command postcondition alone cannot order events on different
selected sessions. Opening the destination can still create an empty
file. A successful read of zero bytes allows truncation to zero. A later
failure can leave just a prefix. The copy is not atomic.

Interpreting the observations as file contents depends on how the system
resolves paths, reports identities and handles concurrent changes. The
proof makes no durability guarantee.

## What the recipient must decide

- Does the reviewed contract describe the intended behavior? A specification
  that permits several outputs can admit several correct implementations.
- Does the model describe the deployed instruction set, loader, memory and
  system calls? The operating system and physical processor are outside the proof.
- Are the verifier, the approved axioms and the retained policy trustworthy?
  Check the policy and verifier identities independently of the candidate.

A change to the machine or system call model requires a new policy review,
even when the source contract stays the same. The [command model
reviews](../experiments/ga-trial/command-model.lock) pin the full policies
for the original trial and its revised contracts. The trial checks that
substituting the previous model and definition hashes yields each recorded
historical policy digest. The verifier always checks the actual policy.

The [delivery walkthrough](delivery.md) checks a specific file. Run the
verified bytes under the stated assumptions. Changing the executable or
replacing the policy changes what needs to be checked.
