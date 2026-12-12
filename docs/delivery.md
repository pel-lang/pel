# Deliver a checked program or library

A reviewer keeps a policy. A producer can then send different implementations.
The receiver checks each candidate against that same policy, including the
definitions behind the theorems and the bytes that will run. This workflow does
not require the receiver to build Pel or trust a producer's build receipt.

## Produce and receive

The producer runs the following after building under the approved contract.

```sh
pel pack hello -o hello.pack
```

Packing collects the ELF and proof files. Verification is still pending.
For the receiver, copy just the candidate and use an independently obtained
verifier and the previously retained policy. On macOS use `bin/pel-verify`.
On Linux ARM64 use `share/pel/linux-arm64/pel-verify` from the installation.
The latter is a static Linux binary. Neither needs Pel, a prover, Python, the
project sources or the producer's cache.

```sh
pel-verify hello.pack --policy reviewed.json --extract checked.elf --json
```

Only a successful check writes `checked.elf`. Output paths must be new. Check
the exit status, `verified`, `elf_sha256`, `policy_sha256` and `checked_theorems`.
On Linux ARM64 the checked file can now be run with
`printf 'Hello, Pel!\n' | ./checked.elf`. To compare a file that arrived
separately, use `--elf path/to/file`. For the local exercise use the following.

```sh
pel verify hello.pack --policy reviewed.json --elf hello/build/hello.linux
```

A different policy, a failed proof, an incomplete graph, or an ELF that differs
from the checked image ends the check with a nonzero status. Keep the failed
candidate separate. Do not replace a retained policy just to make a candidate
pass. An updated requirement needs an explicit review.
