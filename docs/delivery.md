# Check a Linux program independently

Continue in the shell and working directory from
[Getting started](../README.md#getting-started).
The producer needs Python 3.10 or later and the `hello` project.
The reviewer decides which contract and machine model to accept. A recipient
checks candidates against the policy that the reviewer retained. Here you
will play all three roles locally.

## Review the contract

```sh
cat hello/main.pel
pel review hello --json > proposal.json
cat proposal.json
```

For `hello`, check how the contract treats ASCII lowercase letters, all other
bytes, the result length and the unused tail. Inspect the definitions, trusted
assumptions, allowed changes and resource bounds. Check the
[execution model](executables.md) against the target environment.

Run the next block only after review. At the prompt enter the value of
`proposed_lock_sha256` from the proposal you inspected.

```sh
printf 'Reviewed SHA-256 > '
read -r reviewed
pel approve hello --expect "$reviewed"
PEL_APPROVED=1 pel build hello
pel policy hello -o reviewed.json
cat reviewed.json
```

The lock records a local approval. Inspect the policy, especially the model,
axioms, output name, approved theorems and stack bounds. Keep a trusted copy
away from the producer. Anyone who can silently replace your policy can
change what you accept.

The policy shows theorem statements as hashes. For the statement about a whole
program (`program_traces`, `program_serves` or `program_file`) the verifier
builds the expected formula itself and compares it. An extra condition in the
proof is refused, also when you make the policy from that proof.
`pel policy` names the statements that it did not compare. They are steps of the
proof, and only their hashes are in the policy.

## Verify the delivered bytes

The producer bundles the Linux ELF and its proofs. In this exercise a new
directory holds just the three inputs needed by the recipient.

```sh
pel pack hello -o hello.pack
mkdir receiver
cp "$tools/bin/pel-verify" reviewed.json hello.pack receiver/
(
  cd receiver
  env -i PATH=/nonexistent HOME="$PWD" ./pel-verify hello.pack --policy reviewed.json --extract checked.elf --json
)
cmp receiver/checked.elf hello/build/hello.linux
```

The verifier should exit successfully with `"verified": true`. The last command
should print nothing. The verified ELF targets Linux ARM64. Use a new file
name for every extraction. When accepting a real delivery, obtain the verifier
independently and use your own retained policy. Check the target, the policy
and ELF digests and `checked_theorems` in the receipt.

## Try two failures

Change the implementation while keeping the contract. Use a fresh project
to distinguish the result from any previous build.

```sh
cp -R "$tools/share/pel/examples/upcase" wrongcase
sed 's/out\[i\] = c - 32;/out[i] = c - 31;/' hello/main.pel > wrongcase/main.pel
pel build wrongcase --json
```

The last command should fail at the loop invariant. For input `a`, the
assignment would write `B` instead of `A`.

Next, change the last byte of a copy of the verified file. Keep the original
proof bundle and policy.

```sh
(
  cd receiver
  python3 - <<'PY'
from pathlib import Path
data = bytearray(Path("checked.elf").read_bytes())
data[-1] ^= 1
Path("changed.elf").write_bytes(data)
PY
  env -i PATH=/nonexistent HOME="$PWD" ./pel-verify hello.pack --policy reviewed.json --elf changed.elf --json
)
```

Expect a nonzero exit status and `supplied ELF differs from the bundle`.
A new implementation can be accepted under the same policy if its own proofs
satisfy that policy. A different contract or model calls for a fresh review.

## Verify a command

Build both tools from the same reviewed [source revision](install.md#build-from-source).
The version string `0.1.1` alone does not identify command support.

From the repository root, choose `filecmp`, `filecopy`, `bytecount`
or `echoarg`. This example reviews every function with `--all`
and keeps the approval in a fresh directory.

```sh
name=filecmp
work="$(mktemp -d)"
project="$work/$name"
mkdir "$project"
cp "examples/$name/"*.pel "examples/$name/pel.toml" "$project/"
pel build "$project"
pel review "$project" --all --json > "$work/proposal.json"
cat "$work/proposal.json"
```

The first build supplies proof facts for review.
Check the argument rules, [file observations](reference.md#observing-io),
allowed results and `free` clauses. If you accept them, enter the
`proposed_lock_sha256` from this review.

```sh
printf 'Reviewed SHA-256 > '
read -r reviewed
pel approve "$project" --all --expect "$reviewed"
PEL_APPROVED=1 pel build "$project"
pel policy "$project" -o "$work/reviewed.json"
cat "$work/reviewed.json"
```

Check the policy format `pel-linux-arm64-command-1`, model, axioms and
stack bound. Compare the source contract with the policy's
`pel_main_ensures` and `pel_main_may`. Read `program_contract`,
`program_allowed`, `program_ensures` and `command_status`. For the final flush,
check `stream_told`, `stream_live`, `stream_short` and `flush_step` against the
[output protocol](executables.md).
Delivery requires an exact build without open proof obligations or
trusted functions. An exact build can still permit several results.
Command policies do not support `--pin-steps` or `--serve`.

Keep an independent copy of the reviewed policy. The verifier checks
the machine code and proofs against this policy. It does not need the
source files or use the producer's local approval as a substitute.
Packing alone leaves verification pending.

```sh
pel pack "$project" -o "$work/$name.pack"
pel-verify "$work/$name.pack" --policy "$work/reviewed.json" \
  --elf "$project/build/$name.linux" --extract "$work/$name.linux" --json
```

Require a successful exit and `verified: true`. Check the target, stack
bound, policy digest and ELF digest. The `checked_theorems` list must
match all the keys in the policy's `theorem_sha256`, including
`program_contract`, `program_traces` and `program_status`.
The `--elf` check compares the local binary with the bundled image.
A recipient can omit it and extract the
verified image using a separately retained policy. Read the
[exit rules](executables.md#command-results) before
[running the commands](../examples/README.md#linux-arm64-commands).

## Commands with dependencies

Keep the local dependency next to the command directory.
[`recordfile`](../examples/recordfile), [`recordpair`](../examples/recordpair)
and [`recordrelay`](../examples/recordrelay) use [recordio](../examples/recordio).
[`kvcli`](../examples/kvcli) uses [bytemap](../examples/bytemap).
Choose a command from the repository root.

```sh
name=recordfile
work="$(mktemp -d)"
pel policy --app "examples/$name" -o "$work/policies" --json
cat "$work/policies/$name.json"
```

The application builder stages the selected sources and records the
contracts of all functions. Review the source and package versions,
the `free` clauses in the JSON report and the command policy before
retaining it. A command can leave scratch bytes unspecified. Its
postconditions can also permit several return values for one input.
For example, [recordfile](../examples/recordfile/main.pel) constrains
the output prefix and possible errors. [recordpair](../examples/recordpair/main.pel)
fixes the status from the two input histories on return.

Build against the retained policy directory. A receiver can check the
bundle and the exact executable with a separate copy of that policy.

```sh
pel build --app "examples/$name" --policies "$work/policies" -o "$work/product"
pel-verify "$work/product/$name.pack" --policy "$work/policies/$name.json" \
  --elf "$work/product/linux-arm64/$name" --json
```

For `recordfile`, try the following on Linux ARM64. The reply is `02`.

```sh
printf '\003\012A\012\012' > "$work/one"
"$work/product/linux-arm64/recordfile" "$work/one" | od -An -tx1
```

For `recordpair`, pass two connected, nonblocking stream sockets on
descriptors 3 and 4. Arrange for the process to ignore `SIGPIPE` so a
disconnected peer gives a write error. Each client sends records in the
same format as `recordfile` and shuts down its write half after the last
record.

The [event loop](../examples/recordpair/rounds.pel) waits up to 250 ms
per poll and keeps separate parser state for each peer. One client can
send another request while the other is idle. A timeout or poll error
ends the loop with status 1. An interruption restarts the wait. A failed
transfer stops that peer, and the other can still finish. The program
returns 0 only after two clean end-of-stream reads at record boundaries.
The contract bounds the number of reads by the number of waits for each
peer. It makes no guarantee about scheduling or how long either peer
will take.

## Stream policy compatibility

The 140-byte startup for `target = "stream"` requires policy
`pel-linux-arm64-stream-2`. A return value above 1048576 now requests
exit with status `min(r - 1048576, 125)` without a final write.
The report target `linux-arm64-stream` and bundle member `stream.elf`
keep their names. Check the policy format in the receipt.

For an older 112-byte startup, keep the original verifier and its
reviewed v1 policy together. To migrate, build from a fresh copy of the
source, review the new proposal and approve it with `--expect`. Rebuild
with `PEL_APPROVED=1`, generate a fresh policy and verify the new bundle.
Renaming a v1 policy cannot update the machine code or its proof.
