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
