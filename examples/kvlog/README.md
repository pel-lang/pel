# Replay a byte log

[`recover`](recover.pel) applies a sequence of PUT and DELETE records
to a [byte map](../bytemap). It stops at the first record it cannot
apply. The caller supplies the complete log in memory and a writable
table of at least 4,096 bytes. Start with a zeroed table to replay
from scratch.

Each record begins with three bytes giving the operation, key length
and value length. The key and value follow immediately. The encoding
matches [kvcli](../kvcli). A PUT uses operation 1. A DELETE uses 0
and requires a zero value length. Both keys and values may be empty.

The result is `4 * offset + status`. Divide by four to find the
number of bytes consumed. The remainder tells you why replay stopped.

| Status | Meaning |
| --- | --- |
| 0 | Every record was applied. |
| 1 | The final record needs more bytes. |
| 2 | The header is invalid, even if more bytes arrive. |
| 3 | The map rejected the operation. The key was missing, the page was full or its data was malformed. |

For example, `01 01 01 78 79 00` puts the value `y` under `x`, then
starts a DELETE. The result is 21. The caller can resume at offset 5
with the same table when the rest of the record arrives.

The [contract](scan.peli) specifies the exact table and return value.
The proof uses the [same update rules](../kvprotocol/command.peli)
as the command. Its recursion bound appears only in the specification.
The caller is responsible for reading the file and deciding which
bytes are durable.

## Build and verify

From the repository root, create a policy and review it before use.

```sh
work="$(mktemp -d)"
pel policy --lib examples/kvlog -o "$work/policy.json"
pel build --lib examples/kvlog --policy "$work/policy.json" -o "$work/library"
pel verify --library "$work/library" --policy "$work/policy.json"
```

The [storage checks](../kvcli#checks) also link a C client, replay the
machine proofs and compare the result and every table byte with
individual map operations across truncated and malformed logs.
