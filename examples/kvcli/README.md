# In-memory key-value command

Each invocation starts with an empty 64 KiB [byte map](../bytemap).
The command reads requests from standard input and writes one reply
per complete request to standard output. All header fields are single
bytes. No padding or terminators are needed. The command and the
[log reader](../kvlog) share the [definition of an update](../kvprotocol/command.peli).

| Operation | Request | Reply |
| --- | --- | --- |
| PUT | `01 k v` followed by the key and value | `status 00` |
| GET | `02 k 00` followed by the key | `00 v` followed by the value on success, otherwise `status 00` |
| DELETE | `00 k 00` followed by the key | `status 00` |

`k` and `v` are byte lengths. A GET of an empty value returns `00 00`.
A missing key gives `01 00`. A full page gives `02 00` and preserves
the previous value. Status 3 is reserved for malformed table data.

Follow the [application build and verification steps](../../docs/delivery.md#commands-with-dependencies)
with `name=kvcli`. On Linux ARM64, put the value `hi` under key `x`,
read it, delete it and read it again.

```sh
printf '\001\001\002xhi\002\001\000x\000\001\000x\002\001\000x' |
  "$work/product/linux-arm64/kvcli" | od -An -tx1
```

The expected bytes are `00 00 00 02 68 69 00 00 01 00`.

Exit status 0 means the command reached EOF between requests. The
[contract](main.pel) then relates the full input, output and final
table through the [request history](history.peli). Status 1 reports
an I/O failure. Status 2 reports an invalid header or truncated request.
The contract on these exits gives weaker bounds. An earlier reply may
already have been sent and the last write may be partial.

## Checks

On Apple silicon with a matching install, Go, Swift and an uncompressed
Linux ARM64 kernel, run this from the source root with a fresh work path.

```sh
python3 -IB hol/bytecheck.py --bin ./kit/bin --work ./byte-check \
  --kernel "$PEL_LINUX_KERNEL" --guest-verifier ./linux-kit/bin/pel-verify
```

The runner checks the native library, the linked command and its
independent proof replays. It also exercises split input and errors in
the guest. It requires rejection of a stale borrow, an underspecified
output, an incorrect hash, an incorrect reply and a changed dependency
under the original policy. Use `--host-only` in place of the kernel and
guest verifier options to skip guest execution. Inspect
`byte-check/result.json` for the receipts and the cases run.
