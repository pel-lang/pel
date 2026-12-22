# Pel examples

Start with [first](first/main.pel) for a bounds check, [mask](mask/main.pel)
for a loop or [trim](trim/main.pel) for a variable-length result.
The [language reference](../docs/reference.md) explains the contracts.

## Programs

Run from the repository root with [Pel installed](../docs/install.md).

```sh
pel build examples/mask
printf 'Room 42\n' | examples/mask/build/mask
pel report examples/mask
```

The program prints `Room **`. The report describes the proof for each target.

| Task | Source |
| --- | --- |
| Read the first byte safely, even on empty input | [first](first/main.pel) |
| Replace ASCII digits and preserve all other bytes | [mask](mask/main.pel) |
| Skip leading spaces and tabs, then copy the remaining bytes | [trim](trim/main.pel) |
| Separate a loop from its proof hints | [reverse](reverse/main.pel) and [invariants](reverse/main.hints) |
| Use a predicate in a contract and a loop | [upcase](upcase/main.pel) and [proof steps](upcase/main.steps) |
| Stop at the first tab | [firsttab](firsttab/main.pel) and [interface](firsttab/main.peli) |
| Pass records to functions and match a tagged value | [records](records/main.pel), [types](records/types.peli) and [match](records/step.pel) |

## Linux ARM64 commands

With a [source build](../docs/install.md#build-from-source), run these
commands from the repository root.

```sh
pel build examples/filecmp
pel build examples/filecopy
pel build examples/bytecount
```

Each project produces `build/NAME.linux`. To
[verify a command independently](../docs/delivery.md#verify-a-command),
review its contract and extract the checked ELF. On Linux ARM64, put the
three executables in one directory and run the following there.

```sh
work="$(mktemp -d)"
printf 'hello\n' > "$work/a"
./filecopy.linux "$work/a" "$work/b"
./filecmp.linux "$work/a" "$work/b"
./bytecount.linux "$work/a" "$work/b"
```

[Filecopy](filecopy/main.pel) copies the six bytes.
[Filecmp](filecmp/main.pel) exits silently with status 0.
[Bytecount](bytecount/main.pel) prints `12` followed by a newline.

| Command | Behavior |
| --- | --- |
| `filecmp A B` | Status 0 for equal inputs, 1 for a difference, 2 for usage or I/O errors. |
| `filecopy A B` | Refuses matching file identities, including hard links. Status 1 can leave a partial copy. |
| `bytecount [FILE ...]` | Counts repeated paths each time. With no paths it prints zero. Totals above 4,294,967,295 give status 1. |

The [execution model](../docs/executables.md#command-results) explains
the limits of the file and exit guarantees.

### Partial writes

[writecursor](writecursor/main.pel) writes the argument block, including
the program name and NUL terminators, to descriptor 3. It makes a second
attempt after a positive short write. Status 0 means the entire block
was sent. Build it with `pel build examples/writecursor`. On Linux ARM64,
run `./writecursor.linux hello 3>args.bin` from the output directory.

[writepair](writepair/write_turn.pel) sends two nonempty arguments to
descriptors 3 and 4, without their NUL terminators. It tries each once.
After a short write or `EAGAIN` on the first descriptor it waits up to
50 ms for that descriptor to become writable and can resume once at
the first unsent byte. Build `examples/writepair` and try
`./writepair.linux one two 3>left 4>right`. Status 0 means both arguments
were sent in full. The timeout bounds one poll. Use nonblocking
descriptors to avoid blocking in a write.

### Sharing a decoder

[recordio](recordio/pel.lib.json) exports a [one-byte step](recordio/frame_step.pel)
and provides the same [decoder](recordio/frame_chunk.pel) and proofs to
three [command applications](../docs/delivery.md#commands-with-dependencies).
Each record starts with a one-byte length from 1 to 64 and a selector
(NUL or LF), followed by that many payload bytes.
The reply is one byte counting occurrences of the selector in the payload.
For example, `03 0a 41 0a 0a` gives `02`.

[recordfile](recordfile/main.pel) takes one path and writes the replies
to stdout. It reads 4096 bytes at a time. Status 0 means a complete file,
1 an I/O error, 2 invalid arguments, 3 a malformed record and 4 a truncated
final record. Earlier replies can reach stdout before an error.

[recordpair](recordpair/rounds.pel) takes two nonblocking streams on
descriptors 3 and 4. They share a 4096-byte buffer and keep separate
decoder states across reads.
Each iteration [waits for input](recordpair/await_input.pel) on the
active peers. A peer can receive several replies while the other is
idle. A 250 ms timeout ends the loop. A transfer error, including
`EAGAIN`, ends that stream.
Status 0 requires both streams to reach EOF between records. The
[contract](recordpair/main.pel) also bounds each reply stream on failure.
The parent supplies the descriptors and handles `SIGPIPE`.

[recordrelay](recordrelay) gives each peer its own buffer. It can
resume a blocked reply while serving the other peer. Descriptor 5
allows the parent to cancel the relay. Its `throughout` clauses cover
the bytes sent on both streams even if the loop never returns.

### A byte store

[kvcli](kvcli) reads binary PUT, GET and DELETE requests from standard
input. It uses a [byte map](bytemap) that supports variable-length
keys, borrowed values and replacement within a fixed memory budget.
[kvlog](kvlog) replays PUT and DELETE records into the same map. It
returns the offset and the reason it stopped.

## Functions and libraries

These examples show individual functions in their project context. A
directory with `pel.lib.json` exports a library. The following
commands build the `decisions` library and verify its exports against a
local policy. Review the policy before relying on it.

```sh
work="$(mktemp -d)"
pel policy --lib examples/decisions -o "$work/policy.json"
pel build --lib examples/decisions --policy "$work/policy.json" -o "$work/library"
pel verify --library "$work/library" --policy "$work/policy.json"
```

| Task | Source |
| --- | --- |
| Call a function through a separate contract | [read_next](calllib/read_next.pel) and [get_word](calllib/get_word.peli) |
| Compare a range check with an explicit cast | [checked8](conversions/checked8.pel) and [low8](conversions/low8.pel) |
| Read a tagged field in a binary layout | [layout](variants/storage.peli) and [code](variants/code.pel) |
| Transfer an owned buffer across calls | [chain8](handoff/chain8.pel) and [append8](handoff/append8.pel) |
| Lend a buffer to a generic operation | [push8](vectors/push8.pel) |
| Handle allocation failure and release storage | [take](arenas/take.pel) and [roundtrip](arenas/roundtrip.pel) |

## Storage in the source build

The [storage guide](../docs/storage.md) walks through the contracts and
shows how to verify the `views` library.

| Task | Source |
| --- | --- |
| Return a borrowed slice | [parts](borrows/parts.peli), [extract](views/extract.pel) and [put16](views/put16.pel) |
| Propagate a range error before writing | [checked ranges](checkedviews/range.peli) and [copy_window](checkedviews/copy_window.pel) |
| Recover an owner on either result and release it | [update](fallible/update.pel) and [dispatch](scoped/dispatch.pel) |
| Grow a buffer while preserving its contents | [relocate](blocks/relocate.pel) and [vec_push](growth/vec_push.pel) |
| Use a ring buffer in a mapped region | [expand8](fifo/expand8.pel) and [mapqueue](mapqueue/main.pel) |

## Proofs and optimization

- [Generic lists](generic/lists.peli) and [lemmas](generic/lists_lemmas.peli)
  show how proofs call other proofs.
- [Index](decisions/index.pel) and [index_edge](decisions/index_edge.pel)
  differ in one bound. Compare the [generated instructions](https://pel-lang.org/#arm64).
- [Exact copy](exact_copy/copy.pel) and [word copy](wordcopy/copy.pel)
  share a byte-copying contract. The [handwritten ARM64 version](wordcopy/copy.code)
  also specifies a step bound.

Some directories contain deliberate errors. For example,
[after_move](handoff_bad/after_move.pel) uses an owner after transferring
it. The [expected diagnostics](handoff_bad/expected.tsv) explain each
rejection in that group.
