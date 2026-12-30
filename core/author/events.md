# Ordered system calls

Use `--events` on `pel check` and `pel verify` with the same source and
function name. An [example with a linked program](../README.md#checking-system-calls-in-order)
shows the two commands. With `--program` the proof covers the named
function at its checked location. It does not establish that the program
reaches that function or uses its result correctly.

## What a receipt says

By default, for every admitted input the installed machine code returns with the
words and memory of a source execution with the same history of system
calls. This includes a call whose result the caller discards. Each history
entry has the register file at the trap, memory before the trap, the reply
value and error, and memory after the reply. The source fixes the call
number and argument registers named in its system declaration. It places
no conditions on other registers solely because they occur in the
history. Calls with the same observable number, arguments, memories and
reply are indistinguishable.

In [relay.pel](../tests/relay.pel), the read may fail, succeed with zero
bytes or fill any prefix of the supplied room. On failure, there is one
event. On success, the next event must be a write with the read count
and the memory left by the read. A partial write can return a smaller
count. Checking `run` includes `relay` and the conversion of the
returned error to a status, even though `run` discards the count.
The stock read declaration promises an unchanged suffix only
for statuses classified as clean. Check the selected system declaration
for its exact conditions.

The system declarations, the ABI rules for registers and status, and
the memory permissions describe the environment. The proof establishes
existence of at least one allowed reply to each legal request. It then
handles **all** allowed replies, including errors and short transfers
when permitted. Overlapping declarations constrain the same reply
together. A declaration that forbids an error or a short transfer excludes
that case from the claim. The proof does not establish what an installed
operating system, file, device or peer actually does, or when a blocked
operation will return.

## Proving a loop of partial transfers

[head_bytes.pel](../examples/head_bytes.pel) reads into the remaining space in a
buffer. After each positive read it writes just those bytes, advancing
by the count from each successful write. A short write can take it
around the inner loop again. Both loops stop on errors. A zero read
signals end of input and a zero write returns an error.

```sh
pel build core/examples/head_bytes.pel run --system linux --room room=4096 --isolate transfer -o forward
pel check core/examples/head_bytes.pel transfer --events --entry run --program forward --out calls
pel verify calls core/examples/head_bytes.pel transfer --events --entry run --program forward --python
```

Each return to a loop header must decrease a natural number. For the
inner loop the measure is the distance from `pos` to `end`. For the
outer loop it is the distance from `pos` to `room.len()`. The invariants
keep those positions in bounds. If the zero-write check is removed, an
allowed reply can leave `pos` unchanged and the progress proof fails.
A retry on every interruption can have the same problem. A `for` loop
can instead use the remaining iteration count, even when a reply
transfers no bytes.

## Linux program entry

Use [`--process`](../README.md#from-program-entry-to-the-exit-request)
to include the launcher in a proof. The simplest form takes one public
`fn` with a single `&mut [u8]` parameter and a `usize` result. Its
`--room` names that parameter and supplies a nonzero 32-bit length.
The entry has no command line.

Run `pel verify --process` with your own source and executable. It
regenerates the statement locally before replay. A raw replay request
uses the supplied model and statement and covers the requested scope.
An old receipt from a sender cannot select those inputs for you.

The readers check the ELF header, load segments, entry address,
system instruction, the complete function immediately following it
and the absence of extra executable bytes after that function. They
compare the first five words and the room size to the local
proof obligations. Both the ordinary body and the linked program
must match. The ELF loader is assumed to set up the specified
segments, with the code protected and the room initially zero.

From this state the [machine proof](../proof/process.thy) establishes
the source preconditions, steps into the function with the room and
length, records the calls and returns to the launcher. The last state
is at the `svc #0` instruction with 94 in X8 and the source result in
X0. The proof stops before Linux acts on this `exit_group` request.
Blocking, signals, the shell's interpretation of the status and the
operating system itself remain outside the claim.

In JSON, `receipt.Image` identifies the ordinary body. `receipt.Text`
covers the 24-byte entry and the body, `receipt.Room` gives the
initial length and `receipt.Linked` identifies the entire ELF file.
Changing only the room size can preserve the body hash while
invalidating the process proof. The `system` fields report the
assumptions about replies and the omission of unused model fields.

### Reading the initial command line

To pass a conventional `args: &[u8]` first parameter, build the standalone
Linux program with `--fixed-start`. [argv_bytes.pel](../examples/argv_bytes.pel)
requests one write of the whole command line. It returns 0 if complete,
1 on error and 2 on a short write.

```sh
src=core/examples/argv_bytes.pel
pel build "$src" argv_bytes --system linux --fixed-start -o argv_bytes
pel check "$src" argv_bytes --process --program argv_bytes --out argv_proof
pel verify argv_proof "$src" argv_bytes --process --program argv_bytes --python
```

On Linux ARM64, `./argv_bytes a ""` requests the bytes
`./argv_bytes\0a\0\0`, including the program name and the last NUL.
With zero arguments the entry supplies a null pointer and length zero.
Following `args`, the function can take up to three `&mut [u8]` rooms.
Give the size of each with `--room name=bytes` or let Pel choose them.
Rooms are positive and packed in declaration order in a single
zero-filled region at 0x10000000. Their total is at most 4294967295.
An entry without rooms reserves one unused byte at that address.

The [entry proof](../proof/entry_arguments.thy) starts at the ELF entry.
It assumes the same protected code, zeroed writable region and reply
rules as above, together with this [initial stack](../proof/argv.thy).

* SP is aligned to 16 bytes and at or above the end of the region.
  Starting there, readable little-endian 64-bit words hold a count
  below 2³¹, that many argument pointers and a null pointer.
* The argument strings occupy consecutive readable bytes in pointer
  order, after the pointer table. Each consists of nonzero bytes and
  one NUL. Their total size is below 2⁶³. Neither the table nor the
  strings wrap the address space.

The proof follows the actual loads, the scan of the last string and
the register setup. It proves that this slice and the disjoint rooms
meet the selected source entry conditions. The launcher relies on
the stack layout and does no runtime validation. The environment and
auxiliary vector are outside the slice. No extra readable or writable
stack space below the initial SP is assumed. The function still needs
an event proof and entry conditions provable for all such stacks,
including the empty command line.

At build time, Pel determines room sizes before it knows the command
line. The builder currently refuses entry `requires` clauses that depend
on `args`, even a bound on `args.len()` implied by the initial stack
assumptions. Giving explicit `--room` sizes does not supply arguments.
Check command-line conditions in the program body. Proving the entry
conditions against a selected executable is a separate step.

For this form `entry.rooms` gives the lengths, `entry.application` the
address reached after the decoder and `receipt.Room` the entire region
size. `receipt.Image` includes the 88-byte decoder followed by the
ordinary function, while `receipt.Text` also covers the 24-byte entry.
The first instruction skips two words encoding the room partition.
The same `--process` and `--process --prefixes` distinction applies.

### Checking the entry and helpers in one file

`--locate-all` can label the retained helper spans in the same
`--fixed-start` executable. [argv_tail.pel](../tests/argv_tail.pel)
skips the program name and requests a write of the remaining arguments,
including their NULs. The following commands check two different claims.

```sh
src=core/tests/argv_tail.pel
pel build "$src" argv_tail --system linux --fixed-start --locate-all -o tail_args
pel check "$src" argv_tail --process --program tail_args --out entry
pel verify entry "$src" argv_tail --process --program tail_args --python
pel check "$src" --retained argv_tail --program tail_args --out helpers
pel verify helpers "$src" --retained argv_tail --program tail_args --python
```

The builder compares the labeled application bytes with an ordinary
compilation. At file offset 4096 the 24-byte entry is unchanged. The
entry symbol starts at 4120 and includes the decoder and application.
The builder adds 4208 to each application-relative helper offset to
get the file offset shown as `program.at`. A helper span can include
its callees. For individual labels use `--locate NAME` or
`--locate NAME+` to include the forward call span. `--isolate` changes
how a function is compiled and cannot be used with `--fixed-start`.

The process receipt covers execution from entry. It does not certify
helper labels as independent entry points. The [retained group](../README.md#checking-all-labeled-helpers)
checks labeled pure functions independently and reports the program
status as open even if every selected helper passes. An internal helper
can fail that check when its layout differs from a separate compilation.
Compare `receipt.Linked` with the group's `executable` to confirm that
both checks used the same file.

## Streams with no fixed end

Add `--prefixes` to `--events` or `--process` when the source can keep
asking for input. Use the same flags at verification. This choice
changes the statement. Without it both modes require a return under the
modeled replies. Pel never switches to a prefix proof on failure.

For example, [uncrlf.pel](../examples/uncrlf.pel) holds a carriage
return across reads in case the next byte is a newline. It can read
forever. See the [build and verification commands](../README.md#checking-a-stream).

For every finite number of replies, execution reaches a return or a next
request after at most that many replies. At each request the call number,
arguments and memory must agree with the source after the same prior
replies. This includes requests inside helpers. If the function returns,
the result and final memory must agree too. With `--process`, a return
must reach the matching exit request. Neither mode promises that the
input ends, that the kernel responds or that the program eventually
emits output. A loop that can spin forever between calls fails the check.

The proof considers an arbitrary observation depth. At depth zero
the machine must still reach a source request or return. At a request
there must be a permitted reply. For positive depths every permitted
reply must admit continuation at every smaller depth. This depth is
part of the machine model. It does not change an argument or impose
a limit on the running program.

The claim covers the physical calls. The selector omits postconditions
on `io.` history fields in helpers and system declarations, and such
invariants in helpers. It cannot assume the omitted clauses. It rejects
history preconditions, history clauses on the selected function and
explicit history assertions. The recorded sequence of requests, replies
and memory changes remains part of the proof.

The JSON scope is `event-prefixes` or `process-prefixes`. The latter has
`program_status` set to `entry-request-prefixes`. Both report
`next-request-or-return` in `system.progress`.

## Checking the statement

[The local translator](../src/flow/proof/events.rs) selects the typed
functions and system declarations before optimization. It derives
`asked`, `needs` and `gives` for each system declaration and a set of
`follow` rules for each function body. The selected function starts
with `NoEvents`. Ordinary edges preserve the history. A system call
adds a `Replied` entry.

A private helper with `io` starts with an arbitrary history. Its return
rule relates that incoming history to the outgoing history, the returned
words and the final memory of one execution. Each call uses the helper's
proved rule with the caller's history at that point. This preserves
events before and between calls, including nested and repeated calls.
Pure helpers preserve the history. The proof checks each helper's body
even if its written postcondition says nothing about the calls it makes.

The machine proof starts from the actual bytes. [The generic rules](../proof/events.thy)
compose instruction proofs through `notes` and then prove `records` with
ordinary machine runs and the actual trap instruction at each call.
A trap requires a reply witness and a continuation for every permitted
reply. That continuation sees the new history and resumes at the next
instruction. The source proof discharges the availability premise of
`request`, so `guaranteed` has no availability premise.

For a return proof, a loop header uses induction on the source
measure. The induction hypothesis accepts any history, memory and
machine state satisfying the header relation at a smaller measure.
Returning to the header requires the source execution to have reached
that point with the exact accumulated history. The proof places no
fixed cap on the number of calls.

The ordinary system ABI model uses a decreasing synthetic counter at
index 1000. In a return proof, `credited` adds one before each trap.
A permitted reply can therefore leave the counter unchanged, including
at zero. This leaves physical registers, arguments, memory and the
permitted status values unchanged. Calling the system alone cannot
establish loop progress. In a prefix proof, `monitored` leaves that slot
unchanged before a trap and a reply decreases the observation depth.
A cycle that cannot rely on a call still needs a decreasing measure.

The receiver asks the local compiler for the requested rules and checks the
submitted proof against those rules and the selected bytes. The local
source selector, type checker, translation and machine model define the
meaning of the claim. A producer's copy of the statement or receipt
cannot replace the receiver's source. Use `--object` or `--program` to
bind an independently supplied artifact. Without either, verification
checks the supplied image or the bytes in the bundle.

Both modes support register arguments, loops and system declarations
on one target. System calls return a payload and an error. The proof
needs each helper that performs I/O to remain a call. A pure helper
can be inlined when the machine paths can be matched to its source
steps, including any writes to borrowed memory. Private helpers can
use narrow scalars and additional internal argument registers.

An `--events` function can read literal bytes and tables embedded in
its image. Its claim additionally requires permission to read the
loaded image. The proof checks the literal bytes and keeps the
image disjoint from writable storage. The following commands check
the diagnostic that [disk_server](../examples/disk_server.pel) writes
to standard error. Its write loop can retry on interruption, so this
example checks prefixes.

```sh
src=core/examples/disk_server.pel
pel build "$src" disk_server --system linux --isolate usage -o server
pel check "$src" usage --entry disk_server --events --prefixes --program server --out diagnostic
pel verify diagnostic "$src" usage --entry disk_server --events --prefixes --program server --python
```

Embedded tables remain outside `--process`. Both modes exclude private
stack data, explicit stream or ghost parameters, and active ghost
counters. As in the ordinary source selection, an unused model field
in an imported declaration may be erased. For instance, a caller of
`close` that does not observe `io.faults` gets no theorem about that
counter. The physical call, status, buffer changes and control flow
remain observable.
