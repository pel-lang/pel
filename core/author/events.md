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
to include the launcher in a proof. This form takes one public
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
compare the first five instructions and the room size to the local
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
on one target. System calls return a payload and
an error. Helper calls must remain in the ordinary code. This path
excludes private stack data, tables, explicit stream or ghost parameters,
and active ghost counters. As in the ordinary source selection,
an unused model field in an imported declaration may be
erased. For instance, a caller of `close` that does not observe
`io.faults` gets no theorem about that counter. The physical call,
status, buffer changes and control flow remain observable.
