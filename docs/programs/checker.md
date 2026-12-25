# The proof checker in Pel

[terms](../../core/examples/terms.pel) is the kernel of a proof checker for higher-order
logic. Types, terms, hypothesis lists, theorems and the evidence for each
step are nodes in one store. Equal nodes get the same number, so comparing
two terms compares two numbers. Old nodes never change.

- `term_admit` adds one node after checking it. For a theorem, the contract
  says that it follows from earlier theorems by one of 17 rules.
- `term_derive` abstracts a variable, replaces a bound index, checks the type
  of a bound index or substitutes several variables at once. It stores the
  result as evidence for `term_admit`.
- Both contracts keep the whole store well formed. A definition is a constant
  that contains its own body, so the kernel needs no name for it. The node of a
  new type also holds a number that the host chooses. The host must give each
  type name its own number: two names with one number and one theorem would be
  the same type.
- The answer `4294967295` means that the step was refused or a table was
  full. The contract does not promise that every valid step is accepted.

The table of nodes places a node near the nodes it was built from. A trace
mostly uses recent nodes, so most lookups stay in the cache. Nodes with a common
child are spread over 1/32 of the table. A smaller spread made large proofs slow.
The hash only affects speed: the contract does not depend on it.

The store keeps every theorem with its derivation, so it only grows. A
proof with 21 million steps needs about 3 GB.

The rules are stated in the source as specification functions. They are the
part to review: the proof shows that the machine code follows them, not that
the logic is consistent.

[logic.trace](../../core/examples/checker/logic.trace) derives choice and infinity from
the kernel rules. Every run reads it first. The
[format of the proof files](../../core/check/format.md#proof-files) is described on its
own page.

[trace](../../core/examples/trace.pel) reads the text of a proof trace in one pass and
writes a table of numbers. Each line becomes its kind, its argument count and
its arguments. Names become numbers from a table that later files can share.

- A line has one space between words and ends with a newline. Words hold
  printable ASCII, numbers have at most nine digits and no leading zero, and
  each kind of line has a fixed argument pattern. The first line that breaks a
  rule is reported.
- `hol/check.go` and `hol/check.py` ask for the same.
  `test_all_receivers_read_the_same_texts` gives good, damaged and randomly
  changed files to all of them and compares the answers.
- If `trace_read` succeeds, the text starts with the header, ends with a
  newline and was read to its end. The table has one record per line, in
  order. Each record holds the kind of its line and the number of its
  arguments, and every number equals the digits in the text.
- A later call keeps the number and the letters of every earlier name.
- `trace_names` checks the names after `trace_read`. If it accepts, every name
  number in the table stands for the letters at its place in the text, no two
  numbers stand for the same letters, and the numbers of `bool`, `ind`, `fun`,
  `=`, `@` and the two hidden constants are the ones the checker uses.
- Neither function promises that every valid text is accepted.

[replay](../../core/examples/replay.pel) is the rest of the checker in Pel. `trace_check`
takes the table and does the rest of the work: types, terms,
definitions, sealed and named theorems, every rule, evidence for
substitutions and the expansion of arithmetic. `trace_begin` comes first and
clears the memory that the guarantees rest on.

- An earlier version of `trace_check` was proved as one linked image. The
  present version, with the stronger contract below, is proved as a part of `holrecords`,
  not alone. `python3 -IB core/tests/whole.py` tries the proof alone and those of `trace_read`
  and `trace_names`. It needs about 3 GB of memory.
- `test_checker_helpers_*` checks each function alone, in six parts, with stubs
  in place of the functions that change memory. A caller's proof uses only the
  contract of a stub, not its body. This is faster after an edit, but the code
  of a caller differs from the code in the image.
- The contract of `trace_check` says: if it accepts, it visited every record
  of the table, the store is well formed, and each reported number is a theorem
  node without hypotheses. In every file but the first its statement has no free
  variables.
- If it accepts, it also says what the statements mean. Every type and term
  line of the table has a node, and the node is what the line describes: the
  same variable, constant, application or abstraction over the nodes of the
  lines it refers to. A `theorem` or `lemma` line has one entry in the report,
  with its name and its theorem, and the conclusion of that theorem is the node
  of its term.
- A constant stands for one entry in a table of definitions. A `define` line
  says that the entry of its name is the node of its term. A `deftype` line
  says that its type comes from its name and its theorem, that the conclusion of
  this theorem is the node of its term and that its two constants belong to that
  type. A call never changes an earlier entry and only
  adds names that its file defines. A constant or type is used only after the
  line that defines it, or after an earlier file did.
- The parameters of a new type are exactly the type variables of its predicate,
  in the order of their names. The kernel asks for this, with evidence for each
  of them. A type has as many arguments as its declaration says. The type of a constant is an instance
  of the type of its definition. The body of a definition is closed.
- In one file all `theorem` and `lemma` lines with the same name state the same.
- The result is 0 or 1. The table and the names stay as they are. Only the first
  file after `trace_begin` can be read in the relaxed mode of `logic.trace`, in
  which statements may have free variables.
- `told` in the source states this for one line. The code that builds the nodes
  is not trusted for it: a second pass compares every line with the store.
- An audit of the contract found points that are still open. The program does
  what one expects, but the contract does not promise it:
  - `trace_check` does not promise to leave the old nodes alone. They lie in
    memory that it may write.
  - It does not say that the type of `=`, `@` and of the two constants of a new
    type is an instance of theirs, that a definition hides no type variable, or
    that `T`, `!` and the others have the standard definitions.
- The contract does not say what a `seal` line or a proof step does. It needs
  no zeroed memory after `trace_begin`, but other contents can make it refuse
  a valid trace.
- It does not promise to accept every valid trace. One known case is `INST` and
  `ABS` on a term about 400,000 levels deep, which needs more than the fixed
  work area.
- It uses less than 2048 bytes of stack for any input. Deep terms and long
  lists use a fixed area in the caller's memory. When that or a table is full,
  it refuses the step.
- A constant that only `logic.trace` defines is unknown in a later file until
  that file defines it in the same way. A later file cannot define a constant
  twice, end inside a block, or define only part of the standard logic.
- It accepts arithmetic beyond the depth limit of `hol/check.py`. It refuses
  some very large terms that `hol/check.py` accepts.
- An `end` line is the last line of the table and follows a closed block. The
  commands ask for it, so a file that was cut is refused.

[holcheck](../../core/examples/holcheck.pel) is the whole checker as a command without a C
host. It reads each file, calls the three functions and prints the number of
theorems, the number of nodes and the reported names:

```sh
pel build core/examples/holcheck.pel holcheck --out holcheck \
  --room m=6425678848 --room text=1073741824
./holcheck --logic core/examples/checker/logic.trace base.holproof arm.holproof
```

- `--logic` names the file that is read in the relaxed mode. The command refuses
  to run without it. It compares the SHA-256 of this file with that of the known
  `logic.trace`, so no other file is ever read in this mode.
- For a rejected file it prints the file, the line, the reason and the line
  itself, for example:

  ```text
  twins.trace:45: the statement differs from the theorem
    theorem twins 9 19
  ```

  A separate function finds the reason after the refusal. It has no influence on
  the result.
- Status 0 means that every file was accepted, 1 that a file was rejected, and
  2 that there is no verdict: a file could not be read, the output failed or
  there is no room. The store holds 58 million nodes, and a file can have 16.7
  million lines. It stops at the first such file.
- `--hide N` or `--hide N-M` before a file makes the constants, types and
  theorems of these earlier files unknown to it. File 1 is the first file after
  `logic.trace`. `--digest` prints the SHA-256 of the bytes that were checked.
- It copies each file before it checks it, so a later change of the file has no
  effect on the result.
- The contract counts files. It does not say what was checked: a program that
  opens no file was proved to meet it. The command is tested, but not proved.
- The printed names and counts are only tested. No contract states them.
- `text` must be larger than the largest file.
- Measured on an Apple M4 Pro that was busy with other work, in processor time
  and peak memory:

  | Files | Pel | Go checker | `hol/check.py` |
  | --- | --- | --- | --- |
  | six traces, 4 million lines | 1.2 s, 373 MB | 0.95 s, 95 MB | not measured |
  | the proof of `trace_names`, ten files, 16 million lines | 6.1 s, 1,354 MB | 3.9 s, 110 MB | 51 s with the check of the image |

  The Go checker drops terms and theorems after their last use. The store in Pel
  keeps them, 32 bytes for each node, and the text, the table and the log of the
  largest file stay in memory.

[native.py](../../core/check/native.py) uses this command as a third receiver beside Go
and Python. `core/verify.py --pel` and `core/tests/whole.py --pel` turn it on:

```sh
python3 -IB core/verify.py core/examples/find_from.pel --pel
```

- Each file sees only the files that it depends on, as in
  [receive.go](../../core/check/receive.go) and [replay.py](../../core/check/replay.py).
- The script requires the definitions and the statement that belong to the
  position of each file. It reads the image from the definitions and compares it
  with the given bytes.
- A difference between the receivers stops the run with an error. So does a run
  of `holcheck` without a verdict.
- It does not replace the Python receiver. The compiler whose proofs it checks
  also compiles the command, and neither the command nor the script is proved.
- The hash table has 128 million cells. A new node lies about three cells after the
  one before it, so the table has room for all 58 million nodes. With 64 million
  cells the search became very slow after 43 million nodes.
- Forgetting files saves nothing here: the last large file depends on all others.
  The proof of `term_admit`, 22 files with 47 million nodes, needs 2.2 GB.
- `json_check` takes about 10 s of processor time. For `term_admit`, Python needed
  220 s and this receiver 100 s in the same run on a busy machine.
- The proof of `trace_check` does not fit into its store, so there is no verdict.
  `--records` takes it.
- **The image of `trace_check` that the present compiler makes has no proof yet.**
  The source did not change since the last proof, but the compiler did. A new
  proof follows after the next change of its register use.
- `--claim FILE` with `--pel` or `--records` writes what the proof says: the
  definitions of the contract and the three final theorems, as the script reads
  them from the accepted files. Read there which function the claim is about. If
  the selected function is a small one that is only there to select something,
  the claim is about that one.

[holrecords](../../core/examples/holrecords.pel) is a second build for proofs that are too
large for `holcheck`. `core/verify.py --records` and `core/tests/whole.py
--records` use it. It calls the same proved functions as `holcheck` and adds
[parts.pel](../../core/examples/parts.pel) and [forget.pel](../../core/examples/forget.pel):

- It reads a file in parts of about 1 MB and checks each part like a file. It
  cuts only before a `begin` line, because the lines of a block refer only to
  lines of the same block. A block must fit into the 64 MB of `text`. Sealed
  theorems stay usable in the later parts of the file.
- As soon as the parts have added about a million terms and theorems, it drops the
  terms and proof steps that no later line can use. An accepted theorem stays as a
  record: its statement and hypotheses without its evidence.
- **What a record means.** A theorem of the last part holds because its evidence
  is in memory. A record holds because the checker accepted its theorem earlier in
  the same run. The memory no longer shows this, but the contract says it:
- **Every theorem was derived.** If `holrecords` accepts, every theorem in the store is
  `derived` (`all_grounded` in [derive.pel](../../core/examples/derive.pel)). This predicate
  is the smallest one that meets three rules, and nothing about it is assumed:
  - A theorem with its evidence is derived, if every node up to it is `fine` and every
    theorem before it is derived.
  - A copy with other numbers is derived, if all nodes up to the original are copied
    with it.
  - A theorem stays derived if the nodes up to it do not change.

  So a record from nowhere is not enough, and the order of the calls need not be trusted.
  The rules use the relation `fine` of the kernel and repeat no rule of the logic.
- **What is derived holds in the logic.** The rules of higher-order logic are written on
  trees in [rules.thy](../../prover/theories/provable/rules.thy), about 200 lines that a reader can
  check without knowing the program. A theorem says that every derived theorem without
  hypotheses is provable by these rules (`derived_is_provable`, with the definitions of
  the claim itself). An early version of `derived` had four holes, and each one allowed a
  false theorem. With any of these conditions left out, the proof stops at the step that
  needs it. With one condition of `rules.thy` left out, falsehood can be proved from the rules;
  `test_a_looser_rule_proves_everything` does it. That the rules themselves are consistent
  is assumed.
- **What a line of the file says holds too.** A second theorem goes from the bytes to the logic:
  if the claim holds for the bytes that were read, every theorem line after `logic.trace` writes down a statement
  that the rules prove (`every_line_holds`).
  The proof found eight conditions that the claim did not have at first, though the program always
  met them. The worst: no node was fixed as the empty list, so a theorem with a hypothesis could
  count as one without. `test_each_condition_on_the_text_is_needed` leaves out one
  condition at a time and checks that the proof stops there.
- **What `holrecords` claims.** The contract of `check_parts` says, for each file after
  `logic.trace`: if the file is accepted, it begins with the header, it was read to its
  end, and for every `theorem` and `lemma` line in it the store has a theorem without
  hypotheses under the name in the line, whose statement is the term that the text of
  the file describes. The definitions are in [vouch.pel](../../core/examples/vouch.pel). They read
  the bytes that `read` returned, not the checker's tables.
- **What status 0 means.** The contract of `holrecords` says three things about it:
  - The first 17,008 bytes of the input have the SHA-256 of `logic.trace`. For this
    [sha256.pel](../../core/examples/sha256.pel) has a contract with the definition of the standard:
    `w[j] == sha_word(text, j)` for the eight words. The contract is about the hash. That
    no other text has the same hash is an assumption.
  - The counter `m[0]` equals the number of files that the arguments name
    (`files_named` in [verdict.pel](../../core/examples/verdict.pel)). The next point uses the
    same number, so a program that only writes it and reads nothing does not meet the
    contract.
  - `shown_files(io.input, m[0], io.got)` in [shown.pel](../../core/examples/shown.pel): the
    input is `logic.trace` and then files without a hole between them, up to the last byte
    that was read. For each file after `logic.trace` there is a store in which every theorem is `derived`,
    every `define` and `deftype` line up to the end of this file has its meaning, and every `theorem`
    and `lemma` line of this file has its theorem. All lines of one file share one store.
    With more than one file `read` has reported the end of the last one. This is a
    predicate given by rules, because the theorems of a file leave the store before the
    next file is read.
- **What a name means.** For each file after `logic.trace` and every `define` line up to
  its end, also those of `logic.trace`, the table of constants of its store has the name in the line, and the name
  stands for the term that the text of the line describes. So `F` is what its definition
  says, and `=`, `@` and the other fixed names have their fixed places. No name is defined
  through itself, because every node of the store is `fine`: a term refers only to nodes
  before it. In `logic.trace` two more names, `%S` and `%Z`, are fixed: the two constants
  of the axiom of infinity. A later file may define them with a meaning of its own.
- **What a new type means.** For every `deftype` line up to the end of a file, the type name
  stands for one type node, whose theorem has no hypotheses and states the term of the
  line. Its parameters are exactly the type variables of this term, each once, in the order of
  their names. The two maps belong to this type. The type is not `bool`, `ind` or `fun`, and
  the maps are not `=` or `@`.
- **How the text is read.** The claim also speaks about the bytes, from the first one of
  `logic.trace` to the last one that was read:
  - Every line is a header line or begins with a known word. It has the number of words of
    its kind, with one space between them and a line end after the last, and its numbers have only digits.
  - Every number that refers to a line refers to an earlier one of the same block.
  - Every constant and every type that a line uses is a fixed one, or an earlier line
    declares it. `bool` and `ind` have no arguments, and `fun` has at least two.
  - Every file after `logic.trace` begins with the header, and what was read ends with a
    line end.
- **What the claim leaves out.** A wrong checker could meet the contract in each of these
  points:
  - Which files were read. The claim speaks about the bytes that were read, not about the
    files that were named. A wrong program could read one file twice and never open the
    second.
  - That a constant in a statement stands with a type that it can have. The rules do not
    ask for it.
  - That `logic.trace` says what its theorem names suggest. They are printed without a claim.
  - The printed text, the digest, the start code, the operating system, and that a
    good file is accepted.
  - That a file before the last one was read to its end. A wrong program could stop in it
    after a whole line and go on with the next file. `check_parts` promises the end for
    each file, but the contract of the program repeats it only for the last one.
  - That there is a theorem. For a file without a theorem line the claim is empty. The
    command refuses only a whole run without one (`the file proves nothing`), like the
    Go and the Python receiver.
- **How it is proved.** Every function below `holrecords` is proved in some test, against
  the contracts of the functions that it calls or together with them. A test compares the list of
  functions that are assumed with the list of those that are proved. For the functions from
  `read_text` up to `holrecords` Go and Python accept the proofs
  (`test_the_claim_of_records`). A whole linked image was proved too, but an earlier one, see
  [below](#what-you-still-have-to-believe). `holcheck` stays the default, and the proved kernel is the same in both.
- `trace_forget`, which drops terms, moves the rest and moves all tables that point
  to them, is proved with everything that it calls (`test_forgetting`). If it
  succeeds, the store is sound again: every kept term, type and definition still
  follows from the rules, every kept theorem is a record with the same statement,
  no term is there twice, and the hash table finds each one. Every node after the
  move comes from a node before it, so no record can appear from nothing. Each entry of the
  tables of constants, types, names and seals points to the moved form of the same
  term or is empty, and every other cell is as before. The lemmas are in
  [moved.pel](../../core/examples/moved.pel) and [forget.pel](../../core/examples/forget.pel). It checks
  at run time that the places in the hash table are still reachable, and gives up
  if not.
- `term_admit`, `term_derive` and `trace_check` promise that they leave old nodes
  alone and make no record. Each function of them was proved to keep this, one at a
  time and with the Go receiver only. The proofs of the linked images follow.
- The window of the text is proved in [window.pel](../../core/examples/window.pel)
  (`test_the_window_shows_the_input`): reading, cutting before a `begin` and moving the
  rest to the front. After the first line, which stays in front, the text in memory is
  always the last piece of what `read` returned. The last part ends where the input ends.
- The functions around it are proved to stay inside their slices, and to leave the
  input and the store alone: messages, digest and arguments
  (`test_the_shell_of_the_checker`). That the printed text or the digest is right is not
  proved.
- In one file all `theorem` and `lemma` lines with the same name must state the
  same, also in different parts. The command keeps the statement of each name until
  the end of the file and refuses the second line otherwise.
- `trace_forget` has a contract. A test evaluates the text of every clause on
  real memory after each of four files. It also runs 13 wrong versions of the
  function and one wrong contract, and all are found. Another test compares the
  verdicts with those of `holcheck` on changed files, once with a store of 400,000
  terms and theorems. `wipe` is proved alone, outside the suite.
- If a part fills the store, `undo_part` takes it back. The command checks the part
  again up to the block that filled the store, drops what it can and goes on with
  that block alone. A part may add 4,194,304 terms and theorems to what is kept. A block
  that needs more is checked once more with the whole store, so there is no verdict only
  if a single block needs more than that. This keeps the used memory small: a part is
  proved in a short piece of the store, and what is known there holds in the whole store
  ([wide.pel](../../core/examples/wide.pel)). A `COMPUTE` step needs much of it, because the checker builds a
  theorem for each step of the evaluation.
- A block without a `define`, `seal` or another ending line is allowed inside a file.
  If a part ends right behind one, there is no verdict.
- The undo itself is proved in [undo.pel](../../core/examples/undo.pel)
  (`test_undoing_keeps_the_store_sound`). The Go and the Python receiver accept the
  proof, and so does `holrecords`. If `undo_part` succeeds, the store is sound
  and has its old size. Every kept node is still found through the hash table; the
  function checks this at run time and gives up if not. The rows of the known
  constants, types and names are the saved ones. No seal of the open file points to a
  node that was taken back. The table of constants, the words and all old nodes are
  untouched, and the marks of the search are out of date. Five versions with a planted
  mistake are refused.
- A test looks at the whole path. It writes files with definitions, types, seals,
  lemmas and arithmetic, finds out where a checker with a small store took a part
  back, and plants a mistake there: in that part, in the block that filled the store
  or in the block after it. Each one must be refused for the reason that fits, on the
  same line as in `holcheck`.
- Before the proof the same generator ran against 19 versions of the undo that each
  lack one piece, outside the suite. It found 15 of them. Of the other four, a further
  test supports for one that the missing piece does no harm. For three this is only a
  reading of the source.
- If too much must be kept, `trace_forget` returns `false`. The memory is then
  unusable and the command stops with status 2.
- Measured for a proof of the JSON reader with 97 million lines, 38 million of
  them in one file, on a busy Linux server:

  | Receiver | Processor time | Peak memory |
  | --- | --- | --- |
  | Go | 47 s | 466 MB |
  | `holrecords` | 146 s | 746 MB |
  | Python | 473 s | 466 MB |

  `holcheck` had no verdict after 1,074 s.
  The reader has a longer proof since then. For a version of it with 131 million lines
  `holrecords` took 264 s of processor time and 3.0 GB, and Go 64 s and 0.65 GB. Both
  accept it, and so does Python.
  The proof of SET and GET with 160 million lines takes 177 s and 983 MB.

To repeat four of the proofs yourself, build the tools and give one command for each.
Go replays every proof. `--python` adds the Python receiver and `--records` adds
`holrecords`. The answer is a JSON report, and the status is 0 only if every
receiver accepts. The first run also builds the base files.

```sh
sh core/build.sh
export PEL_MEMORY_MB=16000

# SET stores a value and GET returns it
python3 -IB core/verify.py core/tests/set_get.pel --function store_then_ask --python --records

# the JSON reader returns the values of the text
python3 -IB core/verify.py core/examples/document.pel --function json_read --python --records

# an LZ4 block
python3 -IB core/verify.py core/examples/lz4.pel --function lz4_block --python --records

# answers to ARP and UDP
target/release/pel-core select core/examples/net_udp.pel udp_step target/udp \
  core/examples/net_wire.pel core/examples/net_link.pel core/examples/net_plain.pel
python3 -IB core/verify.py target/udp/chosen.pel --python --records
```

On a busy Linux server the LZ4 proof took about a minute, SET and GET 26 minutes and
the JSON reader 36 minutes, with up to 2.7 GB of memory.

## What you still have to believe

**The image that Pel builds today has no accepted joined proof yet.** An earlier one has, for a page without the files
and the hash: see [the table](#which-image-is-proved). This section describes the page of today, that is, what is to be proved.

The page makes one statement about the file that Linux runs: **if the process ends with status 0, then for
every `theorem` and `lemma` line that it read after the first 17,008 bytes, the statement that this line writes down is
provable by the rules in [rules.thy](../../prover/theories/provable/rules.thy).** Those first bytes are the
logic that comes with Pel: the page gives their SHA-256. For a command line
`holrecords --logic FILE FILE...` it says besides: **these files were opened, in this order, and each was read to its end.**

A stranger reads four files for it, about 490 lines:

- [rules.thy](../../prover/theories/provable/rules.thy): the logic.
- [text.thy](../../prover/theories/provable/text.thy): which statement a line writes down, in 19 rules.
- [sha256.thy](../../core/examples/checker/sha256.thy): SHA-256, and the hash of
  [logic.trace](../../core/examples/checker/logic.trace).
- [process.thy](../../core/examples/checker/process.thy): the promise about the process.

`process.thy` has six parts:

- **Calls.** The program makes only the calls `read`, `write`, `openat`, `close` and `mmap` (`calls_allowed`)
  before it ends itself with `exit_group`.
- **Answers.** What Linux does for each call (`system_answers`). `mmap` gives a room that is apart from everything else
  and full of zeros, or it fails.
- **Start.** What Linux puts on the stack: the number of arguments, their places, and the arguments, with a zero at
  the end (`well_started`). The 4,096 bytes below may be used.
- **Files.** A track of the file that is being read (`file_open`). An `openat` that succeeds must name the next file, and no
  other may be open. `close` must come after a `read` that returned 0. Any other order, or an error, loses the track, and
  it never comes back (`opened_next`, `open_after_read`, `close_answer`).
- **Promise.** When the process ends by itself, it does so by `exit_group`, and with status 0 the lines hold
  (`ends_well`), and the first 17,008 bytes have the hash of `logic.trace`.
  If the names are the arguments behind `--logic` (`names_are_arguments`), then all of them were opened
  and no file is open any more. If a signal ends it, the status is not 0.
  Between two calls it always comes to an end. That it does not make calls forever is not promised.
- **Not empty.** Such a start exists, with the command line `p --logic a`, and so does an answer to each call.

For the theorem, the tool writes the 880 bytes in front of the image behind these definitions, and the last line
`policy image = process (start image)`. It takes the bytes from the file.

The numbers in it are places in the machine:

| Number | Meaning |
| --- | --- |
| 0, 8, 31 | registers: the result, the number of the system call, the end of the stack |
| 41 to 55 | no real registers. The model counts there what was read and written, how many bytes of names were opened, which file is read and how many rooms there are, and where the input, the output and the names are |
| 8,589,934,592 | added to the number of the open file after a `read` that returned 0 |
| 4,294,967,297 | no file has this number: the track is lost |
| 56, 57, 63, 64, 94, 222 | the numbers of the system calls in Linux |
| 16,418 and 3 | what `mmap` is asked for: memory of its own that can be read and written |
| 524,288 | how a file is opened: only for reading, and closed for other programs. No file is opened for writing |
| 18,446,744,073,709,551,516 | -100: names of files start in the current folder |
| 18,446,744,073,709,551,615 | -1: `mmap` gets no file |

`sha256.thy` says that message words, states and a chain exist that follow the standard step by step. Each step
fixes the next value, so there is only one such hash. A test compares the constants with the roots of the primes and the
eight words with the file (`test_the_hash_on_the_page`). `shasum -a 256 core/examples/checker/logic.trace` shows the same hash.
Other texts with this hash exist, but nobody knows how to find one. The definitions in these bytes are read as text like all others.

**macOS has a smaller promise**, [policy.thy](../../core/examples/checker/policy.thy). There the
library of the system ends the process, so the page speaks about the result of the function `holrecords`
and says how it must be called: with the arguments one after the other, each with a zero at the end. It
says the same about the files that were opened and read, and about the hash. The file for macOS is linked by the system's own tools, and the
code that gives the arguments and the memory to the function is not proved.

### Which image is proved

| System | SHA-256 of the image | Page | Joined proof |
| --- | --- | --- | --- |
| Linux | `4de934e795500cdd6bc74b8ba8e5da3232b9597e33f329888632d354b7e71076` | earlier, without the files and the hash | accepted by Go, Python and `holrecords` |
| macOS | `cdc8d6a688448a3c975be6888025d8c688b13dd1f8653daf666072da37b832f4` | earlier, without the files and the hash | accepted by Go, Python and `holrecords` |
| Linux and macOS | what Pel builds today | the one described here | none yet |

A theorem is about these bytes and no others. A changed program or compiler can give another image, and that one has
no theorem until the proof has run for it:
`python3 core/tests/whole.py holrecords --system linux --page --python --records`.

The run takes the bytes from the file that `program.py` wrote and proves the page for them, from the first instruction
to the exit ([start.thy](../../core/examples/checker/process/start.thy)). For macOS it does the same with the function.
The two accepted proofs have 56 files and 8.1 GB each. On a busy
Linux server with 64 cores Go took 260 s, `holrecords` 27 minutes and Python 87 minutes.

The checker's store, its tables and the contracts of its functions are not part of the page,
so nobody has to read them for it. These nine things remain:

1. **One other checker works:** the one in Go, the one in Python or an earlier `holrecords`.
   A checker cannot be the only witness for itself.
2. **The logic has no contradiction, and `rules.thy` is this logic.** They are the known rules of
   higher-order logic with three axioms: functions with equal values are equal, there is an
   infinite type, and there is a choice function. Compare them with `fusion.ml`, the kernel of
   HOL Light, and with its three axioms. That the rules are free of contradiction is known
   from set theory. Nothing here proves it. A test drops six conditions of the rules, one at a time,
   and then proves every statement ([false.thy](../../core/tests/false.thy)).
3. **`text.thy` reads a line as you do.** A test compares its rules, written once more by hand in
   Python, with what the Go and the Python checker read. They agree on each statement
   of the five base files ([trees.py](../../core/tests/trees.py)). A line with two blanks or an
   undeclared name writes down nothing ([unread.thy](../../core/tests/unread.thy)). Two names can
   look the same on the screen if they hold letters above byte 126. The checkers refuse such
   letters, the theorem does not say so.
4. **The definitions in the files mean what you think:** the numbers, the machine, the
   specification of a program. The theorem says "provable", not "true for real programs".
5. **The model of the processor and of the system calls is right.** `read` returns the bytes of a
   file, and the hardware does what the model says. The whole input and the whole output are each
   shorter than 2^63 bytes.
   One point goes beyond the manual of Linux: `read` changes only the bytes that it reports, after an error none.
6. **The file that runs is the one in the theorem,** and Linux loads it as its header says: all of it
   in one piece, to be read and run but not written, starting at byte 4,096.
7. **The names mean the files that you think of.** The page says that each argument was opened with exactly its
   letters, and that the bytes of which the theorem speaks are what `read` returned for these files, one file after the
   other. Which file has this name is a matter of the system. If a file changes while it is read, the theorem is about
   the bytes that `read` returned. With `--hide` or `--digest` on the command line the page says nothing about
   the files. That the first 17,008 bytes are `logic.trace` rests on their SHA-256. Wrong programs are
   in [unopened.thy](../../core/tests/unopened.thy): one that opens another name, closes a file too early or leaves
   one out does not meet the page.
8. **You look at the right line.** For a file without a `theorem` line the theorem says nothing. It
   says nothing about the printed text either.
9. **Each constant in a statement has a type that it can have,** and each type has the right number of
   arguments. Otherwise the statement is about something unknown.
