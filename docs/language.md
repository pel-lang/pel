# Reading a Pel project

A project groups functions, contracts and proof inputs in one directory.
Start with [reverse](../examples/reverse) for a loop or
[upcase](../examples/upcase) for a named predicate.
The [language reference](reference.md) covers syntax and proof obligations.
The [example index](../examples/README.md) groups projects by task.

## Files

| File | Role |
| --- | --- |
| `name.pel` | Function body and any local specifications |
| `name.peli` | Public interface, including the function contract when it is separate |
| `name.hints` | Loop invariants and termination measures kept outside the function body |
| `name.steps` | Instructions that guide proof search |
| `main.tests` | Example inputs and expected outputs for checking the contract |
| `pel.toml` | Build settings, including the executable target |
| `pel.pkg.json` | Source files and dependencies of a reusable package |
| `pel.lib.json` | Library exports and dependencies |
| `pel.app.json` | Application entry point, target and dependencies |
| `approved.lock` and `approved.text` | The local approval record and its readable form |

An interface can also supply shared definitions. For example,
[lists.peli](../examples/generic/lists.peli) defines a generic list and
operations on it.

The [views library](../examples/views/pel.lib.json) depends on the
[borrows package](../examples/borrows/pel.pkg.json). Keep the two
directories next to each other when copying the example. The
[storage guide](storage.md) explains how to build and verify the library.

A library can also supply source files to a command. The manifests for
[recordfile](../examples/recordfile/pel.app.json) and
[recordpair](../examples/recordpair/pel.app.json) select the same version
of [recordio](../examples/recordio/pel.lib.json). Each command proves its
own machine code with the selected definitions. Use
[`pel build --app`](delivery.md#commands-with-dependencies) for these projects.

## Inputs and results

A parameter of type `&[u8]` is a read-only byte slice. A parameter of type
`&mut [u8]` allows writes subject to the contract. `s.len()` is the number of
elements in the slice. In `-> (r: usize)`, the name `r` lets the contract
refer to the returned value.

A `requires` clause describes what callers must establish. Each `ensures`
clause must hold when the function returns. Here are three phrases from
the [reversal example](../examples/reverse/main.pel).

| Expression | Meaning |
| --- | --- |
| `input.len() <= out.len()` | The input fits in the output buffer. |
| `r == input.len()` | The returned length equals the input length. |
| `forall j in input.len()..out.len(): out[j] == old(out)[j]` | Every unused output byte retains its entry value. |

Ranges exclude the upper endpoint. An empty range contributes no cases.
A `spec fn` gives a name to part of a specification, such as the ASCII
predicate in `upcase`. The implication `a ==> b` requires `b` whenever `a`
holds.

In a [command](reference.md#commands), `main` receives a workspace and the
argument bytes. [Bytecount](../examples/bytecount/main.pel) writes the
answer directly to standard output. Its contract relates those bytes to
the data read across all input files.

## Loops and proof guidance

A loop invariant describes the state before an iteration. Pel needs to
establish it at entry and preserve it across the body. A `decreases`
expression supplies a measure of progress when the prover needs one.
The [tutorial](tutorial.md) shows the relationship between a loop and
its invariant.

For a loop with several exits, put a numeric assignment such as `st = 2;`
just before `break;`. Pel can use that value when reasoning about the exit.
[File comparison](../examples/filecmp/cmp_fds.pel) uses separate values for
EOF, a mismatch and an I/O error. See [loop rules](reference.md#loops).

If a proof fails, use `pel build DIR --json` to locate the obligation.
Look at the index bounds, possible aliases and what previous calls guarantee.
If the code is correct, a stronger invariant or a small proof step may
supply a missing fact. Changing the contract also changes the obligation
that a recipient is being asked to approve.

## Larger examples

- [Records](../examples/records) uses nested structures and tagged values.
- [Buffer handoff](../examples/handoff) passes owned storage across functions.
- [Arenas](../examples/arenas) manages space inside a caller-provided region.
- [Vectors](../examples/vectors) exercises generic operations on resizable data.

Check the target and assumptions for each build against the
[execution model](executables.md).
