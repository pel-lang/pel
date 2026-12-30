# Build with open obligations

Use `pel build --obligations FILE` to see which functions a program uses,
where to review their callers and which executable you built. The build
can succeed while every obligation is open. This option adds no proof
search. The report cannot establish that a program is safe or correct.

## Programs with main

```sh
pel build examples/packet --out packet --objects parts --obligations packet.json
```

The `pel-program-obligations-v1` report identifies the entry, selected module
files, declarations, native adapters, linked component objects, compiler and
executable. Each function lists its direct calls before native optimization.
A generic function can appear as several instances. For a public function,
`inlined: true` records that the compiler expanded its implementation at
one or more call sites. Later passes can simplify that code or remove it.
A proof of the exported symbol covers only its own bytes.
`direct_branches` counts branch relocations targeting the symbol in
`pel.program.o` before linking. These can include calls or tail calls.
The count excludes indirect uses and other objects. It does not establish
that any call runs.

The program includes
functions reachable from its entry and public exports. A direct native
call is listed under its linker name with its ABI. The optional fields
`pointer_args` and `variadic_from` refer to parameter positions in the Pel
declaration, counted from zero. These identities describe the build and
grant no verification authority.

`--objects` saves `pel.program.o` and each component object. Programs with
process arguments or C adapters also have a `pel.platform.o` for startup
and argument access. Its identity appears under `host` in the report. These objects
are inputs to the linker. The report identifies the linked executable separately.

To check a single component in a fresh build, run
`pel check examples/packet --component load16`. This leaves the report
from the earlier build unchanged.

Use the [linked function workflow](programming.md#checking-a-linked-function)
to check an object in `parts` against an independently chosen declaration.
The original report remains open even after that check. Proof receipts have
their own inputs and scope.

## Programs with a public entry

From the project root, build the [disk server](programs/disk_server.md)
and inspect its startup function.

```sh
work=$(mktemp -d)
pel build core/examples/disk_server.pel disk_server \
    --out "$work/disk_server" --obligations "$work/open.json"
python3 - "$work" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys

folder = Path(sys.argv[1])
report = json.loads((folder / "open.json").read_text())
image = (folder / "disk_server").read_bytes()
assert sha256(image).hexdigest() == report["executable"]["sha256"]
start = report["functions"]["start_server"]
print(start["origin"], start["pages"])
print(start["callers"], start["calls"])
for name, unit in report["functions"].items():
    if unit["proof_blockers"]:
        print(name, unit["proof_blockers"], unit["frame"])
PY
```

The entry function calls `start_server`, which reserves memory with
`pages` and calls `timed_open`. Review how long those buffers live and
how callers handle allocation and storage errors. Follow `timed_open`
to its own module and inspect other callers before changing its contract.

## Reading a report

The JSON format is `pel-build-obligations-v1`. The program and every
function have `status` set to `open`. The `open` lists describe review
areas for each function and the whole program. These are conservative
categories. They give no count of remaining proof goals. Runtime checks,
previous checks of the same code and proof caches never discharge them.
The ordinary build can reuse a cached choice of optimizations. The report
identifies the bytes that this invocation actually produced.

- `entry`, `target`, `room_bytes` and `runtime_checks` identify the
  program, architecture and system, startup buffer sizes and requested
  runtime checks (`none`, `checked` or `needed`).
- `inputs` records byte counts and SHA-256 digests for the source (`.`)
  and the modules read by the builder. The reserved `system` module uses
  the target's declarations. Editing an unused function can change an
  input digest while leaving the selected program unchanged.
- `selection` describes the exact selected source given to the compiler.
  `compiler_sha256` identifies the `pel-core` executable. `payload`
  describes the compiler's machine code. Its zero-based byte `offset`
  in the executable is `null` if the code occurs more than once.
  `executable` covers the entire file, including startup and linker data.
- `functions` uses the names in the parsed selection, including generic
  instances, inline functions and system declarations. The `origin`
  gives a module and a one-based definition line. Generated helpers have
  a null origin. `pages` lists reservation lines. `with_io` records the
  declared effect. `conditions` counts parsed contract conditions,
  including implicit bounds and excluding hidden constant-table inputs.
- `calls` lists distinct direct calls in the parsed bodies, including
  guards. `callers` reverses those edges. This graph omits logical
  dependencies such as lemmas. An edge can disappear during optimization.
  The report makes no claim about execution paths, per-function machine
  code locations or which code runs at startup.

## Finding proof blockers

Each function's `proof_blockers` lists two kinds of obstacles to a
machine-code proof. The report uses the compiler's rules on the selected
program for the requested target. It lists every direct occurrence it
finds, even if another function would stop a check first. Follow
`callers` to see which code depends on that function.

- `pages` means the function requests temporary mappings. The proof
  producer lacks support for their allocation and release. This rule
  also covers a request for zero elements.
- `extended_call_frame` means the sum of `frame.input_words` and
  `frame.local_array_words` exceeds `frame.proof_limit_words`. The
  limit is 20 words without local arrays and 12 with them. A slice
  argument usually takes two words. A slice with a fixed length in its
  type takes one. Records contribute their fields. Each local stack
  array takes two slots regardless of its size.

`frame.page_wrapper_words` counts separate stack storage for mappings.
It is zero without mappings. Otherwise the wrapper uses three words
plus one per input word and one per mapping. For example, a function
with eight input words, one local array and nine mappings compares
10 against 12 and reserves 20 wrapper words. These counts omit array
contents, alignment, spills and outgoing calls. They cannot size a stack.
`frame` is null for a helper removed by inline expansion before the
compiler checks frames.

An empty list leaves all obligations open. Other proof obstacles can
remain. A separate check may give a different first diagnostic. For
example, a check of supplied bytes can stop while inferring a target
when the only system operations come from `pages`.

## Files and failures

Use two different new file names in existing, trusted directories.
The option requires executable output and cannot be combined with
`--library` or `--fastest`. Source lines starting with `//= ` are
reserved for compiler location markers.

The builder snapshots source inputs and checks them again before
publishing. It refuses existing files and symlinks, changed inputs and
a missing payload. It publishes the executable first and then the report
using hard links without replacement. This requires a filesystem with
hard links. A crash can leave just the executable. Only use the pair
after a successful command and compare the digests again after edits.

The report has mode `0600`. It includes names and hashes and omits
source text, file paths and payload bytes. Treat it as private metadata.
Anyone able to change both files can replace the hashes too. Use
`pel check` and `pel verify` separately for proof work.
