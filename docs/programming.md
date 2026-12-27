# Writing a program

A Pel program starts in `fn main() -> error`. Put this in `main.pel`.

```pel
use io: read_all, write_all;

fn main() -> error with io {
    let input = read_all(0)?;
    write_all(1, input)?;
    return 0;
}
```

From the directory containing that file, with [Pel on your path](install.md), run

```sh
pel check --types .
printf 'hello\n' | pel run .
pel build . -o echo_input
```

`0` and `1` are the standard input and output descriptors. `read_all` returns a buffer
and an error status. The `?` propagates a nonzero status and gives you the buffer
on success. `write_all` borrows its bytes. Pel releases the buffer on either exit.
A zero result from `main` gives the process exit code 0. An error gives exit code 1.

## What was checked

| Command | Result |
| --- | --- |
| `pel check --types .` | Checks the selected source, including types, ownership, borrowing and declared effects. |
| `pel check --types --watch .` | Keeps the compiler running and reports source errors as you edit the program. |
| `pel check examples/size_diff difference` | Checks one public function under its proposed contract in the executable. |
| `pel check examples/packet --component load16` | Builds the program and checks a proof for the selected function in the executable. |
| `pel check . --json` | Lists the open machine obligations. Exits with status 1 while the program is unproved. |
| `pel build --watch . -o app` | Rebuilds the executable after each edit. Machine obligations stay open. |
| `pel build . -o app --obligations open.json` | Writes a native executable and a [report](build-obligations.md). Use two new paths. |
| `pel run . -- first second` | Builds and runs the program with two arguments. |

The program can run before proof search. To check a machine-code claim for a function,
see [Checking a linked function](#checking-a-linked-function). Whole-program proofs are
currently available for [another entry convention](start.md#a-program-that-reads-its-input).

## Checking edits

Run `pel check --types --watch .` in a second terminal while editing.
Save the entry file, a local or standard module, or the `.pel` body or
`.peli` declaration of a selected component. The compiler follows changes to
`use` declarations and checks again when a missing file appears. It compares
the inputs again before showing each result, so quick saves can produce one
report. File notifications wake the compiler between periodic checks. It
compares contents even when timestamps stay the same. Fix errors and save
again in the same session. Press Ctrl-C to stop.

To try a program as you edit, run `pel build --watch . -o app`. Run `./app` in
another terminal. The compiler reuses machine code for functions that remain
identical after inlining. It checks the inputs again after linking, including
objects passed with `--link` and C files passed with `--host`. A failed build
leaves the previous executable in place. Use a single build without `--watch`
to save objects or an obligations report.

With `--link`, the supplied declaration determines how calls are checked.
A successful source check leaves the machine obligations open, including the
behavior of any supplied object. To list those obligations, run
`pel check . --json` separately with the same `--link` arguments.

## Files and names

A directory argument selects its `main.pel`. An explicit filename works too.
Put local modules beside the entry file. Write `use lines: reverse_lines;` to
use a definition from `lines.pel`, or `use lines: reverse_lines as reverse;`
to rename it locally. The compiler selects the entry and its dependencies.
A local file and a standard library module cannot share an imported name.

A [seal](../compiler/README.md#local-identities-and-sealed-records) limits who can
construct or inspect a representation. Mark helpers inside it `private`.
Use `pub fn` for functions you want to export at a machine boundary. Ordinary
functions can be shared between Pel modules without a public machine symbol.

## Values and buffers

```pel
use vector: Vector, vector, append;

fn positions(data: &[u8], marker: u8) -> (Vector[usize], error) with alloc {
    let mut hits = vector[usize]()?;
    for i in 0..data.len() {
        if data[i] == marker { append(hits, i)?; }
    }
    return (move(hits), 0);
}
```

- `let` binds a value. `let mut` allows updates. A loop over `a..b` excludes `b`.
  Operands are evaluated left to right. Boolean operators short circuit.
- `Buffer[T]` owns its storage. `allocate[T](n)?` returns zero-initialized elements.
  `resize(buffer, n)?` preserves the common prefix. An allocation failure leaves
  the old buffer intact. `move(value)` transfers a named owner.
- `&[T]` is a shared view and `&mut [T]` an exclusive one. Pass a buffer directly
  or lend a subrange such as `input[2..]`. A call can return a view of its input.
  Use the view for the last time before resizing or moving the owner.
- `with alloc` permits allocation and release. `with io` also permits I/O.
  A function without either effect can still modify exclusive inputs.
- `u8`, `u16`, `u32`, `u64` and `usize` are unsigned. Arithmetic uses 64-bit words.
  Out-of-range narrowing and indexing fail with status 34. Overflow fails with 75.
  In an infallible function a failed check traps. `data[i: le u16]` reads two
  little-endian bytes at byte offset `i`. Use `be` for big-endian.
- Use `x.wrapping_add(y)`, `x.wrapping_sub(y)` or `x.wrapping_mul(y)` for the low
  64 bits. `x.add_high(y)` returns the carry bit and `x.mul_high(y)` returns the
  upper 64 bits of a full product. These operations also work in constants and
  contracts.
- An element or field of type `bool` takes one byte. New storage starts at
  `false`. Use `u8` when every bit of a byte matters.
- `"text"` is a byte slice with static lifetime. Use `\n`, `\0` or `\xFF` to
  include specific bytes. There is no implicit terminator.

A generic function gets a concrete implementation for each type it uses. Supply
the type when constructing an empty vector. Calls such as `append(bytes, 3)?`
infer the width of the literal from the other argument. The compiler still
checks that the value fits. See [generic operations](../compiler/README.md#function-parameters-at-compile-time)
for passing implementations to a generic function.

## Collections and errors

[The vector module](../lib/vector.pel) defines `Vector[T]` in Pel. Use `items(v)`
to read its elements, `items_mut(v)` to edit them, and `reserve(v, n)?` to make
room for at least `n` elements. `extend(v, data)?` appends a slice of copyable
elements. `pop(v)?` transfers the last element to the caller.
An empty vector gives status 34. A failed `append(v, move(x))` leaves the vector
unchanged and releases the transferred value.

[`ByteMap[T]`](../lib/byte_map.pel) owns a copy of each byte key and the value you
give it. Keys can be empty or contain zero bytes. `get` and `get_mut` return a
slice of length one for a hit or zero for a miss.

```pel
use byte_map: byte_map, insert, get_mut, remove;

fn count() -> (usize, error) with alloc {
    let mut counts = byte_map[usize]()?;
    insert(counts, "red", 1)?;
    let mut hit = get_mut(counts, "red");
    if hit.len() > 0 { hit[0] = hit[0] + 1; }
    return (remove(counts, "red")?, 0);
}
```

Replacing a value releases the old one. Failed insertion consumes the supplied
value and leaves existing entries intact. `remove` transfers the stored value
or returns status 2. The table retains capacity and reuses vacated slots.
Its deterministic hash can give linear lookup time for adversarial inputs.

[Stable sorting](../lib/ordering.pel) takes a context slice, a mutable slice of
copyable values and a strict ordering function. A call such as
`stable_sort[Row, u8, fn earlier](data, rows)?` keeps ties in their input order.
Allocation failure leaves the rows untouched.

[Integer conversion](../lib/digits.pel) works in bases 2 through 36.
`parse_uint(text, base)?` reads ASCII digits in either case. It rejects signs,
whitespace and invalid digits with status 22. Overflow gives 75.
`format_uint(out, value, base)?` writes lowercase digits, returns the length
and leaves the output untouched if the space is insufficient (status 28).

A buffer or vector can own other buffers. For example,
`let mut rows = allocate[Buffer[u8]](n)?;` creates `n` empty rows.
Use `resize(rows[i], width)?;` to grow one. Taking a row with
`let row = take(rows[i]);` transfers its storage and leaves an empty row.
A live view into that row prevents the transfer.

An error can be handled locally. For example, with `pop` imported, this function
uses a default for an empty vector and propagates any other error.

```pel
fn last_or(v: &mut Vector[usize], fallback: usize) -> (usize, error) with alloc {
    match try pop(v) {
        ok(value) { return (value, 0); }
        error(code) {
            if code == 34 { return (fallback, 0); }
            fail code;
        }
    }
}
```

The [line filter](../examples/reverse_lines/main.pel) uses a vector, a borrowed
byte slice and a [separate module](../examples/reverse_lines/lines.pel).
Run these commands from the repository root.

```sh
printf 'one\ntwo\n' | pel run examples/reverse_lines
pel run examples/cat -- README.md
```

## Arguments and files

[The process module](../lib/process.pel) supplies `argument_count()` and
`argument(i)?`. Index 0 denotes the first argument after the program name.
Each argument is an owned buffer of bytes. File names need no UTF-8 conversion.

```pel
use file: open_file, contents;
use io: write_all;
use process: argument;

fn main() -> error with io {
    let path = argument(0)?;
    using input = open_file(path)?;
    let data = contents(input)?;
    write_all(1, data)?;
    return 0;
}
```

A successful `using` registers a finalizer. The binding stays in its scope.
Leaving the scope closes the file, including on a propagated error. Finalizers
run in reverse order and the first error wins. A trap or process termination
can interrupt cleanup. See [scoped resources](../compiler/providers.md).

| Module | Operations |
| --- | --- |
| [file](../lib/file.pel) | `open_file` opens for reading. `create_file` requires a new file. `append_file` creates or appends. Paths containing a zero byte are rejected. |
| [file](../lib/file.pel) | `read_file` fills up to one buffer and returns a count. `contents` reads the remaining bytes. `write_file` writes all bytes. `sync_file` requests an OS flush. |
| [io](../lib/io.pel) | `read_all` and `write_all` operate on raw descriptors. `read_limit(fd, n)` reads at most `n` bytes and probes one more byte for EOF. Excess input gives status 27. |

For bounded memory, use the [streaming file reader](../examples/cat/main.pel).
An OS error can occur after a partial read or write. Propagating the error
does not undo earlier effects.

## Checking a linked function

A program can carry a contract on a public function. The
[size comparison tool](../examples/size_diff/main.pel) uses this one.

```pel
pub fn difference(a: usize, b: usize) -> usize
    ensures a >= b ==> result == a - b,
        a < b ==> result == b - a
{
    if a > b { return a - b; }
    return b - a;
}
```

Run `pel check examples/size_diff difference`. Pel builds the program,
prints the proposed machine contract and checks the complete symbol in the
object and executable. Use `--watch` to repeat on each edit. A JSON response
includes the proposed `declaration` and the selected `symbol`.

To keep the proof, use a new directory.

```sh
work=$(mktemp -d)
pel check examples/size_diff difference --out "$work/proof"
cat "$work/proof/contract.peli"
```

Review the declaration before accepting it. The proof establishes what
the machine code does under that declaration. It does not certify the
compiler's translation of the source contract. A recipient can specify
the expected declaration independently.

```sh
cat > "$work/expected.peli" <<'EOF'
fn difference(a: usize, b: usize) -> usize
    stack 0
    ensures a >= b ==> result == a - b, a < b ==> result == b - a;
EOF
pel verify "$work/proof" "$work/expected.peli" --object "$work/proof/component.o" --program "$work/proof/program" --python
```

The verifier checks the proof against the declaration you supply. Two
declarations that differ only in whitespace can name the same proposition.
The receipt records the hash of your exact declaration. Keep the symbol,
interface, machine image and linked program together. Different symbols can have the same behavior
and even the same bytes.

For this form of `pel check`, choose a pure `pub fn` with an explicit
postcondition. The receiver must support the argument and result types.
The default claim requires a fixed stack pointer and a symbol with no
relocations. A bounds check and its trap stay in the proof. The prover
must show that the trap is unreachable under the stated conditions.
The caller and the rest of the program remain open.

### A separate declaration

A component has a contract and a separate implementation. The
[packet reader](../examples/packet/main.pel) imports `load16` to read a
little-endian length. [The contract](../examples/packet/load16.peli) defines the
result for indices with two readable bytes left. [The body](../examples/packet/load16.pel)
implements it. Both files use the same module stem. A component has one `impl`
and can use helpers and other modules.

To check the linked function as you edit, run
`pel check examples/packet --component load16 --watch`. The name after
`--component` is the module stem. The declaration selects the function.
When the declaration and the function bytes stay identical, Pel can submit
the previous proof again. Without external objects or C files the session can
also keep the previous executable if every linker input is identical.
The verifier checks the named bytes in the selected executable each time.
A successful result covers that function under its preconditions.
The caller and the complete program remain open.

To keep the proof and the exact files that were checked, use a new directory.

```sh
work=$(mktemp -d)
page=examples/packet/load16.peli
pel check examples/packet --component load16 --out "$work/proof"
pel verify "$work/proof" "$page" --object "$work/proof/component.o" --program "$work/proof/program"
```

A recipient supplies their own copy of the declaration. Add `--python` for a
second checker. With `--json`, read `component.accepted` for the function and
`program_status` for the whole program. In watch mode each result occupies
one line. Use `--out` with a single check.

You can also check an object from an existing build.

```sh
work=$(mktemp -d)
page=examples/packet/load16.peli
pel build examples/packet -o "$work/packet" --objects "$work/parts"
printf '\005\000hello' | "$work/packet"
pel check "$page" --object "$work/parts/load16.o" --out "$work/proof"
pel verify "$work/proof" "$page" --object "$work/parts/load16.o" --program "$work/packet"
```

The objects directory contains `pel.program.o` and one object per separately
compiled or supplied component. A program with host calls also has
`pel.platform.o`. The [size comparison tool](../examples/size_diff)
reads two of these objects and reports function sizes in bytes.

The program prints `hello`. The caller checks the preconditions before the call.
The separately compiled component can assume those preconditions. The object
in `parts` is the one passed to the linker. The check covers the entire
function in the object and those bytes at the named symbol in the executable.

The proof covers the function under its stated conditions. The input loop,
caller, allocation, linking process and behavior of the program as a whole
remain open. Some machine instructions and contracts exceed what the
automatic prover can currently handle.

Use `--link FILE.peli FILE.o` to supply a replacement for an imported module.
The file stem selects the module. The chosen declaration and object take
precedence over the local body. Check the replacement on its own bytes.

To build just the component, use `pel build --library --contract "$page"
examples/packet/load16.pel -o "$work/load16.o"`. That produces an object
and C header with input checks in the implementation. Add `--assume-inputs`
only if the caller establishes the preconditions.

## Host functions

A Pel module can declare an operation provided by a C adapter.

```pel
extern fn send(data: &[u8]) -> (usize, error) with io;
```

Pass `--host adapter.c` to `pel build` or `pel run`. The driver snapshots
the C source and supplies a generated `pel_host.h`. For this declaration,
the C signature is `pel_result pel_host_send(const uint8_t *, uint64_t)`.
The two fields of `pel_result` are `uint64_t value` and `uint64_t error`.
A word or a status alone uses `uint64_t`. A mutable slice uses `uint8_t *`
followed by its length. A zero-length slice may have a null pointer.

Host code must respect the slice bounds and access mode and must not retain
borrowed pointers. Use only adapters and objects you trust. The compiler checks
the Pel calls and includes the C prototypes when compiling adapters. Neither
that type check nor a component receipt establishes any native operation's
memory safety or behavior.

Pel emits the program and its [platform support](../compiler/src/arm64/platform.rs)
as AArch64 objects. File and process operations use the system C library.
Both macOS and Linux use `ld` to link ordinary programs. On macOS, install
the command line tools for the SDK. On Linux, install binutils and the
development files for libc, including the startup objects. A program
with `--host` uses the system C compiler to compile and link the adapter.
