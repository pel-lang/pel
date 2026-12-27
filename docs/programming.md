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
| `pel check . --json` | Lists the open machine obligations. Exits with status 1 while the program is unproved. |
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
report. Fix errors and save again in the same session. Press Ctrl-C to stop.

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
room for at least `n` elements. `pop(v)?` transfers the last element to the caller.
An empty vector gives status 34. A failed `append(v, move(x))` leaves the vector
unchanged and releases the transferred value.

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

A component has a contract and a separate implementation. The
[packet reader](../examples/packet/main.pel) imports `load16` to read a
little-endian length. [The contract](../examples/packet/load16.peli) defines the
result for indices with two readable bytes left. [The body](../examples/packet/load16.pel)
implements it. Both files use the same module stem. A component has one `impl`
and can use helpers and other modules.

```sh
work=$(mktemp -d)
page=examples/packet/load16.peli
pel build examples/packet -o "$work/packet" --objects "$work/parts"
printf '\005\000hello' | "$work/packet"
pel check "$page" --object "$work/parts/load16.o" --out "$work/proof"
pel verify "$work/proof" "$page" --object "$work/parts/load16.o" --program "$work/packet"
```

The program prints `hello`. The caller checks the preconditions before the call.
The separately compiled component can assume those preconditions. The object
in `parts` is the one passed to the linker. A recipient chooses their own copy
of the declaration, checks the proof against the entire function in the object,
and checks those bytes at the named symbol in the executable. Add `--python`
to replay with a second checker.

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
memory safety or behavior. [The platform adapter](../lib/platform.c) supplies
the system operations used by the standard library.
