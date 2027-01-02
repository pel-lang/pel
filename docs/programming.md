# Writing a program

A Pel program starts in `main`. Put this in `main.pel`.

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

A function that has nothing to return can omit the arrow. Use `return;`
to leave early or let the function run to the end.

```pel
fn mark(bytes: &mut [u8]) {
    if bytes.len() == 0 { return; }
    bytes[0] = 1;
}
```

Call it with `mark(bytes);`. Its function type is `fn(&mut [u8])`.
You can also write `-> ()` for the empty result. A hosted `fn main()`
exits with code 0 on normal completion. To propagate errors with `?`,
declare an error result as in the first example.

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

### Static Linux filters

`pel build examples/squeeze --static-linux events.pel -o squeeze` produces a
Linux AArch64 executable and a model of its visible effects. Choose two new
paths. This target works on both supported hosts without a Linux linker.

Start `fn main() -> error with io` with one `local_array[u8](N)` in a mutable
binding. Write a filter using `read`, `write`, byte accesses, unsigned
arithmetic and loops. Each unbounded loop must issue a system call on
every path back to the top. Counted loops can process bytes between calls.

Modules can supply nonrecursive helpers with scalar arguments and at most
one byte slice. Supported scalars are `usize`, `u8` and `bool`. Error paths
must propagate directly. This target has no allocator, host objects, thread
runtime or command line. Some operations, including calls that could trap,
need the hosted target. A build with an unsupported operation stops before
creating either file.

[Check the filter](../examples/squeeze/README.md#check-the-linux-executable)
against a model you have reviewed. The check starts at the ELF entry and
covers successive requests and the exit request on return. It leaves eventual
termination and the translation from application to model open.

## Files and names

A directory argument selects its `main.pel`. An explicit filename works too.
Put local modules beside the entry file. Choose the names you need with
`use lines: reverse_lines;` or give one a local name with
`use lines: reverse_lines as reverse;`.

If two modules use the same name, you can name the modules instead.
The [KV server](../examples/kv/main.pel) uses `use ring as fifo;` and
`use priority as timers;`. It calls `fifo::length(clients.changes)` and
`timers::length(clients.timers)`. Each call identifies its own collection.

`use tcp as net;` brings in just the name `net`. Use it for types such as
`net::Peer[S]`, constants such as `net::WOULD_BLOCK` and callbacks such as
`fn net::peer_hash[App]`. A module alias starts with a lowercase letter
or an underscore. `use tcp;` makes the names available both directly and
through `tcp::`. A list such as `use tcp: Stream;` imports only what it lists.

The compiler selects the entry and its dependencies. A local file and a
standard library module cannot share an imported name.

To share code between programs, put a `pel.paths` file beside each entry.
For example, both `pack/main.pel` and `query/main.pel` can import
`use codec: decode;` from `shared/codec.pel` when `pack/pel.paths` and
`query/pel.paths` each contain this line.

```text
../shared
```

List one relative directory per line. Pel ignores blank lines and trims
surrounding whitespace. A directory name can include spaces. The same
directories apply to all imports in the program. Each imported module
must have a unique source, regardless of directory order.

If an implementation differs across targets, supply `lines.macos.pel` and
`lines.linux.pel`. The import stays the same. Pick either a shared module
or a target file for each system. Pel rejects an ambiguous choice. A
separately compiled implementation on either target uses the same
`lines.peli` declaration beside the source file. The [file library](../lib/file.pel) gets its
[macOS](../lib/file_flags.macos.pel) and [Linux](../lib/file_flags.linux.pel)
flags this way.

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
- Braces form a scope. A standalone block can end a borrow or close a file
  before the next statement. A `while true` loop falls through only via
  `break`. A loop that returns on every exit needs no trailing return.
- `Buffer[T]` owns its storage. `allocate[T](n)?` returns zero-initialized elements.
  `resize(buffer, n)?` preserves the common prefix. An allocation failure leaves
  the old buffer intact. `move(value)` transfers a named owner.
- `let mut bins = local_array[usize](256);` creates a zeroed exclusive slice
  in the current function without calling the allocator. Choose any integer
  element type and a positive length given by a literal or named constant.
  Declare it outside loops and recursive functions. You may lend it to a
  helper. A view into it cannot leave the function. The
  [local storage limits](../compiler/README.md#local-arrays) apply to each
  activation.
- `&[T]` is a shared view and `&mut [T]` an exclusive one. Pass a buffer directly
  or lend a subrange such as `input[2..]`. A call can return a view of its input.
  Use the view for the last time before resizing or moving the owner.
  A temporary view also keeps its loan while later arguments and indices
  are evaluated. Finish overlapping writes before taking the view.
- `with alloc` permits allocation and release. `with io` also permits I/O.
  A function without either effect can still modify exclusive inputs.
- `let words = le_view[u32](data[8..])?;` borrows little-endian integers
  directly from a byte slice. The result is a read-only `&[u32]`. No data is
  copied. The start address and byte count must be multiples of four unless
  the slice is empty. Invalid layouts return status 22. Use `match try` to
  handle that error locally. Other [integer types](../compiler/README.md#little-endian-views)
  follow the same rule. For unaligned data, use a byte field instead.
- An element or field of type `bool` takes one byte. New storage starts at
  `false`. Use `u8` when every bit of a byte matters.
- `"text"` is a byte slice with static lifetime. Use `\n`, `\0` or `\xFF` to
  include specific bytes. There is no implicit terminator.

Use `_` for a value you will not read. For example,
`let _ = remove(map, key)?;` ignores the removed entry and propagates a
failure. The expression runs once. An owner discarded with `let _` is
released at the end of the statement. A resource bound by `using _` stays
open until its scope ends.

You can use `_` more than once, including in parameters, patterns and
loops such as `for _ in 0..3`. A callback can write
`fn key(_: &[u8], row: Row) -> usize` when it needs only the row. A
parameter still receives its argument, with the usual type and ownership checks.

A record of numbers and booleans can be copied, assigned and returned by
value. The same rule applies to nested records with those fields.

```pel
struct Span { start: usize, end: usize }

fn ordered(span: Span) -> Span {
    let mut result_span = span;
    if span.start > span.end {
        result_span = Span { start: span.end, end: span.start };
    }
    return result_span;
}
```

If a field and a value have the same name, write it once. For example,
`Span { start, end }` means `Span { start: start, end: end }`. Pel evaluates
the fields in the order you write them. You can mix the two forms, as in
`Span { start, end: start + width }`. Moving an owner still takes an
explicit `move`, as in `Page { number, data: move(data) }`.

For an owned buffer or a record containing buffers, use a fresh value or
`move(source)` to replace a mutable destination. The replacement must be
ready before Pel releases the old storage. Side effects during evaluation
still take effect. You cannot replace storage while a live view depends on
it. Affine records and records containing views do not support
whole-record replacement.

You can copy a record out of a borrow if it contains only numbers,
booleans and other such records. Each record must be open or a sealed
`zero struct`, and none can be affine. Copying a sealed key preserves its
type and keeps its fields private. Editing the copy leaves the original alone.

```pel
struct Range { first: usize, last: usize }
struct Page { rows: Range, count: usize }

fn suffix(page: &Page, first: usize) -> Range {
    let mut rows = page.rows;
    rows.first = first;
    return rows;
}
```

A parameter of type `Range` receives a copy. A parameter of type
`&mut Range` can edit the original when its caller has exclusive access.
Calling `move` on a borrowed record is always an error.

A generic function gets a concrete implementation for each type it uses. Supply
the type when constructing an empty vector. Given a `Vector[u8]`, both
`append(bytes, 3)?` and `append(bytes, n + 1)?` use `u8` as the element type.
Pel evaluates the argument at its usual width and checks that the result
fits before calling `append`. See [generic operations](../compiler/README.md#function-parameters-at-compile-time)
for passing implementations to a generic function.

### Choosing a function at run time

A function can be an ordinary value. Here the caller chooses whether a
new reading replaces a previous one.

```pel
fn retain(old_value: usize, reading: usize) -> usize { return old_value; }
fn replace(old_value: usize, reading: usize) -> usize { return reading; }

fn update(current: usize, reading: usize, accept: bool) -> usize {
    let mut combine: fn(usize, usize) -> usize = fn retain;
    if accept { combine = fn replace; }
    return combine(current, reading);
}
```

The same value can be passed to a generic function or stored in a record.
For a generic target, supply all type arguments when taking its value.
For example, `fn first[u16]` selects the `u16` instance of
`fn first[T](a: T, b: T) -> T`.

Inside a `seal`, you can pass a private function from that block as a
callback. The recipient can invoke the callback while its name stays
private. Pass any state the function needs as an argument. See
[function values](../compiler/README.md#function-values) for access,
effects and storage.

### Borrowing several values in a callback

A callback can borrow a limit and update a counter. Group the two
loans in a record at the call site.

```pel
use byte_map: ByteMap, visit;

struct Scan { limit: &usize, matches: &mut usize }

fn count(scan: &mut Scan, key: &[u8], value: &usize) -> error {
    if value >= scan.limit {
        scan.matches = scan.matches + 1;
    }
    return 0;
}

fn collect(table: &ByteMap[usize], limit: usize) -> (usize, error) {
    let mut hits = 0;
    visit[fn count](table, Scan { limit: limit, matches: hits })?;
    return (hits, 0);
}
```

The call borrows `hits` for writing. Each assignment in `count` updates
the original variable. The limit stays read-only.

The map's `visit` declares `with each`, where `each` names its
[static operation](../compiler/README.md#function-parameters-at-compile-time).
Selecting `count` requires no allocation or I/O. Selecting a callback
that writes to a file requires `with io` on the caller.

A group passed directly to a call can borrow local variables, fields or
indexed elements. The usual overlap rules apply throughout the call.
A returned slice keeps its source buffer borrowed.

To keep a loan in a record, borrow an element of a slice or buffer.
For example, `struct Mark[T] { index: usize, value: &mut T }` can hold
a position alongside the corresponding element. A function can return
such a record when the caller owns the storage. A local variable like
`hits` above can only be lent for the call.

### Editing a value in place

```pel
fn bump(n: &mut u16) -> error {
    n = n + 1;
    return 0;
}

fn update(bins: &mut [u16], index: usize) -> error {
    return bump(bins[index]);
}

fn last[T](values: &mut [T]) -> (&mut T, error) {
    if values.len() == 0 { fail 2; }
    return (values[values.len() - 1], 0);
}

fn bump_last(bins: &mut [u16]) -> error {
    return bump(last(bins)?);
}
```

Pass a mutable variable, a field or an element of the exact type.
An encoded byte field such as `bytes[i: le u16]` needs a separate read
and write. Assignments completed before an error remain visible.

Here `last` lends one element to its caller. On an empty slice, `?` returns
the error before `bump` runs. On success, `bump` changes the original
element. You can also bind the result with `let mut value = last(bins)?;`
and assign to `value`. Use `&T` for read access.

An explicit type distinguishes an element loan from a copy. For example,
`let mut x: &mut u16 = bins[0];` lets you change `bins[0]` through `x`.
With `let mut x = bins[0];`, changes to `x` affect only the copy.

Return an indexed element of caller-owned storage or an existing loan of
one. You cannot return a loan of a local buffer or a variable lent only
for a call. The [scheduler](../examples/schedule/graph.pel) uses this
pattern to check a job key once and give the caller access to the job.

A generic `&mut T` works for integers, booleans, records and owned
buffers. For `T = Buffer[u8]`, the callback receives `&mut Buffer[u8]`
and can resize it. A shared `&T` in that case gives a read-only `&[u8]`.
Use `&mut [u8]` when only the bytes need to change.

### Signed and unsigned integers

Use `i8`, `i16`, `i32` or `i64` for signed values and `u8`, `u16`, `u32`
or `u64` for unsigned values. `usize` is an alias for `u64`. You can
use either kind in constants, arrays, buffers, records and byte fields.

For example, save this as `main.pel` to flag a negative reading from
the first two bytes of standard input.

```pel
use io: read_all, write_all;

fn main() -> error with io {
    let data = read_all(0)?;
    let sample = data[0: le i16];
    if sample < 0 { write_all(1, "below zero\n")?; }
    return 0;
}
```

```sh
printf '\366\377' | pel run .
```

The bytes encode `-10` in little-endian order, so this prints `below zero`.
Use `be` for big-endian. The offset counts bytes and needs no alignment.
If the field extends beyond the input, the read fails with status 34.

Arithmetic uses 64 bits. Use operands of the same signedness in arithmetic
and comparisons. A plain unsigned literal such as `0` can also go with a
signed value if the literal fits `i64`.

Implicit conversions preserve the value. Assigning `255` to an `i8` fails
with status 34. An explicit cast keeps the low bits, so `255 as i8` gives
`-1`. A negative index fails with 34.

Overflow fails with 75 and a zero divisor with 33. An infallible function
traps on a failed check. Shift counts must be unsigned and below 64.
Signed `>>` copies the sign bit. Signed `<<` drops high bits, while unsigned
`<<` fails if it loses a set bit.

Use `wrapping_add`, `wrapping_sub` or `wrapping_mul` for the low 64 bits.
For unsigned values `x.add_high(y)` returns the carry and `x.mul_high(y)`
returns the upper 64 bits of a product. `x.leading_zeros()` and
`x.trailing_zeros()` count bits after extension to 64 bits and give 64 for
zero. See [integer operations](../compiler/README.md#integers) for details.

## Collections and errors

[The vector module](../lib/vector.pel) defines `Vector[T]` in Pel. Use `items(v)`
to read its elements, `items_mut(v)` to edit them, and `reserve(v, n)?` to make
room for at least `n` elements. `extend(v, data)?` appends a slice of copyable
elements. `pop(v)?` transfers the last element to the caller.
An empty vector gives status 34. A failed `append(v, move(x))` leaves the vector
unchanged and releases the transferred value.

Use `clear(v);` to reuse the allocation, or `truncate(v, n);` to keep the
first `n` elements. Neither grows the vector. Both release any buffers in
removed elements, from last to first, and leave `capacity(v)` unchanged.
Both require `with alloc`. For elements without buffers, each operation
only changes the length. Clearing a vector does not erase its old bytes.

[`Ring[T]`](../lib/ring.pel) is a fixed-capacity double-ended queue.
Use `push_back` and `pop_front` for first-in, first-out order.
`push_front` puts an item first and `pop_back` takes the last item.
All four can transfer ownership of buffers and records.

A push into a full ring returns error 34 and drops the incoming value.
The queued items stay in place. Check `length(r) < capacity(r)` before
moving a value if you need to keep it when the queue is full. A pop
from an empty ring also returns error 34.

Save this as `jobs.pel` and run `pel run jobs.pel`. The retry goes
first on stdout, followed by the regular job. The last job goes to
stderr for later handling.

```pel
use io: write_all;
use ring: ring, length, push_back, push_front, pop_front, pop_back;

fn job(name: &[u8]) -> (Buffer[u8], error) with alloc {
    let mut data = allocate[u8](name.len())?;
    for i in 0..name.len() { data[i] = name[i]; }
    return (move(data), 0);
}

fn main() -> error with io {
    let mut jobs = ring[Buffer[u8]](3)?;
    let regular = job("regular\n")?;
    push_back(jobs, move(regular))?;
    push_front(jobs, job("retry\n")?)?;
    push_back(jobs, job("later\n")?)?;
    let deferred = pop_back(jobs)?;
    while length(jobs) != 0 {
        let next = pop_front(jobs)?;
        write_all(1, next)?;
    }
    return write_all(2, deferred);
}
```

For a sliding window of copyable elements, `extend(r, data)?` keeps the
most recent elements and overwrites older ones as needed. Borrow the
oldest contiguous chunk with `front(r)`, then advance past it with
`discard(r, n)?`. Discarding only advances the queue. An owned value
in a discarded slot remains there until the slot is reused or the ring
is dropped. The [tail example](../examples/tail_bytes/) reads a stream
of unknown length.

[`ByteMap[T]`](../lib/byte_map.pel) owns a copy of each byte key and the value you
give it. Keys can be empty or contain zero bytes.

`get(map, key)` returns [`Option[&T]`](../lib/option.pel). A missing key gives `none`. An
existing key gives `some(value)`, even if that value is an empty buffer.
Use `get_mut` for an exclusive loan. A write through `some(mut value)`
changes the stored element. Finish using it before changing the map.
The same type works for a hash map, a pool and a sequence. Import
`use option: Option;` to name it in a signature.

`visit` lends each key and value to a callback with mutable state, in
unspecified order. The first error stops the visit.
The [snapshot writer](../examples/kv/snapshot.pel) passes a file and
an output buffer together. The [exporter](../examples/kv_dump/README.md)
uses the same visitor with just a reusable frame buffer.

```pel
use byte_map: byte_map, insert, get_mut, remove;

fn count() -> (usize, error) with alloc {
    let mut counts = byte_map[usize]()?;
    insert(counts, "red", 1)?;
    let some(mut count) = get_mut(counts, "red") else { fail 2; };
    count = count + 1;
    return (remove(counts, "red")?, 0);
}
```

Replacing a value releases the old one. Failed insertion consumes the supplied
value and leaves existing entries intact. `remove` transfers the stored value
or returns status 2. The table retains capacity and reuses vacated slots.
Its deterministic hash can give linear lookup time for adversarial inputs.

For keys such as grid coordinates, use [`HashMap[K, V]`](collections.md).
Supply hash and equality functions once when you create the map.
Values can own buffers and other collections.

Use a [sequence](collections.md#editing-a-sequence) to insert, remove or
move a range of elements by position. It can hold owned values and visit
a range in order.

[Stable sorting](../lib/ordering.pel) takes a context slice, a mutable slice of
copyable values and a strict ordering function. A call such as
`stable_sort[Row, u8, fn earlier](data, rows)?` keeps ties in their input order.
Allocation failure leaves the rows untouched.
For a large input, `parallel_stable_sort[Row, u8, fn earlier](data, rows)?`
sorts the two halves [concurrently](#running-two-workers) and merges them.
It has the same signature and preserves the order of ties across the split.

For a numeric order, supply a pure function of type `fn(&[C], T) -> usize`.
For example, `stable_sort_by_key[Row, u8, fn change](data, rows, true)?`
orders rows by decreasing key. Pass `false` for increasing order. Ties stay
in their original order in either direction. The key must be valid for
every row and may be evaluated several times.

For two or more rows the key sort allocates one scratch slice of the same
length before writing to the rows. The 256 `usize` offsets use 2 KiB of local
stack space. To provide both workspaces and avoid allocating, call
`stable_sort_by_key_with[Row, u8, fn change](data, rows, true, scratch, offsets)?`.
If either slice is too short this returns status 28 and changes nothing.
Both key sorts return immediately for zero or one row.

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

The same operation works on a mutable variable or field. For example,
`let batch = take(queue.pending);` gives you the old buffer. The queue can
start collecting another batch immediately. Taking a record resets all its
fields together. Integers become zero, booleans become false, and buffers
become empty. A sealed type or enum must declare a zero state. A value
bound by `using` stays in its scope for cleanup.

Use `let` with `else` when only one enum case lets the function continue.
Here both `end` and `invalid` return zero.

```pel
enum Record { end, row(&[u8]), invalid }

fn width(record: Record) -> usize {
    let row(bytes) = record else { return 0; };
    return bytes.len();
}
```

Pel evaluates the expression once. The payload name is available from
the next statement to the end of the block. Every path through `else`
must leave, for example with `return`, `fail`, `break` or `continue`.
Keep the semicolon after the closing brace. Use an exhaustive `match`
when other cases need their own payloads. See
[ownership and borrowing](../compiler/README.md#typed-alternatives-and-local-recovery)
for the rules on moving a payload.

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

A failed call can still make progress. For example, this function copies
as much as the destination can hold. It returns the count on both paths.

```pel
fn copy_into(src: &[u8], dst: &mut [u8]) -> (usize, error) {
    for i in 0..src.len() {
        if i == dst.len() { return (i, 28); }
        dst[i] = src[i];
    }
    return (src.len(), 0);
}

fn copy_prefix(src: &[u8], dst: &mut [u8]) -> (usize, error) {
    match try copy_into(src, dst) {
        ok(n) { return (n, 0); }
        error(done, code) {
            if code == 28 { return (done, 0); }
            fail code;
        }
    }
}
```

Use `error(value, code)` on a direct call returning a number or boolean
paired with an error. The bindings follow the return order. If a checked
argument fails before the call, the value is zero or `false` and the code
comes from that argument. Use `error(code)` to ignore the value.
The built-in `read` and `write` return a count of zero on failure. A
successful short transfer reports its actual count in the `ok` arm.

For automatic result proofs of pairs, select a caller returning
`(usize, error)`. It can use `match try` to keep both values from a helper
returning `(u8, error)`, `(u16, error)` or `(u32, error)`. Passing a
`usize` that exceeds the helper's input range takes the error arm with
`(0, 34)` before the call. Selecting a narrow or boolean pair itself
with `pel define --exact-result` remains unsupported.

### Passing on a typed error

When a retry needs the original buffer, put it in the error along with the
progress count. This example uses `copy_into` from above. A successful
`fill` reports whether the input filled the destination exactly.

```pel
use result: Result;

struct Pending { copied: usize, code: usize, bytes: Buffer[u8] }

fn store(bytes: Buffer[u8], out: &mut [u8]) -> Result[usize,Pending] with alloc {
    match try copy_into(bytes, out) {
        ok(n) { return Result::ok(n); }
        error(done, code) {
            fail Pending { copied: done, code: code, bytes: move(bytes) };
        }
    }
}

fn fill(bytes: Buffer[u8], out: &mut [u8]) -> Result[bool,Pending] with alloc {
    let n = store(move(bytes), out)?;
    return Result::ok(n == out.len());
}
```

`Result::ok` takes its type arguments from the function's declared return
type. The `?` takes the value from `ok`. On `error` it immediately returns the
same payload in the caller's error variant. Use `match fill(move(bytes), out)`
with arms `ok(full)` and `error(pending)` to handle it locally. The error arm
owns the buffer and can resume from `pending.bytes[pending.copied..]`.

For a write with no success value, import `Status` with `use result: Status;`.
If `persist` returns `Status[Pending]`, write `persist(move(bytes))?;` as a
statement. Execution continues on `ok`. To report success from `persist`,
write `return Status::ok;`.

[`Result[T, E]` and `Status[E]`](../lib/result.pel) are ordinary enums.
Both return types must expose exactly two variants in either order,
`error(E)` and either `ok` or `ok(T)`. The success types can differ or be
absent. The error types must match exactly, including the identity of a
named type. Payloads can carry loans. In these functions `fail x` constructs
the error variant. Even a numeric payload of zero stays an error.

In a function returning `Result[T, usize]` or `Status[usize]`, you can also
use `?` on a call returning `(T, error)` or `error`. For example,
`let buf = allocate[u8](size)?;` returns a typed error if allocation fails.
The call and its arguments run once. A nonzero status becomes the error
payload. Use `match try` to keep a partial count or to convert the code to
another type. A [scoped resource](#arguments-and-files) follows the same
rule for opening and closing errors.

In the other direction, use `match` to translate the error yourself.
A typed error can carry zero, which a numeric status would count as success.

The [line filter](../examples/reverse_lines/main.pel) uses a vector, a borrowed
byte slice and a [separate module](../examples/reverse_lines/lines.pel).
Run these commands from the repository root.

```sh
printf 'one\ntwo\n' | pel run examples/reverse_lines
pel run examples/cat -- README.md
```

### Stable keys for owned values

Use [a pool](../lib/pool.pel) for graph nodes or jobs that need a stable
identity while the collection grows. A `Key[G]` can be copied into another
node or saved for a later request. A successful lookup lends the job in
`some(job)`. An absent or stale key gives `none`.

```pel
use pool: Key, pool, missing, insert, get, get_pair_mut, remove, contains;

struct Job[G] {
    next: Key[G],
    cost: usize,
}

fn main() -> error with alloc {
    let mut jobs = brand Build in pool[Job[Build]]()?;
    let parse = insert(jobs, Job[Build] { next: missing[Build](), cost: 5 })?;
    let check = insert(jobs, Job[Build] { next: missing[Build](), cost: 3 })?;

    let mut pair = get_pair_mut(jobs, parse, check)?;
    pair.first.next = check;
    pair.second.cost = pair.second.cost + pair.first.cost;

    let some(job) = get(jobs, parse) else { return 2; };
    let next = job.next;
    let finished = remove(jobs, next)?;
    if finished.cost != 8 || contains(jobs, check) { return 1; }
    return 0;
}
```

`brand Build` introduces a fresh local type for this pool. The type of
`jobs` is `Pool[Build, Job[Build]]`. A key from a different pool fails to
type-check. A copied key still refers to the same job. Removing it
invalidates every copy. Slot reuse advances the generation and a slot at
its last generation is permanently retired on removal. A zero-initialized
key is equivalent to `missing[Build]()`. Use `same(a, b)` to compare keys
and `contains(jobs, a)` to check whether one is live.

* `get_mut(jobs, key)` lends the element for editing. The call
  `get_pair_mut(jobs, a, b)?` returns `Pair[&mut Job[Build]]` here.
  Its two fields lend distinct jobs in argument order.
  A missing key gives status 2. Passing the same live key twice gives 22.
  Finish using both jobs before changing the pool.
* `remove(jobs, key)?` returns the stored value. `release(jobs, key)?`
  drops it. Both return status 2 for an absent key.
* `transfer(source, target, key)?` moves a live value between two pools
  of the same element type and returns a key for the target. It returns
  status 2 for a stale key. It reserves space before removing the original,
  so failed growth leaves the source value and key usable. It does not
  rewrite any keys stored inside the value.
* `length(jobs)` counts live elements. `capacity(jobs)` counts how many
  can be live without growing. `reserve(jobs, n)?` requests room for a
  total of at least `n` live elements. Failed growth preserves existing
  values, keys and usable capacity. A failed `insert` consumes the supplied
  value. Use `move` for a named owned value.
* `visit[fn observe](jobs, state)?` calls
  `observe` with mutable state, a key and a shared loan of the job for
  each live slot. Order is unspecified. The first callback error stops the
  visit. It scans every slot ever issued, including vacant ones.

The element type must support zero-initialized buffer storage. Lookup
and removal use constant-time slot operations. Insertion has amortized
constant cost. Dropping owned contents can take additional work. Pool
storage stays allocated until the pool is dropped.

The [job scheduler](../examples/schedule/README.md) stores its graph in a
pool. It keeps completed tickets across edits and rejects a completion
if its job was removed and recreated. It uses `equal(a, b)` and `less(a, b)`
from [slice](../lib/slice.pel) to compare command names and break ties.
Both functions compare elements in order. A proper prefix sorts first.
The element type must support the corresponding comparison.

### Rescheduling work by key

Use a [priority queue](../lib/priority.pel) when each job has one
priority and you need to change it without leaving an old entry behind.
The smallest `usize` comes first. Jobs with equal priorities keep their
original insertion order.

```pel
use priority: priority_queue, set_priority, discard, pop_first;

fn hash(id: usize) -> usize { return id; }
fn equal(a: usize, b: usize) -> bool { return a == b; }

fn main() -> error with alloc {
    let mut jobs = priority_queue[usize](fn hash, fn equal)?;
    set_priority(jobs, 7, 90)?;
    set_priority(jobs, 3, 60)?;
    set_priority(jobs, 1, 40)?;
    set_priority(jobs, 7, 60)?;
    discard(jobs, 1)?;
    if pop_first(jobs)? != 7 { return 1; }
    return 0;
}
```

Keys follow the [hash map rules](collections.md#keys-and-values).
`set_priority` inserts or updates a job. `discard` removes it if present.
Adding it again gives it a new place in the order. Check `length(jobs)`
before reading `first_key(jobs)?` or `first_priority(jobs)?`. Both
lookups and `pop_first` return error 2 on an empty queue.

## Running two workers

Use `parallel` for independent pieces of work. Both workers can read the
same data. To let them write to a single array, split it at a common
boundary. Each worker borrows its own part until both calls finish.

```pel
fn adjust(values: &mut [usize], amount: usize) -> error {
    for i in 0..values.len() {
        values[i] = values[i] + amount;
    }
    return 0;
}

fn main() -> error with alloc {
    let mut values = allocate[usize](100000)?;
    let mid = values.len() / 2;
    parallel(adjust(values[..mid], 1), adjust(values[mid..], 2))?;
    if values[mid - 1] != 1 || values[mid] != 2 { return 1; }
    return 0;
}
```

The caller evaluates the arguments of the first call and then the
second, from left to right. If an argument fails with `?`, neither
worker starts. Once started, both calls run even if one returns an
error. If both fail, the first call in the source supplies the error.
Use `match try parallel(...)` to inspect the status. Writes made before
an error are visible after both workers finish.

The workers can be different functions. Each returns `error` and can
accept numbers, booleans and loans, including groups formed at the
call site. A worker can allocate, resize a borrowed buffer and call
other Pel functions. Both workers can read a record that owns buffers.
Pass slices directly or in a group of loans. A stored record containing
a slice cannot be a worker argument.

[Relief](../examples/relief/README.md) uses two workers to find peaks
and basins in the same elevation grid. Each worker keeps its own
scratch space and writes its own ranking. The caller merges the two
rankings once both workers finish.

The application runtime starts the first worker on another thread and
runs the second on the calling thread. A pair without I/O can run
locally if thread creation fails.

If either worker declares `with io`, the caller also needs `with io`.
The workers can wait for each other. If thread creation fails, neither
starts and `parallel` returns the system error. Once started, each
worker must arrange for its peer to finish even on an error. Returning
an error does not cancel a blocked call in the other worker.

Use only host functions that allow concurrent calls with the resources
you pass. A loan protects Pel storage. Two file handles can still name
the same file. The program report leaves scheduling, host thread safety,
memory visibility and I/O ordering open. A sequential proof of a helper
covers only that helper under its stated entry conditions.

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

You can return the bytes in a `Result` and close the file in the same
function. If reading succeeds but closing fails, Pel releases the buffer
and returns the closing error. If reading fails, its error wins. A typed
`error(0)` also wins over a later closing error.

```pel
use file: open_file, contents;
use result: Result;

fn load(path: &[u8]) -> Result[Buffer[u8], usize] with io {
    using input = open_file(path)?;
    return Result::ok(contents(input)?);
}
```

| Module | Operations |
| --- | --- |
| [file](../lib/file.pel) | `open_file` opens for reading. `create_file` requires a new file. `append_file` creates or appends. Paths containing a zero byte are rejected. |
| [file](../lib/file.pel) | `read_file` fills up to one buffer and returns a count. `contents` reads the remaining bytes. `write_file` writes all bytes. `sync_file` requests an OS flush. |
| [file](../lib/file.pel) | `read_at` and `write_at` transfer up to 64 KiB at a byte offset and return a count. `read_exact_at` and `write_all_at` repeat until the slice is complete. `set_length` resizes a file. These operations leave the cursor unchanged. |
| [io](../lib/io.pel) | `read_all` and `write_all` operate on raw descriptors. `read_limit(fd, n)` reads at most `n` bytes and probes one more byte for EOF. Excess input gives status 27. |

Use `file_size(file)?` to get the length of a regular file without moving
the cursor. A pipe gives status 22. The length can change during a read.
`contents` uses a bounded estimate of the remaining length to reserve
space and keeps reading until EOF. It also works on streams. If a read or
allocation fails, the cursor may have advanced. The error carries no data.

For a raw descriptor, `read_all_with_hint(fd, n)?` tries an initial
allocation of `n` bytes. A zero, a hint over 64 MiB or a failed reservation
selects the ordinary growing buffer. Use `read_limit` to impose a limit.

A positional transfer checks that the whole range ends at or before
2⁶³ − 1. An unrepresentable range gives status 27. At EOF `read_at`
returns zero. A short file causes `read_exact_at` to return status 5.
Append handles reject positional writes and resizing with status 22.

To make a file available at its destination only when complete, pass a
writer to `publish_new`. The writer gets a temporary file in the destination
directory. It can stream data or write at specific offsets.

```pel
use file: File, publish_new, write_file;

fn save(out: &mut File, data: &[u8]) -> error with io {
    write_file(out, data)?;
    return 0;
}

fn main() -> error with io {
    publish_new[u8, fn save]("message", "ready\n")?;
    return 0;
}
```

After the writer succeeds, Pel syncs and closes the file, then creates the
destination with a hard link. An existing name stays intact. Use a stable,
trusted directory on a filesystem that supports hard links. The temporary
file starts with owner-only permissions. Its descriptor may be inherited
by a child process. Pel tries to remove the temporary name on both success
and error. A cleanup error can leave it behind, even after the complete file
has appeared at the destination. The directory itself is never synced.
There is no crash durability guarantee.

For a writer that needs a record, use `create_with` or `replace_with`.
Choose the writer's second parameter as the type argument. For example,
`replace_with[&Table, fn save](path, table)?;` lets `save` borrow a table
directly. Use `&mut Table` to update it. Changes to the table persist even
if publication later fails. The [snapshot writer](../examples/kv/snapshot.pel)
borrows a candidate map and installs it only after a successful rename.

To replace a snapshot from a slice, pass a slice writer to `publish_replace`.
It syncs and closes a new file in the same directory before renaming it
over the destination. Readers with the old file open can finish reading
it. Replacement can change permissions. The operation does not sync
the directory.

The [streaming reader](../examples/cat/main.pel) copies files one block
at a time. The [indexed archive](../examples/indexed_file/) uses positional
I/O to stream a single value from a larger file.
The [key-value store](../examples/store/README.md) appends updates and
deletions to a log. Try reopening it, then check the linked functions
that measure records and compare keys.
An OS error can occur after a partial read or write. Propagating the error
does not undo earlier effects.

### Reading directory names

The [directories module](../lib/directories.pel) reads one directory in
the order supplied by the host. Save this as `main.pel` and run
`pel run . -- .` to write each name followed by a zero byte.

```pel
use directories: open_directory, read_directory;
use io: write_all;
use process: argument;

fn main() -> error with io {
    let path = argument(0)?;
    using dir = open_directory(path)?;
    while true {
        let name = read_directory(dir)?;
        if name.len() == 0 { break; }
        write_all(1, name)?;
        write_all(1, "\0")?;
    }
    return 0;
}
```

[dircmp](../examples/dircmp/README.md) compares two sets of names and
reports collisions under ASCII case folding.

Each name borrows bytes from the reader's 16 KiB buffer. Finish using
it or copy it before the next read. Names exclude `.` and `..` but include
hidden files, subdirectories and symbolic links. Pel does no decoding,
sorting or recursion. Changes during a scan can affect which names appear.

An empty slice means end of directory and stays empty until you reopen.
Open and read failures use the error channel. Paths must be nonempty
and contain no zero bytes. Scope exit closes the handle even on early
return. On Linux the module requires [`getdents64`](https://man7.org/linux/man-pages/man2/getdents.2.html)
(glibc 2.30 or later).

## TCP streams and buffered I/O

A TCP read can end in the middle of a request or include the start of
the next one. Keep incomplete input until you have a full request. On a
nonblocking connection, keep unsent output as well.

The [tcp module](../lib/tcp.pel) provides blocking IPv4 sockets.
Open a listener with `using listener = listen_ipv4(0x7f000001, 0, 16)?`
for the loopback address and ask `local_port(listener)?` for the assigned
port. Use `using peer = accept_stream(listener)?` on the server or
`using peer = connect_ipv4(address, port)?` on the client. Each handle
closes on scope exit. `write_stream` sends the whole slice on success.
An error can leave a sent prefix. After `shutdown_write(peer)?` you
can still read the reply.

For two workers in one process, create a connected pair of streams.
Each endpoint can send and receive. Both stay open until the pair
leaves scope.

```pel
using pair = local_pair()?;
parallel(produce(pair.first), consume(pair.second))?;
```

Agree on who sends first, how much can be outstanding, and how to end
the exchange. If a reader stops early, `shutdown_write` only ends its
outgoing data. A sender may still be blocked. Drain the remaining bytes
or use `shutdown_stream` to stop both directions. Expect pending I/O
to finish with a short transfer, end of input or an error. The scope
still closes both handles.

Create a [bounded input buffer](../lib/bufio.pel) with
`let mut inbox = input(capacity)?`. Use
`fill[fn read_stream](inbox, peer)?` to append bytes, or
`fill[fn read_file](inbox, file)?` for a file. The buffer
allocates twice its positive capacity once, so the unread bytes stay
contiguous. Filling a full buffer returns error 28. A zero count
means the reader returned no new bytes. The remaining bytes are still
available. Consuming more than the unread length returns error 34.

### Buffered output and retries

Use [`output(n)?`](../lib/bufio.pel) to batch small writes. It allocates
`n` bytes once and requires a positive capacity. `write_buffered` can send
large slices directly when the buffer is empty. Success accepts the whole
slice. On `error(done, code)`, the first `done` bytes of this slice have
already been sent or queued. Retry only the rest with the same buffer and
sink. `pending(out)` borrows the queued bytes. Finish using this view
before writing or flushing.

For example, keep the row and byte offset across retries. If the final
flush fails, the next call goes straight to the flush. The
[named signature](../compiler/README.md#naming-a-function-signature)
`Write[T]` gives each helper the same writer interface. The reader and
writer determine the effects of `fill`, `write_buffered` and `flush`.

```pel
use bufio: Output, Write, write_buffered, flush;

struct Batch { out: Output, row: usize, offset: usize }

fn resume[T, writer: Write[T]](
    batch: &mut Batch, sink: &mut T, rows: &[Buffer[u8]]
) -> error with writer {
    while batch.row < rows.len() {
        let rest = rows[batch.row][batch.offset..];
        match try write_buffered[fn writer](batch.out, sink, rest) {
            ok(n) {
                batch.row = batch.row + 1;
                batch.offset = 0;
            }
            error(done, code) {
                batch.offset = batch.offset + done;
                return code;
            }
        }
    }
    return flush[fn writer](batch.out, sink);
}
```

Start with `let mut batch = Batch { out: output(4096)?, row: 0, offset: 0 };`.
For a file, import `File` and `write_some` from [file](../lib/file.pel) and
call `resume[File, fn write_some](batch, file, rows)`. After a recoverable
error, wait until the sink is ready and repeat the call with the same rows.
`write_some` makes one write of up to 64 KiB for a nonempty slice. Flush
before closing or calling `sync_file`. Dropping the buffer discards any
pending bytes.

A custom writer must report exactly how many bytes it accepted, even on
error. After a short success the buffer sends the suffix. A successful
zero count or a count larger than the slice gives error 5. Only earlier
valid counts advance the buffer in that case. If the writer overreported,
check what actually reached the sink before retrying.

### Serving several clients

The [key-value server](../examples/kv/main.pel) uses an event loop and
a worker for snapshot publication. Each client has its own input, reply
and position in the reply. A slow reader leaves the loop free to serve
another client.

```pel
using server = brand App in serve_ipv4(0x7f000001, 0, 16, 64)?;
let port = server_port(server)?;
let event = wait_ready(server)?;
```

The last two arguments set the listen backlog and the number of active
peers. A server can hold 1 to 4096 peers. The type `Peer[App]` ties a
handle to this server. A different server introduces a fresh brand.
Leaving the scope closes the listener and all remaining peers.

- On `event.listener`, call `accept_ready(server)?`. A new peer starts
  with read interest. Use `peer_slot(peer)` to index your own client
  state. Initialize that state on each acceptance.
- For a peer, check `event.readable` and `event.writable`. A successful
  `receive_ready(server, event.peer, out)?` fills a prefix of a nonempty
  buffer. Zero means end of input. `send_ready(server, event.peer, data)?`
  returns the count actually written.
- Readiness can change before a call. Handle `WOULD_BLOCK` with
  `match try` and wait for another event. Use
  `set_interest(server, event.peer, reading, writing)?` to choose the
  events to wait for. Setting both flags to false pauses the peer.
  With all slots occupied and paused, `wait_ready` returns error 22.
- Call `retire(server, event.peer)?` to close a connection. A retired
  handle returns error 9 on use, even when a later connection has taken
  the same slot.

Use `wait_with(server, stream)?` to watch one additional stream, even
when all peers are paused. Check `event.interrupted` first. It means
the stream has input, reached the end of input or encountered an error.
No bytes have been consumed. Otherwise handle the usual listener and
peer events. The [snapshot server](../examples/kv/README.md#concurrent-clients)
uses this to resume the event loop when another worker finishes I/O.

### Waiting until a deadline

`monotonic_ns()?` in [time](../lib/time.pel) reads the host monotonic
clock in nanoseconds. Use differences for elapsed time. The starting
point and behavior during system sleep depend on the host. A reading
is local to this system and boot.

`deadline_ms(250)?` gives an absolute deadline 250 milliseconds from
now. It returns error 75 on overflow. Pass the same deadline across
retries to keep a single time budget.

```pel
use tcp: serve_ipv4, wait_until, accept_ready, retire;
use time: deadline_ms;

fn main() -> error with io {
    using server = brand App in serve_ipv4(0x7f000001, 0, 8, 1)?;
    let stop = deadline_ms(250)?;
    let next = wait_until(server, stop)?;
    match next {
        expired { return 0; }
        event(ready) {
            let peer = accept_ready(server)?;
            return retire(server, peer);
        }
    }
}
```

`wait_until` checks the deadline before delivering a ready event.
It can wait with all peers paused. `wait_with_until(server, stream, stop)?`
also watches a stream. Check `ready.interrupted` just as for `wait_with`.
The host can wake the process late. The wait uses
`remaining_ms(now, stop)` to round a positive interval up to whole
milliseconds. That function returns zero for an elapsed interval.
[The contract](../lib/contracts/remaining_ms.peli) covers this arithmetic.
The clock and polling calls remain open.

Use `fn peer_hash[App]` and `fn peer_equal[App]` with a
`PriorityQueue[Peer[App]]` to keep one timer per connection. A new
connection in a reused slot has a distinct key. See the
[snapshot server](../examples/kv/README.md#concurrent-clients).

## What a contract permits

The implementation determines the program’s behavior. A contract can
give the compiler more ways to preserve that behavior at lower cost.

```pel
pub fn place(start: usize, count: usize, end: usize) -> usize
    requires start <= end, count <= end - start
    ensures start <= result, result + count <= end
{
    return end - count;
}
```

This function places a block at the right end of a gap.
The contract permits other positions, including `start`.
Calling `place(2, 3, 9)` still returns `6`.

A precondition becomes useful once it has been checked or established
by the caller. A postcondition can suggest a faster computation. The
compiler must justify that choice from the implementation and the facts
that hold where it runs. An optimization must preserve the exact result,
observable writes and I/O, and when and how the program fails. If search
finds nothing, the original implementation is still available.

A machine proof of the contract above establishes that the block fits.
To require the rightmost position in that proof, add
`result == end - count` to `ensures` or
[check the result of the body](#checking-the-result-of-the-body).

### Searching ordered data

The [line index](../examples/location/main.pel) finds the line that contains
a byte offset. Its helper scans for the first line start beyond the offset.

```pel
pub fn after(starts: &[usize], pos: usize) -> usize
    requires forall k in 1..starts.len(): starts[k - 1] <= starts[k]
{
    for i in 0..starts.len() {
        if starts[i] > pos { return i; }
    }
    return starts.len();
}
```

With starts `[0, 6, 6, 11]`, an offset of `6` gives `3`. Even if
the postcondition said only `result <= starts.len()`, returning `2`
would still change the program. The ordering lets the compiler discard
part of the search interval at each step.

Checking order takes a full pass. The caller validates the index once
and rejects bad data before processing requests. The compiler can
reuse that check while the starts stay unchanged. A caller that makes
no such check pays for the check at entry to the helper.

Build a second copy with `pel build examples/location --without-search -o ordinary`
to compare both implementations on the [same files](../examples/location/README.md).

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

When the compiler expands a function inside a caller, the report
shows `inlined: true`. This includes specialized searches at the call site.
Checking the exported function leaves these copies open. The
`direct_branches` count describes references to the function in the
program object. A zero can also mean that a call was eliminated.

To keep calls to a particular function while optimizing the program,
give `--keep-call NAME` to both `pel build` and `pel check`. Repeat it
for each function you want to keep. Pel requires a direct branch
to the selected entry in the object. Try the [store](../examples/store/README.md)
for a complete example. The caller still has to satisfy the preconditions.

When every call has already checked a range of immutable inputs, Pel
can give those calls a separate entry that skips the repeated check.
The public entry keeps its check. Use the exact symbol shown by
`pel define`, `pel goals` or `pel check` when you review the declaration.
The JSON field `symbol` names the machine entry and `direct_branches`
counts references to it. Editing a caller can change which symbol you
need to check.

To keep the proof, use a new directory.

```sh
work=$(mktemp -d)
pel check examples/size_diff difference --keep-call difference --out "$work/proof"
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

For this form of `pel check`, choose a pure function with a written
postcondition or use `--exact-result` to derive one from the body. The receiver must support the argument and result types.
The default claim requires a fixed stack pointer and a symbol with no
relocations. A bounds check and its trap stay in the proof. The prover
must show that the trap is unreachable under the stated conditions.
The caller and the rest of the program remain open.

### Checking an inlined calculation

You can check part of an existing executable without changing its
optimization settings. Build the size comparison tool with the defaults.
Use the declaration above and ask Pel to find copies of the calculation.

```sh
pel build examples/size_diff -o "$work/report"
pel sites "$work/expected.peli" --program "$work/report" --out "$work/sites"
cat "$work/sites/0.json"
```

`pel sites` looks for the same instructions as the named leaf function
up to its final return. It follows values across register changes.
It can follow one or two word results. Each input must be used and at least
one result must be computed in the range. If the program has no copy of
the leaf, you can supply a site file directly.
A match suggests a location. It says nothing about how execution gets
there or which source expression produced the instructions.

Review the symbol, byte range and registers. The offset starts at the
first byte of the symbol. Inputs are in declaration order. For example,
`"inputs": [4, 7]` means the two arguments are in x4 and x7 at entry.
The output register may overlap an input. For a pair, give both output
registers in declaration order, for example `"output": [0, 4]`. The program digest pins the
selection to this executable.

```sh
pel check "$work/expected.peli" --program "$work/report" --site "$work/sites/0.json" --out "$work/calculation"
pel verify "$work/calculation" "$work/expected.peli" --program "$work/report" --site "$work/sites/0.json" --python
```

Both commands check the full containing symbol against the executable.
The behavioral claim starts at the chosen offset, assuming the inputs
satisfy the declaration. It covers the result, unchanged memory and
arrival at the end of that range. It leaves reachability, the caller's
use of the result and all other instructions open. The receipt's
`Bytes` counts the containing symbol. The site's `bytes` counts the
instructions covered by the claim.

If the same calculation appears several times, review each site and
repeat `--site` in the same order on both commands. For two sites, use

```sh
pel check "$work/expected.peli" --program "$work/report" --site "$work/sites/0.json" --site "$work/sites/1.json" --out "$work/calculations"
pel verify "$work/calculations" "$work/expected.peli" --program "$work/report" --site "$work/sites/0.json" --site "$work/sites/1.json" --python
```

For a longer list, put the site objects in a JSON array and use
`--site-list FILE` on both commands. Keep the same order. Use one
declaration and one executable per list. Limit the file to 32 ranges
and 128 KiB. One entry gives you the same bundle as a single `--site`.

A symbol may contain several copies of the same instructions. If their
register mappings also agree, one entry can name them all. Replace
`"offset": 0` with, for example, `"offsets": [0, 24, 768]`. Give two to
32 aligned offsets in increasing order. The ranges must be disjoint
and contain identical bytes. Each counts toward the list limit.
One statement covers every listed copy under its own entry assumptions.

Each reader can reuse the common part of the proofs within that command.
It checks each final theorem against the selected range and executable.
All sites must pass. Each numbered folder is a complete proof that you
can verify on its own with the corresponding single `--site`. Identical
files in a bundle can share storage through hard links. Treat it as
read-only. Copy a single folder elsewhere before editing its files.

You can also provide a site for a calculation with no matching leaf.
Use a read-only declaration with `stack 0`. Specify the exact symbol
name, including any dots. Choose an aligned offset and one to 128
instructions in a symbol of at most 16 KiB. Omit the final return.

A conditional branch may target code outside the range if Pel can
prove that it always falls through under the declared inputs. For
example, a length check can branch to an error handler when fewer
than eight bytes remain. A claim that requires at least eight bytes
can cover the check and the load together. It leaves the error path
open. The caller still has to establish the length at entry.

An inlined predicate can leave its answer in the control flow.
For a single `bool` result you can specify the next instruction for
each outcome with `"output": {"false": 48, "true": 64}`. Both offsets
count bytes from the start of the symbol. One exit must be at the end
of the range. The other can fall inside the range when the compiler
splits a test across several blocks. Both must name instructions in the
symbol. The proof determines which exit is reached first, before the
instruction there executes, and establishes that memory is unchanged.

For a function named `valid` in `main.pel`, try
`pel check . main.valid --expressions`. Pel can locate short sequences
of comparisons and their input registers in the default build.
It can also follow a chain of tests on one unsigned word when the
compiler reorders the cases or combines adjacent values into a range.
Review the equation and locations. The proof assumes the specified
inputs at entry to the range. The rest of the function remains open.

When an inlined call fixes some inputs, the record itself may disappear.
Suppose `valid(row)` tests `row.begin < row.end && row.end <= row.capacity`
and one caller always supplies 0 and 3 for the outer bounds. To check
that case, name the fixed fields in the declaration.

```sh
pel build . -o app
pel define . main.valid --specialize row.begin=0 --specialize row.capacity=3 > small.peli
pel check . main.valid --expressions --specialize row.begin=0 --specialize row.capacity=3 --program app --out slice
pel sites small.peli --expressions --program app --out choices
```

The equation still describes all three fields. Its application in
`small.peli` supplies two constants and a scalar input for `row.end`.
Review those values and the selected input register. If the first range
matches your intended decision, verify it independently.

```sh
pel verify slice small.peli --program app --site choices/0.json --python
```

Use `--specialize` with pure, loop-free predicates on unsigned integers
or their record fields. Use decimal values in the field's range. Leave
at least one input free. Pel declines predicates with written clauses.
Specialization affects only the proposed statement. The default proof
assumes entry at the selected instructions. With `--from-entry`, Pel
tries to establish the remaining scalar inputs from the containing
function's entry. Both forms leave the caller's choice of constants open.

To keep an enclosing call in a separate build, pass `--keep-call main.emit`
to both `build` and `check` if the caller is `emit` in `main.pel`.
The caller may perform I/O. Retaining it lets you inspect a decision
inside it even when Pel cannot derive a result for the caller itself.

To start at the entry to the containing function, use
`pel check . main.valid --expressions --from-entry --out proof`.
For a single decision, Pel can trace register moves, stack saves and
a guard that compares an argument to a constant. Review the proposed
declaration and the `entry` field in `proof/site.json`.

```json
{"inputs": [2], "frame": 16, "equals": {"x1": 3}}
```

Here the predicate takes its argument from x2 at function entry. The
claim requires x1 to equal 3 and a writable, aligned 16-byte stack
frame below the incoming stack pointer, separate from the input data.
Setup may write to that frame. The proof follows the machine code
through setup to the first decision exit. It leaves calls into the
function and execution after the decision open.

A guard can also run before any stack allocation. In that case the
mapping specifies `"frame": 0`. Only register moves may precede the
guard. The proof covers no subsequent stack allocation.

A recipient can use `pel sites valid.peli --expressions --from-entry
--program app --out choices` to inspect possible mappings. Supply the
chosen mapping explicitly when checking the received proof.

```sh
pel verify proof valid.peli --program app --site choices/0.json --from-entry --python
```

The verifier requires the caller inputs and frame in the chosen site.
A local range proof cannot satisfy this request.

The compiler can inline a predicate applied to a byte from a slice.
When the containing function starts with a length check and a byte read,
`--from-entry` can recover a mapping like this one.

```json
{
  "inputs": [{"read": "u8", "base": 0, "length": 1, "index": 2}],
  "frame": 16, "check": 12, "outside": 20
}
```

The slice starts at the address in x0, has length x1 and is indexed by x2.
The comparison is 12 bytes from function entry. When x2 is below x1 the
claim requires readable bytes separate from the stack frame and the
predicate's input conditions. It connects the byte at x0 + x2 in the
original memory to the predicate and its first exit. When x2 is a word
at least as large as x1, control reaches byte 20 without requiring access
to the slice. Both paths require the specified stack space. The proof
ends at the selected destination. It leaves the later return value,
writes and calls open.

The `read` field can also select an unsigned little-endian `u16`,
`u32` or `u64` element for a word-sized predicate. The index and
length count elements. For example, a `u32` read with these registers
takes four bytes at `x0 + 4 * x2`. On a hit the whole `4 * x1` byte
span must be readable, fit below the word limit and stay separate
from the writable stack frame. On a miss no array access is needed.
The producer recognizes the indexed load. The recipient checks that
the linked instructions satisfy the claim for the selected width.

An instruction range takes up to twelve input words in x0 through
x15 or x19 through x28. These registers describe the machine state at
entry to the range. Ordinary function calls keep their calling convention.
A fixed array reference such as `&[u64; 6]` takes one address slot.
A slice takes two slots, its address and its length. If the computation
doesn't read the length, you can write `null` in the length slot.
The claim then holds for every length that satisfies the declaration.
For two slices, the lengths can vary independently. A null slot doesn't
establish a bound or remove the requirement for readable memory.

Results normally use x0 through x15. An interior computation may also
overwrite registers that the function will restore before it returns.
List those registers from x19 through x28 once each in increasing order
in `clobbers`. For instance, `"clobbers": [19, 27, 28]` permits a result
in x19 and temporary values in x27 and x28. Other registers in that
group must keep their entry values. Review this list even when the
calculation returns the right answer.

### Finding code from a result

If the compiler inlined a helper, you can check a calculation without
rebuilding with different optimization settings. For a local function
`batches` in `frames.pel`, run `pel check . frames.batches --expressions`.
To require the exact file you intend to run, add `--program ./app`.

Pel derives a declaration from the body. The result equation guides the
search. Each proposed range must satisfy the entire declaration, including
the arithmetic bounds. Read the reported offsets and input registers.
The claim assumes execution arrives there with those inputs. It leaves
the enclosing function, the origin of the instructions and other copies
open. For a check of a complete symbol, use `--exact-result` and keep
the call in both builds if necessary.

With `--json`, a successful report has a `site` or a list of `sites`.
To replay a saved proof, use your own declaration and the same mappings
with `--site` or `--site-list` as [above](#checking-an-inlined-calculation).

The [record counter](../examples/records/README.md) scans for newlines in
blocks of 64 bytes. Bit `i` of the result is set exactly when byte `i`
is a newline. The [declaration](../examples/records/marks.peli) describes
this calculation one byte at a time. The executable compares 16 bytes
at once and packs the results into a word.

`pel sites` can find these instructions inside a larger function.
Review the proposed range and the registers it uses before checking it.

```sh
work=$(mktemp -d)
pel build examples/records -o "$work/records"
pel sites examples/records/marks.peli --expressions --program "$work/records" --out "$work/scan"
cat "$work/scan/0.json"
pel check examples/records/marks.peli --program "$work/records" --site "$work/scan/0.json" --out "$work/packed"
pel verify "$work/packed" examples/records/marks.peli --program "$work/records" --site "$work/scan/0.json" --python
```

At entry the slice must have at least 64 readable bytes. A second
register holds `0x8040201008040201`. Its bytes give the weight of
each position within a group of eight, from 1 to 128. The proof
assumes these inputs. It covers all masks, including zero.

For a nonzero mask, the number of trailing zeros gives the first
newline position. The [next step](../examples/records/pop.peli)
returns the offset just past it and clears the lowest set bit.

```sh
pel sites examples/records/pop.peli --expressions --program "$work/records" --out "$work/masks"
cat "$work/masks/0.json"
pel check examples/records/pop.peli --program "$work/records" --site "$work/masks/0.json" --out "$work/step"
pel verify "$work/step" examples/records/pop.peli --program "$work/records" --site "$work/masks/0.json" --python
```

The second proof assumes a nonzero mask and enough room to advance
by 64 without overflow. Each proof starts at its own entry point.
The control flow between the two ranges remains open.

For scalar calculations, `--expressions` searches up to twelve instructions
with up to three inputs and two results. Write a direct equality for each
result. Use `u32` throughout or use 64-bit words. For example,
`result == n - (n % 16)` can match a shift, a move of the constant 16,
a multiply-subtract and a final subtraction. Pel lists writes to x19
through x28 in `clobbers`, including temporary values.

An equation like `result == a - b` can describe several instructions in
one program. Use `--within SYMBOL` to search one function and `--out DIR`
to review the individual mappings. A proof assumes the declared inputs
in the proposed registers. It leaves open what those registers hold when
the program reaches that instruction.

### Recognizing a command

The [mail indexer](../examples/mailidx/main.pel) compares a byte slice
with a list of names and returns the number of the first match. The
function treats `mail`, `MAIL` and `MaIL` alike. It returns zero for an
unknown name. Pel can turn the comparisons into a single read of the
command and a lookup in a read-only table.

[The declaration](../examples/mailidx/classify.peli) gives the answers
in source order. It uses `data[pos: le u32] & 0xdfdfdfdf` to describe
the four bytes being classified. It says nothing about the slot count,
the index calculation or the location of the table. You can keep the
same declaration when the compiler changes any of them.

Follow the [example](../examples/mailidx/README.md) to find the range
with `pel sites --expressions`. Review the input registers, the output
and any extra clobbers. A `lookup` entry names the table and gives its
size in bytes. Check one such range at a time. The current producer
handles a 32-bit key, or a one-, two- or four-byte read with an optional
mask, and eight-byte entries containing a key and a result.

The proof starts at the selected instructions. For the four-byte case
you must have four readable bytes at the given position. The proof
checks the address calculation and the answer for every possible key,
including a miss that maps to an occupied slot. It leaves the caller's
choice of command length open.

### Checking a classifier from entry to return

The [WAV indexer](../examples/waveidx/README.md) classifies chunk IDs.
All the names in its list have four bytes. A caller can pass a slice of
any length. The function returns zero if the length differs or the name
is absent.

```sh
pel define examples/waveidx roles.role --keep-call roles.role --exact-result
```

The declaration describes both length cases and keeps the first matching
result, even for repeated keys. Review it before accepting the claim.
Use `pel check` with `--symbol roles.role --exact-result` to prove the
proposal or with `--symbol roles.role --contract FILE.peli` to check your
own declaration. Supply the same build options and `--program FILE` to
require an exact match with an existing executable. Without `--program`,
Pel checks a fresh build. With `--out DIR`, it saves that executable and
the proof together.

The current proof producer recognizes a length guard followed by a
single table lookup on one, two or four bytes, with an optional mask.
The function takes one read-only byte slice, returns a `usize` and uses
no stack. The result for other lengths must fit in 16 bits. Pel can
propose declarations for additional cases, including eight-byte names.
A proposal can succeed even when the machine code has no supported
proof. The program still builds.

### Counting bytes in a vector loop

The [line indexer](../examples/location/main.pel) counts one line plus
one for each newline. The compiler can process 64 bytes per iteration.
The [declaration](../examples/location/reference/count.peli) describes
the same count one byte at a time.

```sh
work=$(mktemp -d)
pel build examples/location -o "$work/locate"
claim=examples/location/reference/count.peli
pel sites "$claim" --expressions --program "$work/locate" --out "$work/ranges"
cat "$work/ranges/0.json"
pel check "$claim" --program "$work/locate" --site "$work/ranges/0.json" --out "$work/count"
pel verify "$work/count" "$claim" --program "$work/locate" --site "$work/ranges/0.json" --python
```

The selected instructions initialize both results and repeat until the
cursor reaches or passes `stop`. The cursor ends at the smallest multiple
of 64 at least as large as `stop`. The first result counts the lines in
that prefix. If `stop` is zero, the loop reads nothing and returns
`(1, 0)`. Otherwise the declaration requires room for up to 63 extra
bytes. The caller's choice of `stop`, the remaining bytes, allocation
and writes to the index are outside the proof.

A single group of vector operations can also have its own declaration.
Use a recursive prefix count and a fixed length of 16 to 240 bytes in
multiples of 16. At an interior site a `u8` input requires the entire
input register to hold a value from 0 to 255.

### Checking a step in a batch

A lookup can compare several keys in parallel. The [two-index
declaration](../examples/location/advance.peli) describes one such step.
Each index advances by a stride when the selected value is at most the
query. Otherwise it stays put. Both comparisons use the same slice and
stride. The declaration bounds each read and addition.

```sh
work=$(mktemp -d)
pel build examples/location -o "$work/locate"
pel sites examples/location/advance.peli --expressions --program "$work/locate" --within pel_local_resolve --site-list "$work/pairs.json"
cat "$work/pairs.json"
```

For this form, use one read-only slice and two complementary conditions
for each result. The search can give two mappings for the same instructions
when the two results play interchangeable roles. `--site-list` writes
the first mapping for each distinct range to a new file. It groups
identical copies with the same mapping under `offsets`. Review each
range and its registers. You can edit the list or remove entries.
Use `--out DIR` to see all alternatives in separate files. With
`--site-list` and `--json`, the `selected` array gives the zero-based
indices in `proposals` before grouping.

```sh
pel check examples/location/advance.peli --program "$work/locate" --site-list "$work/pairs.json" --out "$work/updates"
pel verify "$work/updates" examples/location/advance.peli --program "$work/locate" --site-list "$work/pairs.json" --python
```

Each proof assumes the declared inputs at the start of its range. Whether
one update leaves a suitable slice and stride for the next remains open.
A search can miss valid code or suggest a range that fails the check.

### Checking two dependent reads

The second comparison in a lookup can use the index chosen by the first.
The [two-step declaration](../examples/location/refine.peli) describes
both decisions together. For each query, the first comparison chooses
either the original index or that index plus `d`. The second reads the
other slice at the chosen index and can add `e`. The four cases for
each result cover all outcomes, including equality.

```sh
work=$(mktemp -d)
pel build examples/location -o "$work/locate"
pel sites examples/location/refine.peli --expressions --program "$work/locate" --within pel_local_resolve --site-list "$work/reads.json"
cat "$work/reads.json"
```

Check the two bases, the two strides and the result registers in each
mapping. The final result may use different registers from the inputs.

```sh
pel check examples/location/refine.peli --program "$work/locate" --site-list "$work/reads.json" --out "$work/pairs"
pel verify "$work/pairs" examples/location/refine.peli --program "$work/locate" --site-list "$work/reads.json" --python
```

Each claim starts before the first read and ends after the second
comparison for both queries. It includes the intermediate index and
the safety of the second read. It assumes the declared bounds at entry.
It leaves the surrounding loop, construction of the views and the store
that follows open.

For these searches write the tests in execution order, joined by `&&`.
Give both outcomes of each test. Pel searches for up to two indexed
comparisons per result and up to twelve instructions per round.

### Starting from a reference function

You can describe the computation in ordinary Pel. The
[reference function](../examples/location/reference/steps.pel) updates two
indices with four comparisons. It needs no annotations.

```sh
work=$(mktemp -d)
pel define examples/location/reference/steps.pel --equations > "$work/expected.peli"
cat "$work/expected.peli"
```

Review the input bounds and result equations. In this example the
second read uses `a + d` only when `left[a] <= x`. On the other path it
needs just `a` to be in bounds. The [handwritten declaration](../examples/location/refine.peli)
asks for enough space on both paths. The two declarations describe
different input domains.

```sh
pel build examples/location -o "$work/locate"
pel sites "$work/expected.peli" --expressions --program "$work/locate" --within pel_local_resolve --site-list "$work/sites.json"
cat "$work/sites.json"
```

Check the selected offsets and registers. Once you accept both the
declaration and the list, use them together.

```sh
pel check "$work/expected.peli" --program "$work/locate" --site-list "$work/sites.json" --out "$work/proof"
pel verify "$work/proof" "$work/expected.peli" --program "$work/locate" --site-list "$work/sites.json" --python
```

`--equations` works on a standalone, read-only calculation with one or
two scalar results. It follows a bounded number of paths, keeps written
preconditions and postconditions, and proposes bounds for operations
such as indexing and checked arithmetic. The proposed `stack 0` is a
requirement on the instructions you want to check. A declaration can
be useful even when the search finds no match.

The proof binds the selected machine instructions to the declaration.
You still need to check that the declaration expresses the behavior
you intended. A change to the declaration requires a new proof.

### Checking an inlined loop

To check a complete helper after inlining, keep a separate entry in a
new build. For example, if `stop` in `scan.pel` finds the first matching
byte, use its defining module name in both commands.

```sh
pel build . --keep-call scan.stop -o app
pel check . scan.stop --exact-result --keep-call scan.stop
```

A proof for that entry covers the retained function. Copies in the
original executable remain open. To inspect that executable, use
`pel sites`. The project form accepts a public name or `module.name`
and proposes a guide for a scan from index zero to the first value that
meets a threshold in an ordered slice. For other loops, supply a reviewed
declaration with `--loops`. An expression search can find a calculation
inside a loop without establishing how the loop iterates.

The [location resolver](../examples/location) scans an ordered slice
for the first line start greater than a byte offset. The compiler can
replace the scan with binary search. Ask Pel for a proposed declaration,
an instruction range and a guide for proving the loop.

```sh
work=$(mktemp -d)
pel build examples/location -o "$work/locate"
pel sites examples/location after --program "$work/locate" --out "$work/search"
cat "$work/search/guide.peli" "$work/search/0.json"
```

Choose the declaration you expect. This one allows duplicate line starts.
Every start before the result must be at most the requested offset.
If none is greater, the result must equal the slice length.

```sh
cat > "$work/after.peli" <<'EOF'
fn after(starts: &[u64], pos: usize) -> usize
    stack 0
    requires forall k in 1..starts.len(): starts[k - 1] <= starts[k]
    ensures result <= starts.len(),
        result < starts.len() ==> starts[result] > pos,
        forall j in 0..result: starts[j] <= pos;
EOF
pel check "$work/after.peli" --program "$work/locate" --site "$work/search/0.json" --guide "$work/search/guide.pel" --out "$work/loop"
pel verify "$work/loop" "$work/after.peli" --program "$work/locate" --site "$work/search/0.json" --python
```

Only the prover uses the guide. The receiver checks the original declaration
on the selected instructions, including initialization, all iterations and
exit. The claim assumes a readable ordered slice at entry. Validation of
the index and the caller's use of the answer remain open.

With your own declaration, use `pel sites FILE.peli --loops --program PATH`
to look for loops without generating a guide. By default the search
skips the function with the declaration's name. Use `--within SYMBOL`
to inspect a particular function, including that one.

A loop that starts at index one may follow a separate comparison of the
first element. For these ranges the project command writes `tail.peli`
and `tail.pel`. The extra precondition requires a nonempty slice and a
first element the scan would skip. Review it before using these files
in place of `guide.peli` and `guide.pel`. The JSON field
`after_probe.indices` lists the affected proposals. If any are present,
use `--out DIR` and review the two declarations separately. A proof of
the loop leaves the first comparison and the path into the loop open.

Branches may target an instruction inside the range or its end. Discovery and proof support a
subset of loops. A missing match leaves the claim open.

### Following a loop result

The [line index example](../examples/location/README.md#follow-the-search-result)
checks where the answer goes in the same optimized executable. Add
`--handoff` to `pel sites` when proposing a guide or searching with
`--loops`. Use the resulting site file with `pel check` and `pel verify`.

Read the offsets in bytes from the start of the containing symbol.
At `offset + bytes`, the loop exits by branching back to
`handoff.offset`. The move there copies the result from the register
in `output` to `handoff.register`. If the move is the last selected
instruction, execution resumes four bytes later with memory unchanged.

If the proposal also includes `handoff.stack`, the proof takes one more
step. A store writes the same result to eight bytes at the stack pointer
plus that byte offset. All other bytes are unchanged. This requires
a 16-byte aligned stack pointer and a writable slot separate from the
input slices. The loop's own `stack 0` declaration still applies up to
the branch. The caller must provide the slot.

Select one loop with explicit input registers and one result. Discovery
can miss other ways to use the result. A proposal alone proves nothing.
The [replay guide](replay.md#check-an-inlined-loop) explains how to check
the selected path separately.

### Checking a caller and its helper

[The ELF reader](../examples/phnum) uses one function to choose a byte
offset and another to read the field there. The linked caller contains a
direct call. Its object file still has a relocation at that instruction.

```sh
pel build examples/phnum -o phnum
pel define examples/phnum phnum --through count_offset
pel check examples/phnum phnum --through count_offset --out call-proof
```

`--through` selects the caller and a helper in the executable. Pel
takes the result from the caller's body and the stack bound from its
linked frame. You can read the proposal with `pel define` or inspect
pending obligations with `pel goals`. Pass `--contract FILE.peli` to
`pel check` to select your own declaration.

For a loop-free predicate, a helper can return different unsigned
values on different branches. Pel follows each return into the rest of
the caller and keeps the guards on short-circuit expressions. Review
the resulting cases before using the proposal as a specification.

A predicate can read an immutable slice of unsigned integers. Pel
keeps the slice in the proposed specification. It must be able to
establish each read's bounds on the path that executes it. Checking
the length after indexing is too late. A proposal can succeed even
when the producer cannot finish a proof for the linked instructions.

For local functions, pass both source names, such as `main.storage
--through main.blocks`. If either body disappears during optimization,
pass `--keep-call main.storage --keep-call main.blocks` on build,
inspection and check. For replay, use your reviewed declaration, the
chosen executable and the helper's **linked** name from the check
report, such as `--through pel_local_blocks`.

The proof covers entry at the caller. The helper can come before or after
it. For adjacent symbols the producer handles straight-line and branching
functions with a single direct call in the interval, up to 128 instructions
in all. On each path it can follow a read from the input slice when the
byte offset is known. This includes 16-, 32- and 64-bit fields in either
byte order. For example, a helper can inspect a file signature and tell
the caller how to interpret the next four bytes.

A guard can return before allocating a frame. For a record predicate
with a conditional call, the proof follows both exits. It can read a
fixed field before the call and another after restoring the stack.
Those reads require the record to be separate from the frame. Once
the caller releases the frame, it can no longer rely on its contents.
The producer can follow a pair of 64-bit field reads. It checks a
helper’s bounds on the paths that reach the call. For unsigned
subtraction it needs an ordering that prevents underflow. For division
it needs a positive divisor. A reachable trap leaves the claim open.

A word caller can also check that an argument fits a narrower unsigned
integer before the call. For the helper's low-bit extraction the prover
must show that the input fits on the path reaching that instruction.
The proof starts at the caller. It gives no guarantee for independent
calls to the helper with arbitrary register contents.

For a single word or boolean result the producer can follow a call
across other functions in the executable. It handles one fixed stack
frame and a helper without stack changes. A caller can return early
after checking the length of a slice. On paths that read a field,
the length test must establish that the field lies within the slice.
The whole declared slice must be readable and separate from the stack
frame even when the length check fails. The proof covers the saves
and restores on each path. A missed proof
leaves the code runnable. Other entries and copies remain open.

See [independent replay](replay.md#check-a-linked-interval) for the machine
assumptions and how to choose the statement without the author's files.

### Passing a shorter slice to a second function

The [digits program](../examples/digits/README.md) selects bytes from
a mutable slice, then converts the selected prefix to ASCII. The second
function requires that every byte in its input be at most 9. The first
function establishes this bound. Pel can combine the loops when every
selected value admits the update and no observable operation needs the
intermediate contents.

Use `pel check SOURCE --program FILE --chain FIRST SECOND --from-entry
--contract RESULT.peli --out DIR`. Give the directory containing
`main.pel` or the entry file and use public names or `module.name`.
Repeat the build's `--without-search`, `--keep-call`, `--host` and
`--link` settings. If several callers match, choose a linked caller
with `--chain CALLER FIRST SECOND`.

The contract describes the entire buffer transformation and the result
length. Its name need not occur in the executable. Use `--exact-result`
in place of `--contract RESULT.peli` to derive a proposal from the source.
Check the selection, ordering, values, length and untouched suffix in
`DIR/contract.peli`. A proposal needs your review even after a successful
proof.

- With one combined loop, Pel checks the generated function against
  the combined contract. The build's obligations list the original
  functions and generated symbol under the caller's `compositions`.
  Each entry starts open.
- With separate calls, Pel checks both functions, the length guard
  and the transfer of the shorter slice. Use `--keep-call FIRST` in
  both commands to keep this path.
- To check an ordinary single call, use `--chain HELPER --from-entry`
  with a helper taking one mutable byte slice and returning `usize`.
  Use `--entry CALLER` to disambiguate the linked caller.

A recipient chooses the declaration, executable and linked symbols.
Run `pel verify DIR RESULT.peli --program FILE --from-entry --chain
CALLER HELPER --python` for one call, or substitute
`--chain CALLER FIRST SECOND` for two. Give callees in call order,
regardless of their placement. To reuse existing proofs, run
`pel check RESULT.peli --program FILE --from-entry --chain CALLER HELPER
--from-proofs PROOF --out DIR`, supplying one directory per callee in
the same order. Each must contain its declaration and match the linked
function.

With `--from-entry`, provide the slice in x0 and x1, protect the
selected code regions from writes and provide the reported writable
space below SP. The stack must be 16-byte aligned and the frame separate
from the slice. Setup may save registers inside this frame. It preserves
the slice and establishes the call arguments. The producer supports a
single immediate stack allocation, paired register saves, moves and
frame address calculations. The declaration's `stack 0` applies to
the callees after setup.

For two calls only, omit `--from-entry` on both commands to start at the
first call. This assumes saved copies of the base and length in the
reported registers. Both forms stop when the final selected call returns.
Reaching the checked path, restoring the caller's stack and the
program's I/O remain open.

### Checking a local function

A public function takes its usual name. For a local function use
`module.name`, even inside a seal. This keeps the implementation private.
For example, the [merge sort](../lib/ordering.pel) used by the size
report computes the end of each run in a private helper.

```sh
pel check examples/size_diff ordering.run_end --exact-result --keep-call ordering.run_end
```

The helper requires `start <= length`. Its result is the smaller of
`length` and the mathematical sum of `start` and `width`. The proof
covers arithmetic on the selected path. The caller still owes the bound.

Choose a helper the program calls. The entry function `main` is outside
this interface. The supported inputs and results depend on the claim.
For [generic helpers](#checking-a-generic-function), include the type
arguments. If the helper was inlined, rebuild and check with
`--keep-call` to retain it.
This can change performance. The source name and the local machine
symbol can differ. Use the reported `symbol` in the recipient declaration.

### Inspecting a claim before checking it

Pass the project directory or its `main.pel` and a function name.
Use the project entry even when another module defines the function.
Pel resolves imports and generates the same declaration as `pel check`.
Inspection builds a temporary program object. Only `--through` needs
linking. Inspection skips proof search.

```sh
pel define examples/size_diff difference
pel define examples/records delimiter --exact-result
pel goals examples/records delimiter --exact-result
```

`pel define` writes the proposed `.peli` declaration to standard output.
The reminder that no proof was checked goes to standard error. By default
the declaration uses the written postconditions. Use `--exact-result` to
include the result derived from the body or to inspect a function without
written postconditions.

`pel goals` lists caller assumptions, pending postconditions and the
machine and linkage obligations. It exits with status 1 while they are
open. Use `--watch` to refresh the report after edits to the project
or its imports. Both inspection commands support `--json`,
`--keep-call` and `--without-search`. The JSON includes the input hashes, the proposed
declaration and `verified: false`. A relocation in the function can block
the object check even when the declaration is available. Pel reports
this separately. An unavailable proposal exits with status 2. To attempt
the proof, run the suggested `pel check` command.

A standalone `.pel` file without `fn main()` retains the standalone
definition and advisory goal search. An adjacent project does not change
which source those commands inspect.

### Checking the result of the body

A weaker contract can be useful to callers. To also check which value
the body returns, pass `--exact-result`.

```sh
pel check examples/tail_bytes contiguous --exact-result
```

Pel follows the branches in the original function and adds a result
equation for each return. It keeps the written contract and adds the
conditions needed to evaluate the arithmetic, even for an unused value.
You can omit `ensures`. For `place` above, the new declaration requires
`result == end - count` as well as the bounds on the block.

A Boolean test can also take a record. For example, a scheduling
program might decide whether an interval fits in a day.

```pel
struct Limit { lo: usize, hi: usize, bound: usize }

fn valid(l: Limit) -> bool {
    return l.lo < l.hi && l.hi <= l.bound;
}
```

If `main.pel` calls this function, run
`pel define . main.valid --keep-call main.valid --exact-result`. Check
the field order in the output. This three-word record travels by
address, so the declaration takes `l: &[u64; 3]` and tests
`l[0] < l[1] && l[1] <= l[2]`. For records passed by address with mixed
widths, the declaration gives byte offsets and the order of the bytes in
each field.

Smaller records can travel as separate arguments. For a private function,
each narrow unsigned argument passed in a register appears as a `usize`
with a bound. For example, if a record `h` has a field `tag: u8`, the
declaration gives `h_tag: usize` with `requires h_tag <= 255`. The same
rule applies to a separate `u8` parameter. The upper bits must already be
zero at the call. A public entry takes the low bits itself and keeps the
narrow parameter type in its declaration.

Use `pel check` with the same arguments to check the function. The
caller still has to meet the register bounds and supply readable memory
for records passed by address. Pel can infer these tests over unsigned
integer fields, including nested records. This Boolean projection needs
read-only records with a visible layout.

A pure function can also return an unsealed record of unsigned numbers.
For example, `fn locate(n: usize) -> Cell` might return
`Cell { row: n >> 6, col: n & 63 }`. On a call that returns the two
words in separate memory slots, `--exact-result` names both slots.

```pel
fn pel_local_locate(n: usize, output_row: &mut [u64; 1], output_col: &mut [u64; 1]) -> usize
    stack 0
    ensures result == 0,
        output_row[0] == n >> 6,
        output_col[0] == n & 63;
```

Here `result` is the machine return register. The record fields are in
the caller's writable storage. For a larger record the caller passes a
single address. Pel gives the position of each field, including nested
fields, and requires padding bytes to keep their old values. The caller
must supply disjoint destinations of the declared sizes. This projection
handles straight-line and branching computations with up to eight
argument words including output addresses.

For a private function that updates an unsigned scalar or an unsealed
record, the declaration can describe the final contents of the borrowed
storage on each return path. An `&mut usize` travels as the address of
one word. A shared scalar travels as its value. The caller must provide
the declared storage and keep writable regions disjoint from other
arguments.

The record counter updates four fields. Inspect its declaration before
checking the executable.

```sh
work=$(mktemp -d)
pel build examples/records --keep-call main.record --objects "$work/obj" -o "$work/records"
pel define examples/records main.record --keep-call main.record --exact-result > "$work/update.peli"
cat "$work/update.peli"
pel check examples/records main.record --keep-call main.record --exact-result --out "$work/update"
pel verify "$work/update" "$work/update.peli" --program "$work/records" --object "$work/obj/pel.program.o" --python
```

Here `old(stats[0])` is the count on entry and `stats[0]` is the count
on return. If the total count overflows, the function returns error 75
and all four fields keep their old values. If the count of long records
overflows, the total has already increased. The declaration describes
that partial update too.

Pel can follow branches and calls through unsigned fields, scalar
parameters and read-only input slices. The written preconditions apply
at entry. Written postconditions still apply alongside the inferred
equations. Loops over mutable records, resizing storage and changes
behind an opaque type remain outside this inference.

A declaration can be available even after inlining. Check the object
report from `pel define` for a missing symbol. To preserve a call,
use `--keep-call` on both the build and the check. A proof for that
entry does not cover copies in other builds.

For a first-match loop, the declaration must say both what the result
points to and which elements the loop passed over. Try the two file tools
from the repository root.

```sh
pel check examples/location after --exact-result
pel check examples/location after --exact-result --keep-call after
pel check examples/records delimiter --exact-result
```

The first command checks the exported `after`. The second checks
`pel_body_after`, the entry called after the index was validated.
Both declarations require ordered starts. If the result is in bounds,
the start at that position exceeds `pos`. Every earlier start is at most
`pos`. The caller and the handling of unsorted inputs remain open.

The [record reader](../examples/records/main.pel) begins each search at
an offset. Its proof excludes a newline only from that offset up to the
result. If the offset is already past the end, the result is the length
of the block.

### Checking a generic function

The [file index](../examples/indexed_file/main.pel) and
[the scheduler](../examples/schedule/main.pel) use the same
[generic comparison](../lib/slice.pel). To select one compiled instance,
use its defining module and its concrete type arguments, even if the
caller imported it under a different name. Quote the brackets in a shell.

```sh
work=$(mktemp -d)
name='slice.equal[u8]'
pel define examples/indexed_file "$name" --exact-result --keep-call "$name"
pel check examples/indexed_file "$name" --exact-result --keep-call "$name" --out "$work/proof"
```

Unequal lengths give `false`. Otherwise `agrees(a, b, n)` requires the
first `n` bytes to match. The empty prefix always matches. The compiler
can compare 64 bytes at once and finish the scan one byte at a time.
The proof tracks the prefix across both loops. You do not need to add a
loop invariant to the program.

Read [the expected declaration](../lib/contracts/slice_equal_u8.peli).
Check the index proof against a separate build of the scheduler.
If you copied the examples out of an installation, keep `kit` set to
the installation directory. In a checkout the command looks for
the declaration in the current directory when `kit` is unset.

```sh
pel build examples/schedule --keep-call "$name" --objects "$work/objects" -o "$work/schedule"
pel verify "$work/proof" "${kit:-.}/lib/contracts/slice_equal_u8.peli" \
    --object "$work/objects/pel.program.o" --program "$work/schedule" --python
```

The function can move. Each reader checks the selected instructions
against the declaration and locates them in the new executable.
A different implementation needs its own proof. The claim covers the
retained function. Inlined copies, callers and both programs remain open.

Supply every type argument in order, as in `tools.shorter[u8,usize]`.
The selector accepts integer and boolean arguments and reports `u64`
as `usize`. It selects only instances the program uses. A type list
does not select functions with compile-time operation arguments.
The usual restrictions on the machine interface and automatic proof
still apply.

With `use slice: position;`, `position(data, needle)` returns the index of
the first match, or the slice length if no element matches. Both
arguments must agree on the element type. If you have a word and have
checked it fits in a byte, write `position[u8](data, needle)` to choose
the byte instance explicitly. The declaration for `slice.position[u8]` takes a word for `needle`
and requires it to be at most 255. The word instance has no such
bound. The caller must meet the selected declaration's preconditions.

### Comparing and counting bytes

The comparison may use `==`, `!=`, `<`, `<=`, `>` or `>=`. It must
hold at every position. This is a pointwise test. A loop that rejects
`a[i] == b[i]` succeeds only if every pair differs. You can mask either
byte with `&`, `|` or `^` and a byte constant. The
[KV command reader](../examples/kv/README.md#check-the-command-reader)
sets one bit on each command byte before comparing it with a name.

For a count, the result depends on every matching byte. The
[stream counter](../examples/count/README.md) uses a plain `for` loop to
count a chosen byte in each block. It needs no handwritten contract.

```sh
pel define examples/count occurrences --exact-result
pel check examples/count occurrences --exact-result
```

The proposal defines a recursive count on prefixes. The default build
can process multiple vectors at once and finish with scalar reads.
The proof accounts for the complete function, including empty input.
Both builds use the same proposed rule. Check the rule before relying
on it. The program's I/O and the sum across blocks remain open.

To count several byte values, combine comparisons of the current byte
with integer literals. This example counts ASCII whitespace. Save it
as `main.pel` in a new directory.

```pel
pub fn whitespace(data: &[u8]) -> usize {
    let mut n = 0;
    for i in 0..data.len() {
        let b = data[i];
        if (9 <= b && b < 14) || b == 32 { n = n + 1; }
    }
    return n;
}

fn main() -> error {
    if whitespace("a b\tc\n") != 3 { return 1; }
    return 0;
}
```

Use a read-only byte slice, visit every index from zero and add one
with checked arithmetic. You can combine tests with `&&`, `||` and `!`.
Each matching byte counts once, even when two tests overlap.

```sh
work=$(mktemp -d)
pel define . whitespace --exact-result --keep-call whitespace > "$work/expected.peli"
cat "$work/expected.peli"
```

Check that the prefix count starts at zero and adds one for bytes
9 through 13 inclusive or 32. Pel can express a test as ranges of
matching bytes or as a negated test for the excluded bytes.
Use `--keep-call` so the program calls the function you check.

```sh
pel build . --keep-call whitespace --objects "$work/objects" -o "$work/app"
"$work/app"
pel check . whitespace --exact-result --keep-call whitespace --out "$work/proof"
pel verify "$work/proof" "$work/expected.peli" \
    --object "$work/objects/pel.program.o" --program "$work/app" --python
```

The same declaration covers the SIMD loop and its scalar tail. To
check the ordinary loop, use fresh output paths and add
`--without-search` to both `pel build` and `pel check`. Each proof
covers the linked `whitespace` function. The caller remains open.

A matching byte can contribute more than one. For example, the XML
entity `&amp;` takes five bytes in place of one ampersand. The following
function computes the length after escaping both kinds of quotes,
ampersands and angle brackets. It treats every other byte literally.

```pel
pub fn escaped_len(data: &[u8]) -> usize
    requires data.len() <= 65536
{
    let mut size = data.len();
    for i in 0..data.len() {
        let b = data[i];
        if b == 34 || b == 39 { size = size + 5; }
        else if b == 38 { size = size + 4; }
        else if b == 60 || b == 62 { size = size + 3; }
    }
    return size;
}

fn main() -> error {
    if escaped_len("x < y & z > w") != 23 { return 1; }
    if escaped_len("'abc'") != 15 { return 2; }
    return 0;
}
```

Save this as `main.pel` in its own directory. Run the same commands
with `escaped_len` in place of `whitespace` and a fresh work directory.
The count starts at zero and adds five for either quote, four for an
ampersand and three for each angle bracket. The final result adds that
count to the original length. Pel can use vector comparisons or a lookup
table to calculate several contributions at once.

The length requirement is part of the function's interface. It gives
the proof a bound on the sum even if every byte is a quote. Without
enough room for the additions, the loop can still run on small inputs
while the proof for the full domain stays open. `--exact-result`
never adds a length restriction for you.

A counted loop can also write one element on each iteration.

```pel
pub fn flip(dst: &mut [u64], key: usize, n: usize) -> usize
    requires n <= dst.len()
{
    for i in 0..n { dst[i] = dst[i] ^ key; }
    return n;
}
```

Here the declaration says that the result is `n` and that each of
the first `n` words is `old(dst[j]) ^ key`. Every later word retains
its entry value. This last condition covers the whole slice when
`n` is zero.

Use `--exact-result` with small functions taking words and integer
slices. It handles branches, checked reads and wrapping arithmetic.
A packed read such as `a[i: le u16]` keeps its width and byte order
in the declaration. A short read takes the error arm of `match try`,
propagates an error from a fallible function, or needs a proof that
the trap cannot occur.

For a function returning `(usize, error)`, the declaration calls
the two return words `result.0` and `result.1`. In the function's
own postconditions they are `result` and `error`. For example,

```pel
pub fn field(data: &[u8], pos: usize) -> (usize, error) {
    return (data[pos: le u16], 0);
}
```

If the two bytes fit, the result is the decoded word and status zero.
Otherwise the pair is `(0, 34)`. An explicit `return (n, 34);` keeps
`n` even on failure. A function returning just `error` has a single
word named `result` in the declaration. The [snapshot decoder](../examples/kv/README.md#check-a-snapshot-entry)
uses a pair to distinguish a valid offset from a malformed entry.

To pass a partial result through a wrapper, use `return f(n);` when the
two functions return the same scalar and error pair. If `f(n)` returns
`(7, 42)`, the wrapper returns `(7, 42)` too. Writing `return (f(n)?, 0);`
propagates the error as `(0, 42)`. A direct return also works when both
functions return only `error`. Scope cleanup still runs on the way out.
See [the ELF reader](../examples/phnum/main.pel) for a call that returns
while a file is open.

You can also return a fallible buffer, view or record directly. The
result types must match exactly. For example, this function passes on
the new buffer or the allocation error.

```pel
fn storage[T](length: usize) -> (Buffer[T], error) with alloc {
    return allocate[T](length);
}
```

The same rule applies to `resize`, `read`, `write` and `le_view`.
A buffer, view or record reaches the caller only after the call and
all cleanup succeed. A returned view still borrows its source.
A call that acquires a resource with `finally` needs a `using` binding.

A read-only function can call other small, loop-free functions. Pel
follows the body of each helper with the arguments at that call. If a
helper requires a valid index, the caller must establish it on every
path that reaches the call. A helper's `ensures` clause cannot stand in
for its implementation.

The [ZIP reader](../examples/zipstat/README.md) calls the same helper
three times to read fields at different offsets. Inspect the proposed
return values and error codes before checking the linked function.

```sh
pel define examples/zipstat entry_end --exact-result
pel check examples/zipstat entry_end --exact-result
```

A deeply nested call or too many paths can exceed the inference budget.
You can still run the program or supply your own declaration.

For a single counted search the test must be safe at every visited
index. When comparing `a[i]` and `b[i]` over `0..a.len()`, a precondition
such as `a.len() <= b.len()` also covers the read from `b`. A nonzero
start limits the prefix to the indices actually visited.
A prefix update writes from index zero and returns the loop bound.
It can read at the current index or at a fixed distance ahead of it.
For example, a stream reader can move a partial record to the front
of its buffer before reading more data.

```pel
pub fn compact(bytes: &mut [u8], start: usize, count: usize) -> usize
    requires start <= bytes.len(), count <= bytes.len() - start
{
    for i in 0..count { bytes[i] = bytes[start + i]; }
    return count;
}
```

The ranges may overlap. Each read sees the entry value because the
loop has only written indices below `i`. The proposed declaration says
that each `bytes[j]` below `count` equals `old(bytes[start + j])` and
that every later byte is unchanged. Supply bounds for every slice the
loop visits. Calls, subslices and early exits from an update remain
outside this inference rule.

A fill can take its value from an argument with the same element type
as the slice. For example, this function resets the first `n` samples.

```pel
pub fn reset(samples: &mut [u16], n: usize, level: u16) -> usize
    requires n <= samples.len()
{
    for i in 0..n { samples[i] = level; }
    return n;
}
```

With `--exact-result`, the declaration covers the returned count, the
new values and the untouched suffix. The proof covers grouped stores
and any remaining elements. The same form works with `u8` and `u32`.
For a full fill, use `samples.len()` as the loop bound and return value.

To update part of a slice, state how the bounds are ordered and how
the upper bound fits the slice. This function sets the level of the
samples in `first..stop` and returns a status.

```pel
pub fn envelope(samples: &mut [u16], first: usize, stop: usize, level: u16) -> error
    requires first <= stop, stop <= samples.len()
{
    for k in first..stop { samples[k] = level; }
    return 0;
}
```

The declaration from `--exact-result` says that `result == 0` and every
sample in `first..stop` equals `level`. Each sample before `first` and
each sample from `stop` onwards equals its entry value. If the bounds
are equal, all samples keep their values. A function returning `error`
can also return a nonzero status after the writes. The declaration
covers both the status and the writes in that case. Use a literal,
an input or a slice length for the status. For a `usize` result,
return the upper bound as in the prefix example.

An [in-place filter](../examples/denul/README.md) can also write to a
position that depends on earlier bytes. Start a counter at zero. Scan
the whole byte slice in order. When a byte passes a comparison with a
literal or an integer argument, copy it to the current output position
and increment the counter. Return the counter.

For this loop, `--exact-result` describes where each retained byte ends
up. Its index is the number of earlier bytes that passed the test. The
declaration also specifies the return value and preserves every byte
from that position to the end. The checker can prove these properties
without a loop annotation in the program.

On AArch64 the compiler can use vector instructions for comparisons with
an integer literal. For example, `if byte >= 160` keeps the high readings
in a stream of samples. The same declaration applies whether the compiled
loop processes one byte or many at a time. A comparison such as
`byte < 256` stays in the proposed declaration even if the compiler uses
the range of a byte to simplify the test.

Review the proposed equations just as you would a handwritten declaration.
Independent replay checks the machine code
against those equations. The translation from source remains outside
the proof. You can build and run a program even if this check fails.

### Asking for a result after a save

An editor can keep a compiler, prover and verifier open and decide when to
check a file. Run this from the source directory.

```sh
printf '%s\n' '{"id":1}' '{"id":2}' | pel check examples/location after --exact-result --requests
```

Send one JSON object per line on standard input. The only field is `id`, a
string or integer. Each line asks for the current files on disk. Close
the stream to stop. To have Pel notice edits on its own, use `--watch`.

Each reply echoes the ID and includes the usual linked check result for
one or more named functions. Use `component.accepted` on each
function. A successful check leaves the rest of the program open.
An invalid request returns `id: null` and an error.

- `inputs` maps the paths the compiler read to SHA-256 digests of the
  bytes it used. A failed load can leave this list incomplete. Before
  showing a result, compare the ID and digests with the saved revision.
  Edits that have not reached disk are invisible to Pel.
- `unchanged` means the compiler found the same input bytes and module
  choices as on the preceding request. The response can repeat a failure.
- A new successful build includes `build.reused` and `build.total` for
  compiled functions. `proof_reused` and `receipt_reused` on an accepted
  component describe separate work. A caller edit can change the program
  while leaving the function proof usable.

Restart the process after updating the toolchain. To export a proof,
use a separate check with `--out`. The request loop does not support
`--host` C sources with dependencies outside the project.

### Checking an optimized program

Use `--coverage` to check several functions on the same executable.
The ELF header reader calls `count_offset` before loading the field.
Check the helper against its inferred result and the reader against
[a declaration you can inspect](../examples/phnum/phnum.peli).

```sh
work=$(mktemp -d)
pel build examples/phnum -o "$work/phnum"
pel check examples/phnum count_offset --coverage \
    --expect phnum examples/phnum/phnum.peli \
    --program "$work/phnum" --out "$work/checks"
pel verify "$work/checks/1/proof" examples/phnum/phnum.peli \
    --program "$work/phnum" --through count_offset --python
```

`--program` requires the build to match the file byte for byte.
Each `--expect NAME FILE.peli` selects a declaration for that function.
The positional names come first. Additional names from `--expect` follow
in order. The first result is numbered zero.

Pel checks a surviving function directly or follows a call into a helper.
When a function has been inlined, Pel may find matching instructions in
a caller. A range check assumes execution starts there with the stated
inputs unless the report also gives a checked path from the caller's
entry. The original function stays open in either case.

An open function gives exit status 1. With `--out`, completed proofs
remain available. Review their contracts and any register mappings,
then supply your own expected declarations for replay. The printed
commands use names like `expected-0.peli` for those files.
`coverage.json` records the results. The verifier reads the proof,
your declaration and the selected bytes independently of that report.
The rest of the program remains open.

### Several functions in one build

The [ring buffer](../lib/ring.pel) advances a position by at most one
turn. The code uses `(pos + delta) % size`. Its preconditions imply
`pos + delta < 2 * size`, with a sum that fits in a word. The compiler
can use a subtraction and a conditional selection. The proof still
has to establish the original remainder equation on the emitted bytes.

To check both the new position and the length of a contiguous span,
select the public functions by name.

```sh
pel check examples/tail_bytes advance contiguous --watch
```

The two results refer to the same build. With `--json`, the `components`
array contains one report per name in command order. A failed claim
has a reason and no receipt. Each other claim can succeed independently.
The program's status stays open, including the calls between functions.

A watch session can reuse a proof when the declaration and function bytes
are unchanged. A new executable requires a fresh check of the named bytes
at their linked location. If the declaration, object and executable all
match the last successful check, `receipt_reused` marks a repeated result.
These decisions last only for the session. A new recipient checks the
submitted proof against its own declaration.

To save the results together, omit `--watch`. By default, every selected
claim must succeed before Pel writes the directory. The proofs share one
object and executable. To verify both claims, supply a separate local
declaration for each function.

```sh
work=$(mktemp -d)
pel check examples/tail_bytes advance contiguous --out "$work/proofs"
cat > "$work/advance.peli" <<'EOF'
fn advance(pos: usize, delta: usize, size: usize) -> usize
    stack 0
    requires pos < size, delta <= size, size <= 9223372036854775808
    ensures result == (pos + delta) % size;
EOF
cat > "$work/contiguous.peli" <<'EOF'
fn contiguous(pos: usize, count: usize, size: usize) -> usize
    stack 0
    requires pos <= size
    ensures count <= size - pos ==> result == count,
        count > size - pos ==> result == size - pos;
EOF
pel verify "$work/proofs" "$work/advance.peli" "$work/contiguous.peli" \
    --object "$work/proofs/component.o" --program "$work/proofs/program" --python
```

For two or more declarations, the name in each file selects
`symbols/NAME` under the proof directory. You can choose a subset of the
exported names. Duplicate names are an error. The verifier uses your
declarations and ignores any `contract.peli` shipped with a proof.
For one claim, pass its directory directly, for example
`"$work/proofs/symbols/advance"`, followed by your local declaration
and the same options.

To keep finished proofs while you work on another claim, pass
`--keep-proved` with at least two names and a fresh directory.

```sh
pel check examples/tail_bytes advance parse_uint contiguous --keep-proved --out "$work/partial"
```

This exits 1 because `parse_uint` lacks a postcondition. Both finished
proofs refer to the same build. Use the declarations above to check them.

```sh
pel verify "$work/partial" "$work/advance.peli" "$work/contiguous.peli" \
    --object "$work/partial/component.o" --program "$work/partial/program" --python
```

With `--json`, `accepted` covers the full selection and `bundle.symbols`
lists the saved names. If one claim succeeds, its proof sits directly
in the output directory. If none succeeds, `bundle` is null and Pel
writes no directory. Pel saves proofs after checking the whole request.
An interruption can still lose work.

The default verifier shares its checked foundations across the selected
proofs for this invocation. With `--python`, a second checker independently
replays the foundations and uses its own checked copy for each proof.
Both checkers compare the files with their digests before reuse.

Compact proof directories depend on the checked definitions in the local
toolchain. If you exported a directory before the shared foundation
changed, regenerate it with `pel check` and the matching tools. Keep the
recipient's own declarations when you verify it again.
To [check a linked function on another machine](replay.md) without
a compiler or prover, export the proof as a portable package.

With `--json`, the `components` array gives one result per declaration
in command order. A refusal has no receipt and makes the command fail.
Each receipt covers only its named function in the supplied object and
executable. The program remains open.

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
Every change to the executable requires a fresh placement check.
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
compiled or supplied component. Programs using process arguments or C
adapters also have `pel.platform.o`. The [size comparison tool](../examples/size_diff)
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

A direct declaration names a linker symbol and describes its calling
convention. This is how the [file library](../lib/file.pel) calls `pread`.

```pel
unsafe extern "posix" fn pread(fd: u32, out: &mut [u8], offset: usize) -> (usize, error) with io;
unsafe extern "C" fn getpid() -> u32 with io;
```

The declaration is a promise by the author. Check the signature on each
target, including integer widths and the return convention. The callee must
respect the bounds and access mode of each slice and must never retain its
pointer. Keep declarations private inside a `seal` when callers need a
wrapper to enforce these rules.

Both conventions use the fixed AArch64 integer calling convention. A `u32`
or `usize` takes one register. A byte slice takes two, the pointer and the
byte count. An empty slice may have a null pointer. Up to eight argument
words are available per call.

Use `ptr` on a byte slice to pass just its address. The usual access and
lifetime checks still apply. The caller is responsible for any explicit
length, terminator or other convention the callee requires. A quoted C
identifier after `=` selects a different linker name.

```pel
seal {
    private unsafe extern "C" fn compare(a: ptr &[u8], b: ptr &[u8], n: usize) -> u32 with io = "memcmp";

    fn equal_bytes(a: &[u8], b: &[u8]) -> bool with io {
        if a.len() != b.len() { return false; }
        return a.len() == 0 || compare(a, b, a.len()) == 0;
    }
}
```

The obligations report uses the linker name. `pointer_args` lists the
zero-based positions of the arguments passed by address alone.

Use `...` before the first variadic argument of a C function. Declare
one concrete call shape, including every argument after the marker. Pel
checks all the arguments at each call. Use the C types after promotion.
For example, `open` expects the creation mode in a variadic slot.

```pel
unsafe extern "posix" fn raw_open(path: ptr &[u8], flags: u32, ... mode: u32) -> (u32, error) with io = "open";
```

On [Apple ARM64](https://developer.apple.com/documentation/xcode/writing-arm64-code-for-apple-platforms),
the tail uses eight-byte stack slots. On [Linux ARM64](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst),
these arguments continue in integer registers. The report records the
zero-based position of the first such argument in `variadic_from`.

The return convention depends on the declaration.

- `"C"` returns the bits of a `u32` or `usize`. Omit the result for C `void`.
- `"posix"` expects a return value of −1 at the declared width on failure.
  A pair such as `(usize, error)` gives the value on success. A result of
  `error` alone discards a 32-bit success value. On failure Pel reads
  `errno`, using status 5 if it is zero. The caller decides whether to retry.

Two modules can name the same native symbol, for instance `close` in
separate file and socket bindings. They must agree on the calling
convention, parameter and result types, pointer projections, variadic
boundary and effects. Parameter names and local aliases can differ.
Each caller still appears in the obligations report.

The linker selects the provider. An additional object can supply a symbol
even when the same name exists in the system library. Review all linked
objects. The obligations report records the declared ABI and leaves each
native call open.

### C adapters

A Pel module can declare an operation provided by a C adapter.

```pel
extern fn send(data: &[u8]) -> (usize, error) with io;
```

Pass `--host adapter.c` to `pel build` or `pel run`. The driver snapshots
the C source and supplies a generated `pel_host.h`. For this declaration,
the C signature is `pel_result pel_host_send(const uint8_t *, uint64_t)`.
The two fields of `pel_result` are `uint64_t value` and `uint64_t error`.
A word or a status alone uses `uint64_t`. A declaration with no result uses
`void`. A mutable slice uses `uint8_t *` followed by its length. A zero-length slice may have a null pointer.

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
