# Pel offline

Follow [installation and upgrades](../docs/distribution.md) to set `kit` and
put Pel on your path. Run `pel --help` for command options.

Use the [programming guide](../docs/programming.md) to look up
[modules](../docs/programming.md#files-and-names),
[ownership](../docs/programming.md#values-and-buffers),
[collections and errors](../docs/programming.md#collections-and-errors),
[files](../docs/programming.md#arguments-and-files),
[contracts](../docs/programming.md#what-a-contract-permits) and
[checking changes](../docs/programming.md#checking-edits).

## Start a project

In a new writable directory **outside** the installation, copy the examples.
Run commands that mention `examples/` from this directory.

```sh
cp -R "$kit/examples" .
pel check --types examples/reverse_lines
printf 'one\ntwo\n' | pel run examples/reverse_lines
```

The result is `two` followed by `one` on separate lines. Open
[main.pel](../examples/reverse_lines/main.pel) and
[lines.pel](../examples/reverse_lines/lines.pel) to see how to import a local
function. Edit your copies. The directory name can change. Keep `main.pel`
and its modules together. The [archive tool](../examples/indexed_file/README.md)
shows how to read and publish files. The [key-value store](../examples/store/README.md)
shows how to keep updates across runs and check two functions in one executable.
The [key-value server](../examples/kv/README.md) uses TCP streams and replaces
a snapshot on each change. Its Python client restarts it and reads a saved value.

## Check a packet reader

Read the [declaration](../examples/packet/load16.peli) and
[implementation](../examples/packet/load16.pel). The caller supplies at least
two bytes at index `i`. The helper returns the little-endian word there.
Use fresh output paths.

```sh
pel build examples/packet --objects objects -o reader
printf '\005\000hello' | ./reader
printf '\n'
pel check examples/packet --component load16 --out proof
pel verify proof examples/packet/load16.peli --object objects/load16.o --program reader --python
```

The program prints `hello`. The last command checks the proof against
your declaration, the original object and the executable with both readers.
It covers only `load16` under its preconditions. The
[caller](../examples/packet/main.pel), I/O and the program as a whole stay open.
Keep the declaration and the artifacts you intend to check under your control.

## Portable replay

To send a proof to someone without the compiler or prover, package it and
send `package/` and `reader` separately.

```sh
python3 -IB "$kit/core/offer.py" pack proof package --compact
```

The recipient chooses the declaration independently. On a trusted installation
prepare its machine statement once. Translation uses `pel-core` and `pel-prover`.
Review the definitions, preconditions and result in `claim.json` before
approving the `Claim` identifier. Identification alone checks no implementation.

```sh
python3 -IB "$kit/core/offer.py" claim examples/packet/load16.peli approved
python3 -IB "$kit/core/check/submission.py" --identify approved --show > claim.json
python3 -IB -m json.tool claim.json
```

Keep your own `approved/`, identifier and trusted `pel-accept`. The last
command below needs only those, the received files and the symbol name.

```sh
pin=$(python3 -IB -c 'import json
print(json.load(open("claim.json"))["Claim"])')
"$kit/target/release/pel-accept" --still --verify approved "$pin" package --linked reader load16
```

Require success, `Accepted: true`, your `Claim`, `Symbol` equal to `load16`
and `Linked` equal to the SHA-256 digest of the executable you intend to use.

## Trust boundary

Keep the machine model, the statement you approved and your proof
reader under your control. If you rely on the translation of a Pel
declaration, include the local tools that prepare it. Neither proof
production nor the program being checked has to run on the recipient.

The [replay guide](../docs/replay.md) covers both readers and the files
to exchange. For a caller and a helper, [choose the caller's entry](../docs/replay.md#check-a-linked-interval)
and check their placement together.
For an inlined search, [follow the result](../examples/location/README.md#follow-the-search-result)
through the branch and register move in the default line index program.

## Build reports

`pel build examples/packet -o app --obligations report.json` lists inputs,
objects, calls and open machine obligations. A type check or a build proves
no machine claim. This guide uses programs with `fn main() -> error`.
For a fixed-buffer filter, [build a static Linux program](../examples/squeeze/README.md)
to check its entry and I/O against a separate event model. Review that model
and the local tool that turns it into a statement.

## Language notes

### Integers

The signed and unsigned integer types have widths of 8, 16, 32 and 64 bits.
`usize` is a 64-bit unsigned integer. Arithmetic widens operands to 64 bits.
An implicit conversion must preserve the value. An explicit cast such as
`255 as i8` keeps the low bits, giving `-1`. See
[integer operations](../docs/programming.md#signed-and-unsigned-integers)
for overflow, shifts and error codes.

### Local identities and sealed records

A `seal` block limits access to record fields and construction. Only code
in that block can name its `private fn` functions. It can pass a function
value to a caller outside the block. See
[the vector module](../lib/vector.pel) for a sealed representation.

### Local arrays

`local_array[u8](256)` creates zeroed local storage. The per-function
limit is 2,048 bytes, counting each declaration rounded up to eight bytes.
Keep declarations outside loops and recursive functions. A view cannot escape.

### Little-endian views

`le_view[T](data)?` supports `u8`, `u16`, `u32`, `u64` and `usize`. A
nonempty view requires both address and length aligned to the element
width. Status 22 signals a mismatch. Use packed reads for unaligned data.

### Function values

Write `let mut op = fn increase;` to store a concrete Pel function. Its type
might be `fn(usize) -> usize`. Assign `op = fn decrease;` to change the
selection and call `op(n)` to use it. The argument types, access, return
type, errors and effects must match. Pass state explicitly. A function value
can live in a record or in the occupied case of an enum. It has no zero
initializer or C representation.

To store a generic function, supply the type arguments at that point.
The [snapshot server](../examples/kv/main.pel) uses `fn peer_hash[App]`
and `fn peer_equal[App]` as the two operations of a priority queue.
See [choosing a function](../docs/programming.md#choosing-a-function-at-run-time).

### Function parameters at compile time

Pass a function as a generic argument with `fn` before its name. For
example, [the size report](../examples/size_diff/main.pel) passes a key
function to [stable sorting](../lib/ordering.pel).

### Naming a function signature

A declaration such as `type Write[D] = fn(&mut D, &[u8]) -> (usize, error) with io;`
names a signature. In a generic function with `writer: Write[D]`, use
`with writer` to require the effects of the chosen operation. Use
`with alloc + writer` if the function also allocates. See the
[buffered writer](../lib/bufio.pel).

### Typed alternatives and local recovery

A lookup can lend an element. Write
`let some(mut item) = get_mut(map, key) else { return 2; };`
to edit it in place. The alternative must leave the current block.
Use `match` when several cases need their own bindings. A shared
match such as `match &entry` preserves the original value and permits
only reads through its payload.

For an enum with `ok(T)` and `error(E)`, a call followed by `?` yields
the success value or returns the error payload unchanged. For `ok` without
a payload, use a statement such as `persist(data)?;`. The caller must have
the same error type. With `error(usize)`, the caller can also use `?` on a
call with a numeric status. Use `match try` to keep a partial count. See
[passing on a typed error](../docs/programming.md#passing-on-a-typed-error).

### Scoped resources

`using input = open_file(path)?;` arranges cleanup on exit, including
a propagated error. Finalizers run in reverse order. The first error wins.
An earlier write can still be visible. See [file operations](../lib/file.pel).
