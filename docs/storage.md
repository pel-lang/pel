# Views, ownership and allocation

These examples use features added after the 0.1.1 preview.
[Build from source](install.md#build-from-source) and run the commands
from the repository root.

## Return a view

The [borrows package](../examples/borrows/parts.peli) defines a suffix
of a slice. The lifetime `'a` ties the result to the storage behind `s`.

```pel
view fn tail(s: &'a [u8], at: usize) -> (p: &'a [u8])
    requires at <= s.len()
    ensures p.len() == s.len() - at
{
    return &s[at..s.len()];
}
```

The caller proves the bound on `at` and can use the length of `p`.
At `at == s.len()` the result is empty. Pel expands the view at the
call site. The library exports the functions that use it.

[Extract](../examples/views/extract.pel) takes a prefix of that suffix.
[Patch](../examples/views/patch.pel) reads through a shared view of a
writable slice. Once the last read finishes, it can write to the slice
again. [Put16](../examples/views/put16.pel) keeps two writable views
live together by proving their ranges are disjoint.

An ordinary `fn` can return a `u8` or `u64` slice after loops and calls.
[Field](../examples/lendlib/field.pel) searches for a delimiter and returns
the bytes before it. The return lifetime identifies one input slice.
You can omit it when there is only one slice input. In a contract,
`part.offset()` counts elements from the start of that input and
`part.len()` counts elements in the result.

[Take](../examples/slicefns/take.pel) returns `Result<&'a [T], usize>`.
It returns `Err(1)` if the start is past the end and `Err(2)` if too
few elements remain. [Peek](../examples/rangelib/peek.pel) uses
`let p = take::<u64>(s, start, 1)?;` to pass either error to its caller.

[Slot](../examples/slicefns/slot.pel) returns a writable one-element
slice on success. [Store](../examples/rangelib/store.pel) writes through
that slice in the `Ok` arm. An invalid index leaves the input unchanged.

## Keep the owner on failure

[Update](../examples/fallible/update.pel) takes an owned buffer and
returns `Result<own b, usize>`. A call such as `update::<u8>(move b, at, x)`
consumes `b`. Both arms of the [match](../examples/scoped/dispatch.pel)
recover its storage. `Ok(c)` binds the updated buffer. `Err(d, code)`
binds the original buffer and the invalid index.

Returning ownership does not imply rollback. [Gather](../examples/stackargs/gather_at.pel)
can fail after appending one element. Its contract specifies the contents
for each error code. [Copy window](../examples/checkedviews/copy_window.pel)
uses `?` to propagate a range error before the first write and promises
`!r.is_ok() ==> dst == old(dst)`.

To release temporary storage on return, use `defer a.free(c);` inside
the allocation scope. In [dispatch](../examples/scoped/dispatch.pel),
Pel reads `c[0]` before freeing `c`. The caller gets the value and the
arena recovers its original length.

## Check a range before writing

[`try_extent`](../examples/integers/try_extent.pel) checks that the start,
count and their sum fit in `T`, in that order. For example,
`try_extent::<u8>(250, 6)` returns `Err(3)` because the sum exceeds
`u8::max()`. [`extent32`](../examples/limitlib/extent32.pel) writes the
end position only on success. Every error leaves the output unchanged.

## Choose a storage layout

| Task | Example |
| --- | --- |
| Read an initialized field of a partially written record | [Row layout](../examples/tableview/storage.peli) and [scratch buffer](../examples/tableview/scratch.pel) |
| Release blocks in any order | [Claim](../examples/blocks/claim.pel), [inspect](../examples/blocks/inspect.pel) and [retire](../examples/blocks/retire.pel) |
| Grow a vector or a ring buffer | [Generic push](../examples/growth/vec_push.pel) and [queue expansion](../examples/fifo/expand8.pel) |
| Store links between entries | [Generation-checked handles](../examples/handles/cell_connect.pel) |
| Validate a UTF-8 range | [Validated](../examples/textlib/validated.pel) |
| Use a mapped region on Linux | [Block heap](../examples/heapmap/main.pel) and [queue](../examples/mapqueue/main.pel) |

The block allocator takes separate `tags` and `data` slices from its
caller. Start with zeroed tags and reserve index zero in both slices.
A successful allocation returns a positive index and records a new
generation in `tags[0]`. Keep the index, element count and generation
together. Reusing an index cannot revive an old handle.

[Relocate](../examples/blocks/relocate.pel) preserves the prefix that
fits in both blocks, even if the ranges overlap. A zero result means the
allocation failed and both slices are unchanged.

The compiler does not prove the block heap and [mapspan](../examples/mapspan/main.pel)
at present, so neither builds.

## Release a Linux mapping on return

On Linux ARM64, use the [scope](../examples/scoperead/main.pel) target
for bytes or [scope64](../examples/scopewrite/main.pel) for `u64` elements.
Both measure previous capacity and requested size in bytes. For a nonzero
request, Pel attempts to release the mapping whenever the body returns,
even on application errors. The body's contract must exclude
`usize::max()`, reserved for mapping errors.

Check both fields of [pel_scope_result](../lib/pel_region.h).

| Result | What the caller owns |
| --- | --- |
| `value == PEL_REGION_ERROR` | The body did not run. The original descriptor remains valid. |
| Any other value and `cleanup == 0` | The descriptor is empty. Discard any pointers into the mapping. |
| Any other value and `cleanup == PEL_REGION_ERROR` | The updated descriptor still owns the mapping, including the body's changes. |

To retry release, pass the updated descriptor with a request of zero.
This skips the body. A failed release then appears in `value`.

## Call a library from C or Rust

Use the generated bindings on ARM64. Two return types use a register pair.

| Pel return type | X0 | X1 |
| --- | --- | --- |
| [Borrowed slice](../examples/lendlib/stamp.pel) | Pointer into the source, possibly one past the end for an empty slice | Element count |
| [`Result<T, usize>`](../examples/pairlib/read_be32.pel) | Value or error code | 0 for `Ok`, 1 for `Err` |

For these exports, a `usize` input uses one register and a `u8` or
`u64` slice uses two, up to six in total. Keep the source alive while
using a returned slice. Only the source of a writable result may be
mutable, and it must be disjoint from every other slice. The exported
`Result` accepts `u8`, `u16`, `u32`, `u64` or `usize` for `T`.
Handle a fallible slice inside Pel before crossing this boundary.

[Exchange](../examples/stackgate/exchange.pel) takes 16 `usize` arguments.
For functions with 9 to 262 `usize` arguments and a `usize` or `u64`
result, the first eight arguments travel in registers. The caller passes
the rest on the stack in declaration order.

## Check a library

Build the six exports in [views](../examples/views/pel.lib.json).
Inspect the generated policy before relying on it. A receiver should
obtain its policy independently of the library it checks.

```sh
work="$(mktemp -d)"
pel policy --lib examples/views -o "$work/views.policy"
pel build --lib examples/views --policy "$work/views.policy" -o "$work/views"
pel-verify --library "$work/views" --policy "$work/views.policy" --json
```

The policy pins the stack space each function needs. The
[checked-in policy](../hol/clients/views.policy) expects the optimized
functions to use zero stack bytes. To verify that build, run

```sh
PEL_OPT=guided PEL_FACTS=memory PEL_FAST=1 pel build --lib examples/views \
  --policy hol/clients/views.policy -o "$work/optimized"
pel-verify --library "$work/optimized" --policy hol/clients/views.policy --json
```

The verifier checks the machine code for each export. Host code still
has to meet the function's preconditions. For example, the
[word values library](../examples/wordvalues/pel.lib.json) lists the
allowed callback targets. The host must select a valid target and pass
valid pointers.
