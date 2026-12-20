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
