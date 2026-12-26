# Keeping the rest of a slice unchanged

A helper can promise that only a named part of a mutable slice may differ on
return. A caller can use that promise without reading the helper's body.

```pel
struct Move { source: &[u8], target: &mut [u8] }
struct Part { first: usize, last: usize }
struct Task { window: Move, range: Part }

fn transfer(window: Move, at: usize) -> usize
    requires at < window.source.len(), at < window.target.len()
    changes window.target[at]
    ensures result == window.source[at], window.target[at] == result
{
    window.target[at] = window.source[at];
    return window.target[at];
}

fn relay(z: Task) -> usize
    requires z.range.first < z.window.source.len(), z.range.first < z.window.target.len()
    changes z.window.target[z.range.first]
    ensures result == z.window.source[z.range.first], z.window.target[z.range.first] == result
{
    return transfer(z.window, z.range.first);
}

pub fn move_one(src: &[u8], dst: &mut [u8], at: usize) -> usize
    requires at < src.len(), at < dst.len()
    changes dst[at]
    ensures result == src[at], dst[at] == result
{
    let window = Move { target: dst, source: src };
    return relay(Task { window, range: Part { first: at, last: src.len() } });
}
```

For `move_one`, the compiler adds two ordinary postconditions.

```pel
at < dst.len(),
forall i in 0..dst.len(): i != at ==> dst[i] == old(dst[i])
```

The caller supplies the bounds in `requires` so that the body can read and
write the element. The `changes` clause adds no assumption for the caller.
Deleting it from `relay` leaves the value and result guarantees intact, but
the proof of `move_one` loses its guarantee about all the other elements.

## Ranges and multiple areas

The [packed move helper](../core/lib/packed.pel) uses
`changes buf[dst..dst + n]`. In general, `changes buf[lo..hi]` adds

```pel
lo <= hi, hi <= buf.len(),
forall i in 0..lo: buf[i] == old(buf[i]),
forall i in hi..buf.len(): buf[i] == old(buf[i])
```

Both endpoints are required. Indexes count elements from the beginning of
the slice supplied at entry. The upper endpoint is excluded. A range with
equal endpoints preserves the whole slice and may start at its end.
An out-of-bounds or reversed range fails the proof even if the body returns
without writing. A single index must designate an existing element.

Use one `changes` clause per function, after any `requires` and `example`
and on either side of `ensures`. List areas with commas. For instance,
`changes a[0], a[lo..hi], b[k]` also proves `1 <= lo` and preserves
`a[1..lo]`. Within one slice, areas must be in ascending order and
disjoint. Adjacent areas are allowed. Other buffers keep their own contracts.

The target must be a mutable slice of integers, either a parameter or a
field such as `z.window.target`. Bounds can use unsigned scalar parameters
and their fields, numeric constants, parameter slice lengths, parentheses
and `+`, `-`, `*`. A bound cannot depend on a loaded element, the result,
a ghost parameter, a call or a local variable. Use an explicit
[postcondition](reference.md#contracts) for those relationships.

Write bounds so that intermediate sums and products fit in `u64` and
each subtraction `x - y` has `y <= x`. Contract expressions use natural
numbers, but a proof can also require these arithmetic conditions, even
for an empty range. For example, `changes a[0 - 1..0]` can require a
proof of `1 <= 0`. Use `changes a[0..0]` to preserve the whole slice.

The comparison is between entry and return. The body can temporarily
modify and restore an element. Values inside the listed areas can also
stay unchanged. Add `ensures` to specify their final values. Ordinary
memory access, alias and lifetime checks still apply.

A recipient may choose a `.peli` declaration containing the same clause.
`pel check` and `pel verify` display the expanded bounds and element
equalities. The recipient checks these postconditions on the submitted
machine code. A proof for a different footprint does not certify this one.
