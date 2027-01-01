# Hash maps with typed keys

Use [`HashMap[K, V]`](../lib/hash_map.pel) for keys such as vertex IDs,
grid coordinates or pairs of endpoints. Pass two Pel functions to
`hash_map` once. The map keeps them for its lifetime. For variable-length
byte strings, [`ByteMap[V]`](programming.md#collections-and-errors)
copies the bytes and supplies its own hash and comparison.

This program counts two visits to the same cell and removes the count.

```pel
use hash_map: HashMap, hash_map, get_mut, insert, remove, length;

struct Cell { row: u32, col: u32 }

fn digest(c: Cell) -> usize {
    let bits = (c.row << 32) | c.col;
    let mixed = bits.wrapping_mul(0x9e3779b97f4a7c15);
    return mixed ^ (mixed >> 32);
}

fn same(a: Cell, b: Cell) -> bool {
    return a.row == b.row && a.col == b.col;
}

fn record(counts: &mut HashMap[Cell, usize], cell: Cell) -> error with alloc {
    let mut hit = get_mut(counts, cell);
    if hit.len() != 0 {
        hit[0] = hit[0] + 1;
        return 0;
    }
    return insert(counts, cell, 1);
}

fn main() -> error with io {
    let mut counts = hash_map[Cell, usize](fn digest, fn same)?;
    let cell = Cell { row: 6, col: 3 };
    record(counts, cell)?;
    record(counts, cell)?;
    let visits = remove(counts, cell)?;
    if visits != 2 || length(counts) != 0 { return 22; }
    return 0;
}
```

## Keys and values

Both key and value types must support zero-initialized buffer storage.
Keys must also be copyable. Values may own storage, for example
`Buffer[u8]` or `Vector[Cell]`. The map itself holds function values
and needs its constructor. A larger record can own a map.

The hash has type `fn(K) -> usize` and equality has type
`fn(K, K) -> bool`. Pass concrete, pure functions that return
deterministic results for all keys.
Equality must be reflexive, symmetric and transitive. Equal keys must
have equal hashes. The caller is responsible for these laws. Distinct
keys can share a hash. Spread keys across the low bits for short searches.

## Operations

| Call | Result |
| --- | --- |
| `length(map)` | Number of live entries. |
| `get(map, key)` | Shared slice of one value on a hit, empty on a miss. |
| `get_mut(map, key)` | Exclusive slice with the same length rule. |
| `insert(map, key, value)?` | Add a key or replace its value, keeping the first equal key. |
| `remove(map, key)?` | Transfer the value to the caller. A miss gives error 2. |
| `visit[K, V, S, fn each](map, state)?` | Call `each` once per entry in unspecified order, stopping at the first error. |

Use `move(value)` to insert a named owner. A failed allocation leaves
the entries unchanged and releases the incoming owner. Finish using a
lookup slice before inserting or removing. The visitor takes
`(&mut S, K, &[V])` and returns `error` with at most the `io` effect.
It receives a copy of the key and a one-element view of the value.

The table doubles before an insertion would fill more than three
quarters of its slots. It probes consecutive slots, wrapping at the
end. Removal shifts entries whose search would cross the new gap.
Deletion frees slots for reuse and retains the table's capacity.
