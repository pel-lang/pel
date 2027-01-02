# Collections

## Hash maps with typed keys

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
    let some(mut count) = get_mut(counts, cell) else {
        return insert(counts, cell, 1);
    };
    count = count + 1;
    return 0;
}

fn main() -> error with alloc {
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
| `get(map, key)` | `Option[&V]`, with `some(value)` on a hit and `none` on a miss. |
| `get_mut(map, key)` | `Option[&mut V]` for editing the stored value. |
| `get_or_insert_with[fn make](map, key, state)` | Lend the value, creating it only on a miss. Returns `Result[&mut V, usize]`. |
| `get_or_try_insert[fn make, fn storage](map, key, state)` | Keep the initializer’s error type. Returns `Result[&mut V, E]`. |
| `insert(map, key, value)?` | Add a key or replace its value, keeping the first equal key. |
| `remove(map, key)?` | Transfer the value to the caller. A miss gives error 2. |
| `visit[fn each](map, state)?` | Call `each` once per entry in unspecified order, stopping at the first error. |

Use `get_or_insert_with` when constructing a value takes work. On a miss,
`make(state, key, count)` receives mutable state, the requested key and
the number of live entries. It returns [`Result[V, usize]`](../lib/result.pel).
For example, an initializer can enforce a quota before allocating a buffer.
On a hit, the map skips the initializer. A failure leaves the entries
unchanged. Retrying can repeat effects such as writes made by `make`
before the failure.

Both maps also accept typed errors. Choose `get_or_try_insert` to keep a
reason from the initializer and to say how a storage failure enters the
same error type. For instance, a full table can still update an existing key.

```pel
use byte_map as map;
use result: Result, Status;

enum Problem { full, storage(usize) }

fn initial(limit: &mut usize, _: &[u8], count: usize) -> Result[usize, Problem] {
    if count >= limit { fail Problem::full; }
    return Result::ok(0);
}

fn storage(code: usize) -> Problem { return Problem::storage(code); }

fn count(table: &mut map::ByteMap[usize], key: &[u8], limit: usize) -> Status[Problem] with alloc {
    let mut ceiling = limit;
    let mut n = map::get_or_try_insert[fn initial, fn storage](table, key, ceiling)?;
    n = n + 1;
    return Status::ok;
}

fn main() -> error with alloc {
    let mut table = map::byte_map[usize]()?;
    for i in 0..2 {
        match count(table, "cat", 1) {
            ok {}
            error(_) { return 1; }
        }
    }
    match count(table, "dog", 1) {
        ok { return 2; }
        error(reason) {
            match reason {
                full {}
                storage(code) { return code; }
            }
        }
    }
    if map::remove(table, "cat")? != 2 { return 3; }
    return 0;
}
```

The initializer runs once on a miss. If it fails, the map passes its
error through unchanged. If storing the new entry fails, the map releases
the candidate and calls the second function with the status code.
That function may allocate. `ByteMap` passes the key as `&[u8]` and copies
it when installing the entry.

Use `move(value)` to insert a named owner. A failed allocation leaves
the entries unchanged and releases the incoming owner. Finish using a
borrowed value before inserting or removing. The visitor takes
`(&mut S, K, &V)` and returns `error` with at most the `io` effect.
It receives a copy of the key and a shared loan of the value.
The visit has the selected callback's effect. A caller that only
counts entries through a pure callback can omit the `with` clause.

The table doubles before an insertion would fill more than three
quarters of its slots. It probes consecutive slots, wrapping at the
end. Removal shifts entries whose search would cross the new gap.
Deletion frees slots for reuse and retains the table's capacity.

## Editing a sequence

Use [`Sequence[T]`](../lib/sequence.pel) when edits often land in the
middle of a list. Positions start at zero. Moving a range changes the
order of the elements without copying or reallocating their contents.

```pel
use sequence: sequence, insert, move_range, get, remove, partition_point;

fn before(limit: &usize, value: &usize) -> bool {
    return value < limit;
}

fn main() -> error with alloc {
    let mut s = sequence[usize]()?;
    insert(s, 0, 30)?;
    insert(s, 1, 10)?;
    insert(s, 2, 20)?;
    move_range(s, 1, 3, 0)?;
    let limit = 20;
    let i = partition_point[fn before](s, limit);
    let some(item) = get(s, i) else { return 1; };
    if i != 1 || item != 20 { return 1; }
    if remove(s, i)? != 20 { return 2; }
    return 0;
}
```

`move_range(s, start, end, dest)` takes the elements in `[start, end)`
and inserts them at `dest` in the remaining sequence. Here it takes
`[10, 20]` out of `[30, 10, 20]` and inserts them before `30`.

- `insert(s, i, value)` inserts before position `i`. Use `length(s)` to
  append. Inserting an owned value consumes it even on error.
  `remove(s, i)` returns ownership of the removed element.
- `get(s, i)` and `get_mut(s, i)` lend the element in `some` or return
  `none` for an absent position. End the loan before changing the order.
- `reserve(s, n)` makes room for a total of `n` elements.
  `capacity(s)` counts how many fit without growing. A failed reserve
  preserves the elements and usable capacity. Removal retains capacity.
- `partition_point[fn before](s, context)` finds the first position
  where the predicate is false, or `length(s)` if all match. All true
  results must precede all false ones. The predicate receives the
  borrowed context and a shared loan of the element.
- `visit[fn each](s, start, end, state)` visits `[start, end)`
  in order. The callback takes `&mut S` and `&T`. The visit has
  the callback's effect and stops at the first error. Invalid ranges,
  destinations and insert or remove positions return status 34 before
  any edit or callback.

The sequence uses an AVL tree with subtree sizes. Lookup, insertion,
removal, a range move and a partition search take logarithmic time.
Visiting a range also costs one callback per element. Growing storage
can take linear time. A position can refer to a different item after an
edit. To keep a stable identity, store keys from a [pool](programming.md#stable-keys-for-owned-values).
