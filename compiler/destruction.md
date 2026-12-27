# Stored owner destruction

A buffer can store records that own other buffers, including buffers of the same record type. A valid value forms a finite forest. Owning edges are exclusive and a move empties the old descriptor. A recursive type does not permit cyclic ownership.

## Observable order

A trim to a positive length destroys only the removed suffix, from the last element down to the first removed element. Each element releases its owned fields in reverse declaration order, including fields inside embedded products. A child allocation is freed after its descendants. An empty field gets no release callback. Zero length also releases the backing allocation. No allocation or new failure path is needed to perform cleanup. These rules apply on propagated failures as well as ordinary exits.

An allocator must respect the exclusive access held by the traversal. It may inspect the allocation it is asked to release. It cannot inspect or modify unrelated live allocations through another access path while the walk is active. The language gives no observable meaning to intermediate descriptor contents in the dying part.

## Iterative traversal

The generator builds the graph of stored record types with edges for owned buffer fields. Statically acyclic edges retain direct calls. Each strongly connected component with a cycle uses one loop. The usual typed trim, resize and release functions remain callable.

A suspended traversal needs a predecessor, the cell at which to continue and the next field to visit. The child descriptor is no longer needed once the traversal has loaded its pointer and count. That descriptor holds the predecessor pointer and a numeric resume state. The address of the descriptor minus the known field displacement recovers the enclosing cell. The traversal never converts a pointer to a number.

The first cell in the dying suffix serves as the stopping point. The last field traversed within the same component carries a marker in its count. This field exists in every member of a cyclic component. An allocation has fewer than 2^63 bytes and a positive element stride, so its count has a spare high bit. Set that bit on entry. Strip the bit before using the count. A nonempty child transfers the marker into the resume state. An empty child consumes it immediately. In either case the loop still visits any remaining direct fields of this cell.

At the marker, a null predecessor ends the initial trim. The caller retains responsibility for the root allocation. A nested descent always starts at element zero, so the terminating cell recovers the child's original base. The traversal reloads the suspended state, releases that allocation through the normal allocator path, clears its descriptor and continues at the next field of the parent. Earlier elements and their children remain untouched on a partial trim. The temporary links occupy only dying storage.

Call depth during destruction depends on the static graph after collapsing components. It is independent of the dynamic width and depth of the stored values. This is a design property of the generated control flow. Stack budgets for the exact machine image, allocator calls, recursive user functions and other cleanup remain separate obligations.

## Example and tests

[The prefix converter](programs/prefix.pel) reads a single tree in postfix order. A byte below 128 introduces a literal of that many bytes. For an operator byte `b` from 128 through 255, combine the preceding `b - 127` trees in input order. The output places each operator before its children. For example, the input bytes `01 41 01 42 81` become `81 01 41 01 42`. The program computes the pending stack size for output while assembling nodes. Syntax and capacity checks and all allocations finish before output begins.

```sh
cargo build --release --locked --offline
cargo test --release --locked --offline --test destruction
sh tests/destruction.sh
```

The tests use Python 3.10 or later and a native C compiler. The independent reference tracks allocation identity, requested sizes, active counts and exact release order. Hooks force every successful reallocation to move, check guard bytes and verify that nested descriptors are empty when their parent is freed. Controls include deep unary and binary trees, mutually recursive layouts, empty rows, moves between disjoint subtrees, shrinking and regrowing, malformed input and failures at individual acquisition sites.

These controls are execution evidence. They provide no receiver proof of the generated traversal, ownership invariant, allocator, order of effects or stack use.
