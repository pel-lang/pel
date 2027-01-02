# Scoped storage

An allocation policy can own or borrow storage, issue a sealed record and lend a slice through that record. Only the policy knows where the elements live. The client may keep several reservations, grow one, and obtain fresh views after relocation. A brand connects each reservation with the issuing pool.

```pel
let mut pool = brand B in arena[usize](cells, tags)?;
using left = claim[B,usize](pool, 8)?;
using right = claim[B,usize](pool, 4)?;
let both = access_two[B,usize](pool, left, right)?;
both.first[3] = both.second[2] + 1;
reshape[B,usize](pool, left, 32)?;
```

## Scope and effects

A function returning a fallible `affine struct` may declare `finally cleanup` after its effects. The resource has no implicit zero state. An exclusive loan permits the same edits in the caller and in helpers. Neither can transfer the entire record with `take`. Seal the type when its fields have invariants that clients must preserve. The named function takes the result by exclusive reference and returns an error status. It can also take an editable context before that result, matching the first parameter of the acquisition. Its effects must fit within the acquisition's effects. Both functions follow the usual specialization and visibility rules.

Call the function with `using name = acquire(...)?;`. If the finalizer needs a context, supply a named editable place or field as the first argument. [Files](../lib/file.pel) use a finalizer that needs just the resource. Evaluate the arguments once in order, then acquire. A failed acquisition must unwind its own partial work. A success registers the finalizer and makes the record available as an exclusive loan until the end of the block. The body cannot move out that record or pass it by value. A nonzero sealed representation also excludes construction, inspection and array copies outside its implementation. The seal's author is responsible for preserving the representation invariant.

At fallthrough, break, continue, return or propagated failure, close the affected scopes in reverse registration order, interleaving finalizers with ordinary owner destruction. Each finalizer sees the current state of the named places. A loan still live across a conflicting finalizer is an error. Evaluate a return before cleanup and publish after it. If a finalizer fails after success, clear the result and propagate that failure. A prior nonzero status wins, including an explicit returned pair. Attempt all outer finalizers in either case. Traps, termination and process failure have no recovery guarantee. Cleanup does not undo arbitrary writes.

The caller can return a numeric status or a visible two-case enum with `error(usize)` and either `ok` or `ok(T)`. In the enum case an acquisition or finalizer failure produces the error variant. A prior error wins even if the payload is zero. Use `using _` to retain a resource until scope exit without naming it.

The compiler emits ordinary calls and control flow before checking ownership and loans. Failure edges can share a suffix when the live owners and the destination agree. A path ending in a trap must stay separate from a path returning a typed failure. A transfer of a preexisting owner disables sharing across that change. An owned result has temporary storage until every required finalizer succeeds.

## A fresh identity for a scoped owner

When each acquisition creates its own handle space, declare a `generative fn acquire[S]` in the seal with result `(Owner[S], error) finally finish[S]`. The finalizer takes `&mut Owner[S]`. Introduce a [local identity](README.md#local-identities-and-sealed-records) at the call.

```pel
using first = brand A in acquire(left, 1, 0)?;
using second = brand B in acquire(right, 2, 0)?;
let key = ticket(first);
update[A](first, key)?;
```

The brand supplies the first type argument. Later arguments can be explicit or inferred from inputs. Here `key` has type `Ticket[A]`, so `update(second, key)` fails to type-check. The owner and its brand are scoped to the enclosing block. A function cannot return a handle indexed by that local brand.

Use `affine struct Owner[S]` when copying the owner would duplicate a right or an obligation to release a resource, even if its fields are all integers. The brand distinguishes owners. The affine declaration controls copying. A `using` binding lends the owner exclusively until cleanup.

## Storage choices

The [breadth-first traversal](programs/breadth.pel) uses a distance table and two alternating frontiers. It calls [push](programs/push.pel) for geometric growth. A parameter such as `P` can be borrowed as `&mut P` when it selects a record. Use `scoped fn` for an acquisition parameter and pass an operation such as `fn claim[B,usize]` with concrete type arguments at the use site. Forwarding an existing operation requires no new type arguments. The checker includes the lifetime mode, nominal types, effects and error channel even for an unused parameter.

The policies all expose zeroed new elements and preserve the previous prefix on successful growth. Size is in elements. The two arena variants in [arena.pel](programs/arena.pel) support plain zeroable elements and use one status byte per cell. Prefer extending in place. Otherwise find the first contiguous run, counting the old extent as available, and move in the appropriate direction for overlap. A release returns the range to the pool. It does not promise scrubbing. Search is linear and external fragmentation can cause status 28 even with sufficient total free space. No operation exposes an integer address.

* [Bounded](programs/bounded.pel) uses supplied cells and tags. Construction resets the active tag prefix. No backing allocation is needed.
* [Pooled](programs/pooled.pel) grows two owned buffers under a total cell limit. Grow the tag buffer first. A failed cell expansion may retain extra invisible tag capacity. Previously issued extents and their contents remain intact. The backing buffers are released with the pool.
* [Dynamic](programs/dynamic.pel) uses [heap.pel](programs/heap.pel) with one ordinary buffer per lease and a per-buffer limit. This policy also supports elements owning buffers.

A second independent call through the same editable arena conflicts with a still-live view. Joint access uses a checked partition and returns two writable slices at once. A resize needs the preceding loans to have ended. These APIs cover lexical reservations. A reservation cannot be kept in a collection or returned to the caller for later independent destruction.

## Reproduction

Run from the `compiler` directory on an AArch64 host.

```sh
cargo build --release --offline --locked
cargo test --release --offline --locked --test providers
sh tests/providers.sh
../target/release/pel-compiler object programs/parts.pel programs/arena.pel programs/push.pel programs/breadth.pel programs/bounded.pel -o bounded.o
```

The driver exercises the three private call conventions, failures during construction, growth and finalization, overlapping relocations, paired loans and nested ownership. These are execution checks. The machine obligations of the implementations, storage providers, calling code, system allocator and cleanup paths remain open. No receiver rule changes.
