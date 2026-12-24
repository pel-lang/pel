# Proving a table

The second half of the [tutorial](tutorial.md), another half an hour. You write a hash table of
numbers and prove that it finds what it stored. Most of the work is not the code. It is to say
what makes a table right, and this page shows how to get there.

The table is a slice `t` of numbers, and 0 means that a place is free. A number `k` belongs at
`k % t.len()`. If that place is taken, `put` goes on to the next one, and from the end to the
start. `find` walks the same way and gives up at the first free place.

## 1. Why is it right to give up?

`find` stops at a free place and says that `k` is nowhere in the table. This is only true
because `put` never leaves a free place on the way to a number. So this is the sentence to prove:

> From the home of a number to the place where it lies, no place is free.

Before you write a loop, look for this sentence. It is true between the calls, every function may
use it, and every function has to keep it.

## 2. The words for it

Write this to `table.pel`:

```pel
const NONE: usize = 18446744073709551615;

spec fn home(k: usize, cap: usize) -> usize { k % cap }

spec fn spot(cap: usize, from: usize, d: usize) -> usize {
    if from + d < cap { from + d } else { from + d - cap }
}

spec fn steps(cap: usize, from: usize, j: usize) -> usize {
    if from <= j { j - from } else { j + cap - from }
}

spec fn full(t: &[u64], from: usize, n: usize) -> bool {
    if n == 0 { true } else { full(t, from, n - 1) == true && t[spot(t.len(), from, n - 1)] != 0 }
}

spec fn seated(t: &[u64], j: usize) -> bool {
    if t[j] == 0 { true } else {
        full(t, home(t[j], t.len()), steps(t.len(), home(t[j], t.len()), j)) == true
    }
}
```

- `spot` is the place after `d` steps from `from`, around the end. `steps` is the way back: how
  many steps lead from `from` to `j`. Both do without `%`, so the proof only has to
  compare, add and subtract.
- `full` says that the first `n` places from `from` are taken. It is recursive: a definition
  cannot contain `forall`.
- `seated` is the sentence from above for one place `j`.

## 3. Three small facts

```pel
lemma held(t: &[u64], from: usize, d: usize, n: usize)
    ensures d < n && full(t, from, n) == true ==> t[spot(t.len(), from, d)] != 0
{
    induction n;
}

lemma back(cap: usize, from: usize, j: usize)
    requires from < cap, j < cap
    ensures spot(cap, from, steps(cap, from, j)) == j, steps(cap, from, j) < cap
{}

lemma absent(t: &[u64], k: usize, d: usize, j: usize)
    requires j < t.len(), d < t.len(), seated(t, j) == true, t[spot(t.len(), home(k, t.len()), d)] == 0,
        forall e in 0..d: t[spot(t.len(), home(k, t.len()), e)] != k
    ensures k != 0 ==> t[j] != k
{
    back(t.len(), home(k, t.len()), j);
    held(t, home(k, t.len()), d, steps(t.len(), home(k, t.len()), j));
}
```

- `held`: if the first `n` places are taken, each one of them is. `full` is recursive, so this
  needs `induction n`.
- `back`: `steps` and `spot` belong together. `{}` means that Pel finds the proof itself.
- `absent` is the reason for giving up. Suppose `k` lay at `j`. The way from its home to `j` is
  taken. The free place at step `d` can then not be on it, so `j` was passed before, and there
  the number was not `k`.

**A lemma about one place is easier than one about all places.** `absent` speaks about one `j`,
and the program calls it for all of them.

## 4. Find

```pel
pub fn find(t: &[u64], k: usize) -> usize
    requires 0 < t.len(), t.len() <= 1048576, k != 0, forall j in 0..t.len(): seated(t, j) == true
    ensures result != NONE ==> result < t.len() && t[result] == k,
        forall j in 0..t.len(): result == NONE ==> t[j] != k
{
    let from = k % t.len();
    let mut i = from;
    let mut d = 0;
    while d < t.len()
        invariant i < t.len(), i == spot(t.len(), from, d) || d == t.len(),
            forall e in 0..d: t[spot(t.len(), from, e)] != k
    {
        if t[i] == k { return i; }
        if t[i] == 0 {
            forall j in 0..t.len(): absent(t, k, d, j);
            return NONE;
        }
        i = i + 1;
        if i == t.len() { i = 0; }
        d = d + 1;
    }
    forall j in 0..t.len(): back(t.len(), from, j);
    return NONE;
}
```

`requires` asks for `seated` at every place. The invariant says where the loop stands and what it
has seen: `k` was at none of the `d` places so far. `forall j in ..: absent(..)` uses the lemma
for each place.

There are two ways to return `NONE`. After the loop every place was visited, and `back` says
that each `j` is one of them.

## 5. Put keeps the sentence

A write makes a new version of the table. The sentence was true for the old one and has to be
shown for the new one. These lemmas have both versions as parameters, `a` before and `b` after:

```pel
lemma keep(a: &[u64], b: &[u64], from: usize, n: usize)
    requires from < a.len(), n <= a.len(), b.len() == a.len(), forall j in 0..a.len(): a[j] != 0 ==> b[j] != 0
    ensures full(a, from, n) == true ==> full(b, from, n) == true
{
    induction n;
}

lemma stays(a: &[u64], b: &[u64], i: usize, j: usize)
    requires b.len() == a.len(), i < a.len(), j < a.len(), a[i] == 0, b[i] != 0,
        forall x in 0..a.len(): x != i ==> b[x] == a[x], seated(a, j) == true
    ensures j != i ==> seated(b, j) == true
{
    if a[j] != 0 {
        back(a.len(), home(a[j], a.len()), j);
        keep(a, b, home(a[j], a.len()), steps(a.len(), home(a[j], a.len()), j));
    }
}

lemma measure(cap: usize, from: usize, d: usize)
    requires from < cap, d < cap
    ensures steps(cap, from, spot(cap, from, d)) == d
{}

lemma crowded(t: &[u64], from: usize, j: usize)
    requires from < t.len(), j < t.len(), full(t, from, t.len()) == true
    ensures t[j] != 0
{
    back(t.len(), from, j);
    held(t, from, steps(t.len(), from, j), t.len());
}
```

- `keep`: what was full stays full if no taken place gets free.
- `stays`: so every number except the new one is still seated.
- `measure`: `steps` undoes `spot`.
- `crowded`: if a whole round is taken, the table is.

```pel
pub fn put(t: &mut [u64], k: usize) -> usize
    requires 0 < t.len(), t.len() <= 1048576, k != 0, forall j in 0..t.len(): seated(t, j) == true
    ensures forall j in 0..t.len(): seated(t, j) == true,
        result != NONE ==> result < t.len() && t[result] == k,
        forall j in 0..t.len(): j != result ==> t[j] == old(t[j]),
        result != NONE ==> old(t[result]) == 0 || old(t[result]) == k,
        forall j in 0..t.len(): result == NONE ==> t[j] != 0
{
    let from = k % t.len();
    let mut i = from;
    let mut d = 0;
    while d < t.len()
        invariant i < t.len(), i == spot(t.len(), from, d) || d == t.len(), full(t, from, d) == true
    {
        if t[i] == k { return i; }
        if t[i] == 0 {
            snapshot before = t;
            t[i] = k;
            forall j in 0..t.len(): stays(before, t, i, j);
            keep(before, t, from, d);
            measure(t.len(), from, d);
            return i;
        }
        i = i + 1;
        if i == t.len() { i = 0; }
        d = d + 1;
    }
    forall j in 0..t.len(): crowded(t, from, j);
    return NONE;
}
```

`snapshot before = t;` gives the old version a name, only for the proof. After the write there are
two things to show: the others are still seated, `stays`, and the new number is, `keep` with
`measure`.

Read `ensures` as a user of the table. The numbers are still seated, `k` is at `result`, no other
place changed, and `NONE` means that nothing is free. Without the last clause a `put` that always
returns `NONE` would keep the contract.

## 6. Do they fit?

```pel
pub fn put_then_find(t: &mut [u64], k: usize) -> usize
    requires 0 < t.len(), t.len() <= 1048576, k != 0, forall j in 0..t.len(): seated(t, j) == true
    ensures result != NONE ==> t[result] == k,
        forall j in 0..t.len(): result == NONE ==> t[j] != 0 && t[j] != k
{
    put(t, k);
    return find(t, k);
}
```

```sh
pel check table.pel
```

All three are proved. The last one has no lemma and no invariant. It uses only what `put` and
`find` promise, and this shows that the promises are strong enough for a user.

## 7. Break it

| Change in `put` | What Pel says |
| --- | --- |
| `if t[i] == 1 {` in place of `== 0` | the precondition of `stays` fails: the place was not free |
| `if i == t.len() { i = 1; }` | the invariant fails: a table of one place has no place 1 |
| `t[i] = k + 1;` | the sum can overflow |
| the line with `stays` left out | `seated` cannot be proved for every place |

## The way in general

1. Write down the sentence that makes the structure right, for one place.
2. Say it as a `spec fn`. Take what repeats out into a recursive one.
3. For each recursive one, prove what single elements know (`held`) and that a change elsewhere
   keeps it (`keep`).
4. Prove for one place that the sentence survives a write (`stays`), and use it with `forall`.
5. Prove a function that calls the others, as a test of the contracts.

[nodes.pel](../core/examples/nodes.pel) does the same with structs, and
[find_key.pel](../core/examples/find_key.pel) is the lookup of a store with keys of any length.
