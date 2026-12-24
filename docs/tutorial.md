# Tutorial

Half an hour. You write a program that turns bytes into hexadecimal text, and the
function for the way back. In the end you have a proof that nothing gets lost on the
way. Read the [start page](start.md) first.

## 1. Bytes to text

Write this to `hex.pel`:

```pel
use files;
use system;

const DIGITS: [u8; 16] = b"0123456789abcdef";

pub fn encode(out: &mut [u8], s: &[u8]) -> usize
    requires 2 * s.len() <= out.len()
    ensures result == 2 * s.len(),
        forall j in 0..s.len(): out[2 * j] == DIGITS[s[j] / 16] && out[2 * j + 1] == DIGITS[s[j] % 16]
{
    for i in 0..s.len()
        invariant forall j in 0..i: out[2 * j] == DIGITS[s[j] / 16] && out[2 * j + 1] == DIGITS[s[j] % 16]
    {
        out[2 * i] = DIGITS[s[i] / 16];
        out[2 * i + 1] = DIGITS[s[i] % 16];
    }
    return 2 * s.len();
}
```

`DIGITS` is a table in the code. The contract names every byte of the output: byte `j` of the
input becomes two digits. The invariant is the same sentence for the bytes done so far. This is
the usual way: **the invariant is what you want to say at the end, up to `i`.**
Pel finds such an invariant itself if you leave it out: `pel check hex.pel --found` shows it.

```sh
pel check hex.pel
```

```text
encode: proved, 88 bytes of machine code (1.5 s)
```

## 2. Break it

Change `requires 2 * s.len() <= out.len()` to `requires s.len() <= out.len()` and check again:

```text
encode: not proved
  line 14: cannot prove access (i * 2 < out.len())
    known:
      s.len() <= out.len()
      i <= s.len()
      i < s.len()
      forall j in 0..i: out[j * 2] == DIGITS(old(s[j]) / 16)
      forall j in 0..i: out[j * 2 + 1] == DIGITS(old(s[j]) % 16)
```

The condition kept the writes inside `out`. Pel names the first step that no longer follows, not the
condition that you changed. So read `known`, and ask what is missing there. Here `out` is known to
be as long as `s`, and not twice as long.

Put the condition back. Then try `s[i] / 17` in the loop, and see that the proof notices a wrong
digit too.

## 3. A program

Add this to `hex.pel`:

```pel
pub fn hex(args: &[u8], room: &mut [u8], text: &mut [u8]) -> usize with io
    requires room.len() == 65536, text.len() == 131072
{
    loop {
        let (n, error) = read_some(INPUT, room);
        if error != 0 { return 1; }
        if n == 0 { return 0; }
        let size = encode(text, room[0..n]);
        if write_all(OUTPUT, text[0..size]) != 0 { return 1; }
    }
}
```

`loop` has no end of its own. That is allowed because every round makes a system call. The two
buffers come from the start of the program, and `encode` gets the part of `room` that was read.

```sh
pel build hex.pel
printf 'Pel' | ./hex
```

It prints `50656c`.

Now make `text` too small: `text.len() == 65536`. `pel check` refuses the call of `encode`. If you
do not see why, let the program tell you. `--checks` tests the conditions while it runs:

```sh
pel run hex.pel --checks < hex.pel > small.txt
```

A short input works. A file of 40,000 bytes stops with
`line 27: the precondition in line 7 is false`.
A test finds this only with the right input, the proof without any. Put 131072 back.

## 4. The way back

A digit can be wrong, so this direction can fail. First say what a digit means. A `spec fn` is
only for contracts and has no machine code. Add:

```pel
spec fn value(c: usize) -> usize {
    if b'0' <= c && c <= b'9' { c - b'0' } else {
        if b'a' <= c && c <= b'f' { c - b'a' + 10 } else { 16 }
    }
}

fn read_digit(c: usize) -> usize
    ensures result == value(c), result <= 16
{
    if b'0' <= c && c <= b'9' { return c - b'0'; }
    if b'a' <= c && c <= b'f' { return c - b'a' + 10; }
    return 16;
}

pub fn decode(out: &mut [u8], s: &[u8]) -> (usize, bool)
    requires s.len() <= 2 * out.len()
    ensures result.0 <= out.len(),
        result.1 == true ==> 2 * result.0 == s.len(),
        forall j in 0..result.0: result.1 == true ==> out[j] == value(s[2 * j]) * 16 + value(s[2 * j + 1])
{
    if s.len() % 2 != 0 { return (0, false); }
    let n = s.len() / 2;
    for i in 0..n
        invariant forall j in 0..i: out[j] == value(s[2 * j]) * 16 + value(s[2 * j + 1])
    {
        let high = read_digit(s[2 * i]);
        let low = read_digit(s[2 * i + 1]);
        if high == 16 || low == 16 { return (0, false); }
        out[i] = high * 16 + low;
    }
    return (n, true);
}
```

- A caller knows about `read_digit` only what its `ensures` says. Without `result == value(c)`
  the proof of `decode` fails, although the code is the same.
- `decode` returns two results. In the contract they are `result.0` and `result.1`.
- `result.1 == true ==> ...` ties the other promises to success. When it fails, `out` may hold
  anything.

## 5. There and back

Do the two fit together? Write the question as a function:

```pel
lemma digits_mean(v: usize)
    ensures v < 16 ==> value(DIGITS[v]) == v
{}

pub fn there_and_back(back: &mut [u8], text: &mut [u8], s: &[u8]) -> bool
    requires 2 * s.len() <= text.len(), s.len() <= back.len()
    ensures forall j in 0..s.len(): result == true ==> back[j] == s[j]
{
    let n = encode(text, s);
    let (size, good) = decode(back, text[0..n]);
    forall v in 0..16: digits_mean(v);
    return good;
}
```

A `lemma` is a fact about specifications, with a proof and without machine code. This one says
that the table and `value` belong together. `{}` means that Pel finds the proof itself. A call
makes the fact known at this place, here for all 16 digits.

```sh
pel check hex.pel
```

All of them are proved, so if `decode` accepts the text, the bytes are the old ones, for every
input of every length. Swap two letters in `DIGITS`, and this proof fails. The proof of `encode`
does not: its contract speaks about the table, whatever is in it.

While you look for a proof, you write down more than it needs in the end. Ask what can go:

```sh
pel check hex.pel --unneeded
```

```text
kept as the claim: encode, 1 requires, 2 ensures
kept as the claim: hex, 2 requires
kept as the claim: decode, 1 requires, 3 ensures
kept as the claim: there_and_back, 2 requires, 1 ensures
4 are not needed. Without all of them together, the claims of the file are proved as before, for the same machine code:
  line 12, encode: invariant forall j in 0..i: out[2 * j] == DIGITS[s[j] / 16] && out[2 * j + 1] == DIGITS[s[j] % 16]
  line 39, read_digit: ensures result <= 16
  line 55, decode: invariant forall j in 0..i: out[j] == value(s[2 * j]) * 16 + value(s[2 * j + 1])
  line 75, there_and_back: forall v in 0..16: digits_mean(v);
the file is not changed
```

The first lines name the contracts that Pel never takes out. Pel took out one piece after the other and tried the proof again. `digits_mean` was a good idea, but
the proof gets there without it. The two invariants say what the contract says, so Pel finds them
itself. You can delete all four or leave them for the reader.

## 6. What the contract does not say

Try `ensures result == true` for `there_and_back`. The proof fails, and it is right:

```text
there_and_back: not proved
  line 76: cannot prove postcondition (good == 1)
```

`decode` promises something for the case that it succeeds. It never says *when* it succeeds. A
`decode` that always returns `(0, false)` would keep this contract too.

This is the mistake that a proof cannot find for you. Ask about each contract: **could a useless
function keep it?** Here the missing sentence is that `decode` fails only for an odd length or a
wrong digit. You can write it with a recursive `spec fn` and a lemma with `induction`, as in
[bytes.pel](../core/lib/bytes.pel), where `same` says when it returns `false`.

## Next

- [Proving a table](table.md): the second half, a hash table that finds what it stored
- [Reference](reference.md): everything that you can write
- [bytes.pel](../core/lib/bytes.pel) and [numbers.pel](../core/lib/numbers.pel): short functions
  with complete contracts, the second one with a harder proof
- [json_check.pel](../core/examples/json_check.pel): a program with a contract about what it reads
  and prints
