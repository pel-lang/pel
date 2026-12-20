# Prove a byte-reversal program

Start in a fresh directory with `pel` on your path, as in the [installation
instructions](../README.md#installation). This example reverses bytes. Reversing
the bytes of a multi-byte character can produce invalid UTF-8.

## State the result

Create a project containing one function. The input is read-only. The function
can modify `out` and returns the number of output bytes.

```sh
mkdir reverse
cat > reverse/main.pel <<'PEL'
pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)
    requires input.len() <= out.len()
    ensures
        r == input.len(),
        forall j in 0..input.len(): out[j] == input[input.len() - 1 - j],
        forall j in input.len()..out.len(): out[j] == old(out)[j],
{
    let n = input.len();
    let mut i: usize = 0;
    while i < n {
        out[i] = input[n - 1 - i];
        i = i + 1;
    }
    return n;
}
PEL
```

The caller must supply enough space. On return, the first clause fixes the
result length. The second fixes every byte of the output. The last preserves
the part of the buffer outside the result. In particular, an empty input
leaves the entire buffer unchanged.

## Explain the loop

Before iteration `i`, the first `i` bytes of the output already have their
final values. The rest of the proof also needs to know that the unused tail
of the output buffer is intact. State both facts in a hint file.

```sh
cat > reverse/main.hints <<'HINTS'
loop 1
    invariant
        forall j in 0..i: out[j] == input[n - 1 - j],
        forall j in n..out.len(): out[j] == old(out)[j]
HINTS
pel build reverse
printf 'abc' | reverse/build/reverse
```

Expect `cba`. The first range has no elements at the start. Each iteration
extends the proved prefix by one byte. At loop exit the prefix covers the
whole result. Pel must prove the invariant, including the step from `i`
to `i + 1`.

## Try an incorrect implementation

Keep the contract and the hints. Copy the input in its original order.

```sh
mkdir wrong
cp reverse/main.hints wrong/
sed 's/out\[i\] = input\[n - 1 - i\];/out[i] = input[i];/' reverse/main.pel > wrong/main.pel
pel build wrong --json
```

This last command should fail. The assignment puts the wrong byte in the
prefix whenever the two source bytes differ. Inspect `failed_goals` in the
JSON report. A failed proof can also mean a missing invariant or an exhausted
search budget. Check the implementation and contract before changing either.

The finished [source](../examples/reverse/main.pel) and
[hints](../examples/reverse/main.hints) are in the repository.
