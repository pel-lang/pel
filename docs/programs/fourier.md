# Fourier transforms and large integers

[fft_prime](../../core/examples/fft_prime.pel) is the discrete Fourier transform modulo a prime,
so every result is exact. **It has no proof yet.** Field 0 is the prime 998244353 and
allows sizes up to 2^23, field 1 is 469762049 and allows sizes up to 2^26. A size is a
power of two.

- `ntt_prepare(table, field)` fills a table of `m` words, enough for all sizes up to
  `2 * m`. `m` is a power of two.
- `ntt_forward(a, table, field)` replaces `a` by its transform. With `w = 3^((p - 1) / n)`
  and `r(i)` for `i` with its bits in reverse, element `i` becomes the sum of
  `a[j] * w^(j * r(i))`. The elements can be any 32-bit numbers, the results are below `p`.
- `ntt_inverse(a, table, field)` takes this order and gives the elements back modulo `p`.
- `ntt_convolve(a, b, table, field)` replaces `a` by the cyclic convolution of `a` and
  `b`. Fill both with zeros up to the length of the result to get the ordinary one. It
  uses `b` as room: after `Ok` its contents are lost.

[fft_integer](../../core/examples/fft_integer.pel) multiplies integers of up to 2^22 words of 32 bits,
lowest word first. **It has no proof yet.** `integer_multiply(xy, cut, room, table)` takes
the factors `xy[..cut]` and `xy[cut..]` and writes their product over all of `xy`. With
`n`, the first power of two that is at least `2 * xy.len()`, `room` needs `3 * n` elements.
Its contents are lost. `table` holds two tables of `n / 2` words or more, one half for each
field.

Every other result than `Ok` leaves the data unchanged: `Size` for a wrong size, `Field`
for an unknown field, `Table` for a table that is too short or belongs to the other
field, `Room` for too little room.

## Fourier transform with fixed point numbers

[fft](../../core/examples/fft.pel) transforms complex numbers whose parts are signed 32-bit
integers. **It has no proof yet.**

- `fft_prepare(table)` fills `3 * h` entries, enough for all sizes up to `4 * h`. `h` is a
  power of two up to 2^24.
- `fft_transform(a, table, back)` replaces `a` by its transform divided by `n`, in the
  usual order. `back` selects the other sign of the exponent and also divides by `n`. The
  size `n` is a power of two up to 2^26.
- Both parts of each input must lie between -2^30 and 2^30, otherwise the result is
  `Range` and `a` is unchanged. This also holds for `Size` and `Table`.
- Each part of the result is less than `log2(n) + 1` units away from the exact value. This
  bound rests only on a derivation by hand and on our own tests. No proof covers it, the
  contract does not state it, and nobody else has checked it. In the derivation a pass
  over two levels adds at most 1.61 units, a single level at most 0.71. The largest error seen for sizes up to 2^18 is 1.9 units.

The program does not use Pel's signed numbers. Between the passes it stores `x + 2^31`,
and adds a constant before each shift, so that no value is ever negative.

Speed of both transforms in nanoseconds per element and level, under the same conditions
as the matrix product:

| Transform | Size | Pel | C, no vectors | C, NEON by hand |
| --- | --- | ---: | ---: | ---: |
| modulo 998244353 | 2^10 | 0.29 | 0.25 | 0.13 |
| | 2^16 | 0.27 | 0.25 | 0.12 |
| fixed point | 2^10 | 0.71 | 0.41 | 0.22 |
| | 2^16 | 0.80 | 0.47 | 0.26 |
